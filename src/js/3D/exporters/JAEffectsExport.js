/*!
	wowexport (https://github.com/Kruithne/wow.export)
	License: MIT
 */

// M2 particle emitters -> Jedi Academy effect files (.efx) that the original game can play.
//
// The two systems differ. A WoW emitter runs continuously on a bone and animates its
// values over three keys; a game effect is a template that is played at a point and
// spawns a fixed number of particles whose values run from a start to an end.
// The conversion therefore:
//   - spawns (emission rate x play interval) particles per play; the effect has to be
//     played again every interval (a saber plays its blade effect once per frame)
//   - reduces three-key curves to start / end (with a hold when two keys are equal)
//   - places every emitter at its rest position relative to the point the effect is played at
// What cannot be represented is listed in the report instead of being dropped silently.

const { build_effects_export } = require('./M2EffectsExport');

const MAX_PRIMITIVES = 24; // per effect file
const FRAME_INTERVAL_MS = 16; // a saber's blade effect is played once per rendered frame
const LOOP_INTERVAL_MS = 50; // for effects played by a looping runner (fx_runner, map effects)
// The game draws effect colours brighter than their value. Measured in game against the model
// viewer with the orb of Varian's sword (same core and inner ring colour at 0.7, no bloom).
const COLOR_SCALE = 0.875; // 0.7 for the game's brightness x 1.25, the viewer's gain for additive particles
const STEADY_LIFE_MS = 50; // life of the sprites that redraw a bone-following emitter

const num = (v) => {
	const s = (Math.round(v * 1000) / 1000).toString();
	return s === '-0' ? '0' : s;
};

const range = (a, b) => (Math.abs(a - b) < 1e-4 ? num(a) : num(Math.min(a, b)) + ' ' + num(Math.max(a, b)));

/**
 * Value of an emitter track at rest (first key of the first sequence that has keys).
 */
const rest_value = (track, fallback = 0) => {
	if (!track?.values)
		return fallback;

	for (const values of track.values) {
		if (values && values.length > 0)
			return values[0];
	}

	return fallback;
};

const is_animated = (track) => !!track?.values?.some(v => {
	if (!v || v.length < 2)
		return false;

	const first = JSON.stringify(v[0]);
	return v.some(x => JSON.stringify(x) !== first);
});

/**
 * Reduce a three-key curve to what an effect value can do.
 * @returns {{ start, end, flags: string|null, parm: number|null, lossy: boolean }}
 */
const reduce_curve = (track, to_number = (v) => v, fade_in_skip = false) => {
	const values = (track?.values ?? []).map(to_number);
	const times = track?.times ?? [];
	if (values.length === 0)
		return { start: null, end: null, flags: null, parm: null, lossy: false };

	const first = values[0], last = values[values.length - 1];
	if (values.length < 3)
		return { start: first, end: last, flags: 'linear', parm: null, lossy: false };

	const mid = values[1];
	const mid_time = Math.max(1, Math.min(99, Math.round((times[1] ?? 0.5) * 100)));
	const same = (a, b) => JSON.stringify([].concat(a).map(x => Math.round(x * 100))) === JSON.stringify([].concat(b).map(x => Math.round(x * 100)));

	if (same(first, mid) && same(mid, last))
		return { start: first, end: last, flags: null, parm: null, lossy: false };

	// holds the start value, then changes
	if (same(first, mid))
		return { start: first, end: last, flags: 'nonlinear', parm: mid_time, lossy: false };

	// reaches the end value early and stays
	if (same(mid, last))
		return { start: first, end: last, flags: 'linear clamp', parm: mid_time, lossy: false };

	// rises and falls: an effect value cannot; start at the peak
	if (fade_in_skip && Math.abs(first) < Math.abs(mid) && Math.abs(last) < Math.abs(mid))
		return { start: mid, end: last, flags: 'linear', parm: null, lossy: true };

	return { start: first, end: last, flags: 'linear', parm: null, lossy: true };
};

/**
 * The game picks a random value in the count range and rounds it. Build a range
 * (narrower than 1, wider ones get scaled by a user setting) whose rounded value
 * averages to the wanted number of particles per play.
 */
const count_range = (wanted) => {
	const n = Math.floor(wanted);
	const frac = wanted - n;
	if (frac < 0.02)
		return num(Math.max(n, 0));

	// values below n + 0.5 round to n, the rest to n + 1: put `frac` of the range above it
	const width = 0.98;
	return num(n + 0.5 - (1 - frac) * width) + ' ' + num(n + 0.5 + frac * width);
};

const sprite_shader = (name, maps, blend, fps, bloom, mirror = true) => {
	const glow = bloom ? ['\t\tglow'] : [];
	const out = [name, '{', '\tcull disable', '\t{'];
	if (maps.length > 1)
		out.push('\t\tanimMap ' + num(fps) + ' ' + maps.join(' '));
	else
		out.push('\t\tmap ' + maps[0]);

	// WoW draws a particle's image right to left across its quad (checked against Wowhead's viewer);
	// the game's own sprites run left to right. The NicJK runtime mirrors by itself.
	if (mirror)
		out.push('\t\ttcMod scale -1 1');

	switch (blend) {
		case 0:
		case 1:
		case 2:
			out.push('\t\tblendFunc GL_SRC_ALPHA GL_ONE_MINUS_SRC_ALPHA', '\t\trgbGen vertex', '\t\talphaGen vertex');
			break;
		case 3:
			out.push('\t\tblendFunc GL_ONE GL_ONE', '\t\trgbGen vertex', ...glow);
			break;
		case 5:
			out.push('\t\tblendFunc GL_DST_COLOR GL_ZERO', '\t\trgbGen vertex');
			break;
		case 6:
			out.push('\t\tblendFunc GL_DST_COLOR GL_SRC_COLOR', '\t\trgbGen vertex');
			break;
		case 7:
			out.push('\t\tblendFunc GL_ONE GL_ONE_MINUS_SRC_ALPHA', '\t\trgbGen vertex', '\t\talphaGen vertex');
			break;
		default:
			// the game multiplies a particle's colour by its alpha itself and leaves the vertex alpha empty,
			// so additive sprites must not use the source alpha
			// (bloom is optional: it brightens and whitens the sprite, away from WoW's colours)
			out.push('\t\tblendFunc GL_ONE GL_ONE', '\t\trgbGen vertex', ...glow);
	}

	out.push('\t}', '}', '');
	return out.join('\n');
};

/**
 * An item appearance's particle colours (ItemDisplayInfo.ParticleColorID) in place of the colour tracks of the
 * emitters of colour sets 11-13, as WoW draws them: the red Warswords' pommel fire is blue in the model itself.
 * @param {object|null} data build_effects_export result
 * @param {number[][][]|null} sets [set][start|mid|end] = [r, g, b], 0..1
 */
const with_particle_colors = (data, sets) => {
	if (!data || !sets)
		return data;

	for (const p of data.particles) {
		const set = p.particleColorIndex >= 11 && p.particleColorIndex <= 13 ? sets[p.particleColorIndex - 11] : null;
		if (!set)
			continue;

		const times = p.colorTrack?.values?.length === 3 ? p.colorTrack.times : [0, 0.5, 1];
		p.colorTrack = { times, values: set.map(c => c.map(v => v * 255)) };
	}

	return data;
};

/**
 * @param {M2Loader} m2
 * @param {object} ctx { name, kind, axes, scale, resolve_texture(index), export_texture(id), export_texture_cells(id, rows, cols), issue(text), origin: [3] }
 * @returns {Promise<{ files: {path, data}[], shaders: string[], summary: object, bladeEffect: string|null }>}
 */
const convert_effects = async (m2, ctx) => {
	const result = { files: [], shaders: [], nativeShaders: [], summary: { particleEmitters: 0, ribbonEmitters: 0, converted: 0, skipped: [], effect: null, playEveryMs: null, notes: [] }, bladeEffect: null };
	const data = with_particle_colors(build_effects_export(m2, {}), ctx.particleColors);
	if (data === null)
		return result;

	const summary = result.summary;
	summary.particleEmitters = data.particles.length;
	summary.ribbonEmitters = data.ribbons.length;

	const is_weapon = ctx.kind === 'weapon';
	const interval = is_weapon ? FRAME_INTERVAL_MS : LOOP_INTERVAL_MS;
	summary.playEveryMs = interval;

	const axes = ctx.axes, scale = ctx.scale;
	// WoW axes -> game model space (the loader's space is (x, z, -y) of WoW's)
	const to_model = (v) => [
		(axes[0] * v[0] + axes[1] * v[2] - axes[2] * v[1]),
		(axes[3] * v[0] + axes[4] * v[2] - axes[5] * v[1]),
		(axes[6] * v[0] + axes[7] * v[2] - axes[8] * v[1])
	];

	// model space -> the effect's own axes. A blade tag gives the effect the axes
	// (model y, -model z, model x); elsewhere the effect uses world axes directly.
	// (measured in game with markers: the effect's first axis is the tag's x axis, which points back along the blade)
	const to_fx = (v) => (is_weapon ? [-v[2], -v[1], v[0]] : v);
	const origin = ctx.origin ?? [0, 0, 0];

	// The texture a sprite of this emitter is drawn with. Multi-texture emitters get the product of
	// their layers (at rest; the scrolling of layers 2 and 3 is lost), added sprites get the
	// texture's alpha multiplied into its colour.
	const sprite_texture = async (p) => {
		const ids = [ctx.resolve_texture(p.textures[0])];
		const opts = { premultiply: p.blendingType === 3 || p.blendingType === 4 };
		if (p.multiTexture) {
			ids.push(ctx.resolve_texture(p.textures[1]), ctx.resolve_texture(p.textures[2]));
			opts.scales = [p.multiTextureScale?.[0] || 1, p.multiTextureScale?.[1] || 1];
			opts.colors = (p.flags & 0x40000000) !== 0 ? 3 : 2;
			opts.gain = (p.flags & 0x20000000) !== 0 ? 4 : 2;
		}

		if (ids.some(id => !(id > 0)))
			return null;

		return ctx.export_sprite_texture(ids, opts);
	};

	const prims = [];
	const layer_gains = {};
	for (const p of data.particles) {
		const label = 'particle emitter ' + p.index;
		const skip = (why) => {
			summary.skipped.push({ emitter: p.index, reason: why });
			ctx.issue(label + ' not converted: ' + why);
		};

		if (prims.length >= MAX_PRIMITIVES) {
			skip('an effect file holds at most ' + MAX_PRIMITIVES + ' primitives');
			continue;
		}

		if (p.geometryModel) {
			skip('it emits models (' + p.geometryModel + '), not sprites');
			continue;
		}

		const t = p.tracks;
		const rate = rest_value(t.emissionRate);
		const life = rest_value(t.lifespan);
		if (!(rate > 0) || !(life > 0)) {
			skip('emission rate or lifespan is zero at rest');
			continue;
		}

		const notes = [];
		for (const key of ['emissionRate', 'lifespan', 'emissionSpeed', 'gravity', 'emissionAreaLength', 'emissionAreaWidth']) {
			if (is_animated(t[key]))
				notes.push(key + ' is animated; its first value is used');
		}

		if (is_animated(t.enabled))
			notes.push('the emitter switches on and off with the animation; the effect is always on');

		// texture: one file, or one per atlas cell
		const tex_id = ctx.resolve_texture(p.textures[0]);
		if (!(tex_id > 0)) {
			skip('its texture slot has no file');
			continue;
		}

		const cells = Math.max(1, p.textureRows) * Math.max(1, p.textureCols);
		const additive = p.blendingType === 3 || p.blendingType === 4;
		let maps;
		if (cells === 1 && ctx.export_sprite_texture && (p.multiTexture || p.blendingType === 4)) {
			const sprite = await sprite_texture(p);
			maps = sprite ? [sprite] : null;
		} else if (cells > 1) {
			maps = await ctx.export_texture_cells(tex_id, Math.max(1, p.textureRows), Math.max(1, p.textureCols));
		} else {
			const map = await ctx.export_texture(tex_id);
			maps = map ? [map] : null;
		}

		if (!maps || maps.length === 0) {
			skip('its texture could not be exported');
			continue;
		}

		// multi-texture emitters multiply two or three scrolling layers; the game draws the first,
		// so its light is scaled by what the other layers do on average
		let layer_gain = 1;
		if (p.multiTexture) {
			const three = (p.flags & 0x40000000) !== 0;
			const scale_up = (p.flags & 0x20000000) !== 0 ? 4 : 2;
			if (ctx.export_sprite_texture && cells === 1) {
				notes.push('three scrolling texture layers in WoW; drawn as their product at rest (the scrolling is lost)');
			} else {
				const m2 = ctx.texture_mean ? await ctx.texture_mean(ctx.resolve_texture(p.textures[1])) : null;
				const m3 = three && ctx.texture_mean ? await ctx.texture_mean(ctx.resolve_texture(p.textures[2])) : null;
				const lum = (c) => (c ? Math.max(c[0], c[1], c[2]) : 0.5);
				layer_gain = Math.min(1, Math.max(0.25, lum(m2) * (three ? lum(m3) : 1) * scale_up));
				notes.push('three scrolling texture layers in WoW; the first layer is drawn, at ' + layer_gain.toFixed(2) + ' of its brightness (the average of the others)');
			}
		}

		layer_gains[p.index] = layer_gain;

		// which cells does a particle show
		// (a part track with no keys reads as an empty list: the first cell then)
		const cell_track = (p.headCellTrack?.values ?? []).filter(v => Number.isFinite(v));
		const cell_values = (cell_track.length ? cell_track : [0]).map(v => Math.max(0, Math.min(cells - 1, Math.round(v))));
		const random_cell = (p.flags & 0x10000) !== 0;
		const shader_names = [];
		const shader_base = 'gfx/effects/wow/' + ctx.name + '_p' + p.index;
		if (cells === 1) {
			shader_names.push(shader_base);
			result.shaders.push(sprite_shader(shader_base, maps, p.blendingType, 0, ctx.bloom));
		} else if (random_cell) {
			// a random cell per particle: one shader per cell, the effect picks one at random
			maps.slice(0, 16).forEach((m, i) => {
				shader_names.push(shader_base + '_' + i);
				result.shaders.push(sprite_shader(shader_base + '_' + i, [m], p.blendingType, 0, ctx.bloom));
			});
		} else {
			const first = cell_values[0], last = cell_values[cell_values.length - 1];
			const lo = Math.min(first, last), hi = Math.max(first, last);
			let frames = maps.slice(lo, hi + 1);
			if (frames.length === 0)
				frames = [maps[0]];
			if (frames.length > 8) {
				notes.push('flipbook of ' + frames.length + ' frames reduced to 8 (limit of an animated shader)');
				frames = Array.from({ length: 8 }, (_, i) => frames[Math.floor(i * frames.length / 8)]);
			}

			shader_names.push(shader_base);
			result.shaders.push(sprite_shader(shader_base, frames, p.blendingType, frames.length / life, ctx.bloom));
			if (frames.length > 1)
				notes.push('flipbook runs on the shader clock, not per particle');
		}

		// placement
		// where the emitter sits and points in the game model (with its bone's pose when the export has one)
		const frame = ctx.emitter_frame ? ctx.emitter_frame(p.position, p.bone) : { pos: to_model(p.position).map(v => v * scale), axes: [to_model([1, 0, 0]), to_model([0, 1, 0]), to_model([0, 0, 1])] };
		const pos = frame.pos.map((v, i) => v - origin[i]);
		const dir = frame.axes[2];
		const side_a = frame.axes[0];
		const side_b = frame.axes[1];

		const speed = rest_value(t.emissionSpeed) * scale;
		const speed_var = Math.abs(rest_value(t.speedVariation));
		const spread = Math.min(Math.PI, Math.abs(rest_value(t.verticalRange)));
		const length = rest_value(t.emissionAreaLength) * scale;
		const width = rest_value(t.emissionAreaWidth) * scale;
		const gravity = rest_value(t.gravity);

		const lines = ['Particle', '{', '\tname\t\t\tp' + p.index];
		const spawn_flags = [];
		const flags = [];
		if (!is_weapon)
			spawn_flags.push('cheapOrgCalc', 'absoluteVel', 'absoluteAccel');

		const per_play = rate * interval / 1000;
		lines.push('\tcount\t\t\t' + count_range(per_play));
		lines.push('\tlife\t\t\t' + range(Math.max(50, (life - Math.abs(p.lifespanVary)) * 1000), (life + Math.abs(p.lifespanVary)) * 1000));
		if (!is_weapon)
			lines.push('\tdelay\t\t\t0 ' + interval);

		// origin: a box for plane emitters, a sphere shell for sphere emitters
		const o_min = [0, 0, 0], o_max = [0, 0, 0];
		const add_box = (axis_vec, half) => {
			const f = to_fx(axis_vec);
			for (let i = 0; i < 3; i++) {
				o_min[i] -= Math.abs(f[i]) * half;
				o_max[i] += Math.abs(f[i]) * half;
			}
		};

		const fx_pos = to_fx(pos);
		if (p.emitterType === 2) {
			spawn_flags.push('orgOnSphere', 'axisFromSphere');
			lines.push('\tradius\t\t\t' + range(Math.min(length, width), Math.max(length, width)));
		} else {
			if (p.emitterType !== 1)
				notes.push('emitter shape ' + p.emitter + ' treated as a plane');

			add_box(side_a, length / 2);
			add_box(side_b, width / 2);
		}

		lines.push('\torigin\t\t\t' + [0, 1, 2].map(i => num(fx_pos[i] + o_min[i])).join(' ') + (o_min.some((v, i) => Math.abs(v - o_max[i]) > 1e-4) ? '   ' + [0, 1, 2].map(i => num(fx_pos[i] + o_max[i])).join(' ') : ''));

		// velocity: along the emitter's axis, spread sideways by the cone angle
		if (speed !== 0) {
			if (p.emitterType === 2) {
				lines.push('\tvelocity\t\t' + range(speed * (1 - speed_var), speed * (1 + speed_var)) + (speed_var > 0 ? '' : ' 0 0'));
			} else {
				const along = to_fx(dir), a = to_fx(side_a), b = to_fx(side_b);
				const lo = speed * (1 - speed_var) * Math.cos(Math.min(spread, Math.PI / 2)), hi = speed * (1 + speed_var);
				const lateral = Math.abs(speed) * Math.sin(Math.min(spread, Math.PI / 2));
				const v_min = [0, 0, 0], v_max = [0, 0, 0];
				for (let i = 0; i < 3; i++) {
					const c1 = along[i] * lo, c2 = along[i] * hi;
					const l = (Math.abs(a[i]) + Math.abs(b[i])) * lateral;
					v_min[i] = Math.min(c1, c2) - l;
					v_max[i] = Math.max(c1, c2) + l;
				}

				lines.push('\tvelocity\t\t' + v_min.map(num).join(' ') + '   ' + v_max.map(num).join(' '));
			}
		}

		if (p.compressedGravity || Array.isArray(gravity))
			notes.push('gravity is a direction vector in WoW; not converted');
		else if (gravity !== 0)
			lines.push('\tgravity\t\t\t' + num(-gravity * scale));

		if (p.drag > 0)
			notes.push('drag ' + num(p.drag) + ' has no counterpart; particles keep their speed');

		if ((p.flags & 0x10) === 0 && speed !== 0)
			notes.push('particles follow their bone in WoW; in the game they stay where they were spawned');

		// spin (radians per second -> degrees)
		const deg = 180 / Math.PI;
		if (p.baseSpin !== 0 || p.baseSpinVary !== 0)
			lines.push('\trotation\t\t' + range((p.baseSpin - p.baseSpinVary) * deg, (p.baseSpin + p.baseSpinVary) * deg));

		if (p.spin !== 0 || p.spinVary !== 0)
			lines.push('\trotationDelta\t' + range((p.spin - p.spinVary) * deg / 10, (p.spin + p.spinVary) * deg / 10)); // the game turns a particle by a hundredth of this per millisecond

		const curve_at = lines.length; // the value curves are inserted here
		const group = (out, name, curve, fmt) => {
			if (curve.start === null)
				return;

			out.push('\t' + name, '\t{', '\t\tstart\t\t\t' + fmt(curve.start));
			if (curve.flags !== null) {
				out.push('\t\tend\t\t\t\t' + fmt(curve.end));
				if (curve.parm !== null)
					out.push('\t\tparm\t\t\t' + curve.parm);

				out.push('\t\tflags\t\t\t' + curve.flags);
			}

			out.push('\t}');
			if (curve.lossy)
				notes.push(name + ' has three different keys; start and end are kept');
		};

		const color_mult = p.colorMult ?? 1, alpha_mult = p.alphaMult ?? 1;
		// the game draws effect colours at twice their value (its overbright range), so they are halved here;
		// checked in game against the model viewer with the orb of Varian's sword
		const to_rgb = v => v.map(c => Math.min(1, c / 255 * color_mult * COLOR_SCALE * layer_gain));
		const to_alpha = v => Math.min(1, v * alpha_mult);
		const to_size = v => v[0] * scale;
		const fmt_rgb = v => v.map(num).join(' ');

		// A particle that does not move can be played as two particles in a row (first key to
		// middle key, then middle key to last key), which keeps all three keys of its curves.
		const curves3 = [p.colorTrack, p.alphaTrack, p.scaleTrack].every(c => c?.values?.length === 3);
		const mid_time = curves3 ? (p.alphaTrack.times[1] ?? 0.5) : 0;
		const any_lossy = curves3 && [reduce_curve(p.colorTrack, to_rgb), reduce_curve(p.alphaTrack, to_alpha, true), reduce_curve(p.scaleTrack, to_size)].some(c => c.lossy);
		const two_phase = any_lossy && speed === 0 && !(gravity !== 0) && mid_time > 0.05 && mid_time < 0.95 && prims.length + 2 <= MAX_PRIMITIVES;

		// Particles that stay on their bone in WoW (an orb on a blade). The game can only leave
		// a saber's particles behind in the world, so such an emitter is drawn afresh every frame
		// instead: a handful of very short-lived sprites, one group per stage of the particle's
		// life, which together look like the emitter's steady state and never lag behind.
		const follows_bone = (p.flags & 0x10) === 0;
		// (also used when WoW leaves the particles in the world: a held weapon's orb has to stay on the blade)
		const steady = is_weapon && speed === 0 && !(gravity !== 0) && curves3;
		const sample3 = (track, age, conv) => {
			const t = track.times, v = track.values.map(conv);
			const lerp = (a, b, f) => (Array.isArray(a) ? a.map((x, i) => x + (b[i] - x) * f) : a + (b - a) * f);
			if (age <= t[1])
				return lerp(v[0], v[1], t[1] > t[0] ? (age - t[0]) / (t[1] - t[0]) : 0);

			return lerp(v[1], v[2], t[2] > t[1] ? (age - t[1]) / (t[2] - t[1]) : 1);
		};

		const phases = [];
		if (steady) {
			const live = rate * life;
			const groups = Math.max(1, Math.min(6, Math.round(live), MAX_PRIMITIVES - prims.length));
			for (let k = 0; k < groups; k++) {
				const age = (k + 0.5) / groups;
				const out = [];
				const fixed = (value) => ({ start: value, end: value, flags: null, parm: null, lossy: false });
				group(out, 'rgb', fixed(sample3(p.colorTrack, age, to_rgb)), fmt_rgb);
				group(out, 'alpha', fixed(sample3(p.alphaTrack, age, to_alpha)), num);
				group(out, 'size', fixed(sample3(p.scaleTrack, age, to_size)), num);
				phases.push({
					curves: out, steady: true, tag: String.fromCharCode(97 + k),
					// sprites alive at once = count per play x life / play interval
					count: (live / groups) * interval / STEADY_LIFE_MS,
					rotation: (p.baseSpin + p.spin * age * life) * 180 / Math.PI
				});
			}

			notes.push((follows_bone ? 'follows its bone' : 'kept on the weapon') + ': drawn afresh every frame as ' + groups + ' groups of short-lived sprites (brightness assumes ' + Math.round(1000 / interval) + ' frames per second)');
		} else if (two_phase) {
			for (const [a, b] of [[0, 1], [1, 2]]) {
				const out = [];
				const seg = (track, conv) => ({ start: conv(track.values[a]), end: conv(track.values[b]), flags: 'linear', parm: null, lossy: false });
				group(out, 'rgb', seg(p.colorTrack, to_rgb), fmt_rgb);
				group(out, 'alpha', seg(p.alphaTrack, to_alpha), num);
				group(out, 'size', seg(p.scaleTrack, to_size), num);
				phases.push({ curves: out, from: a === 0 ? 0 : mid_time, to: a === 0 ? mid_time : 1 });
			}
		} else {
			const out = [];
			group(out, 'rgb', reduce_curve(p.colorTrack, to_rgb), fmt_rgb);
			group(out, 'alpha', reduce_curve(p.alphaTrack, to_alpha, true), num);
			group(out, 'size', reduce_curve(p.scaleTrack, to_size), num);
			phases.push({ curves: out, from: 0, to: 1 });
		}

		if (p.scaleTrack?.values?.some(v => Math.abs(v[0] - v[1]) > 1e-4 * Math.max(1, Math.abs(v[0]))))
			notes.push('particles are not square in WoW; the width is used for both sides');

		if (p.blendingType <= 2 || p.blendingType === 7)
			flags.push('useAlpha');

		if (p.particleType !== 0 || (p.flags & 0x40000))
			notes.push('tail / trail particles are drawn as plain sprites');

		if (flags.length > 0)
			lines.push('\tflags\t\t\t' + flags.join(' '));

		if (spawn_flags.length > 0)
			lines.push('\tspawnFlags\t\t' + spawn_flags.join(' '));

		lines.push('\tshaders', '\t[');
		for (const s of shader_names)
			lines.push('\t\t' + s);

		lines.push('\t]', '}', '');
		for (let i = 0; i < phases.length; i++) {
			const ph = phases[i];
			const out = lines.slice();
			out.splice(curve_at, 0, ...ph.curves);
			if (ph.steady) {
				const set = (prefix, text) => {
					const at = out.findIndex(l => l.startsWith(prefix));
					if (at !== -1)
						out[at] = text;

					return at;
				};

				const drop = (prefix) => {
					const at = out.findIndex(l => l.startsWith(prefix));
					if (at !== -1)
						out.splice(at, 1);
				};

				set('\tcount', '\tcount\t\t\t' + count_range(ph.count));
				set('\tlife', '\tlife\t\t\t' + STEADY_LIFE_MS);
				set('\torigin', '\torigin\t\t\t' + fx_pos.map(num).join(' '));
				drop('\trotationDelta');
				drop('\trotation');
				drop('\tdelay');
				out.splice(out.findIndex(l => l.startsWith('\tlife')) + 1, 0, '\trotation\t\t' + num(ph.rotation));
				out[2] = '\tname\t\t\tp' + p.index + ph.tag;
			} else if (phases.length > 1) {
				// this part of the particle's life, started when the part before it ends
				const span = ph.to - ph.from;
				const life_line = out.findIndex(l => l.startsWith('\tlife'));
				out[life_line] = '\tlife\t\t\t' + num(life * span * 1000);
				const delay_line = out.findIndex(l => l.startsWith('\tdelay'));
				if (delay_line !== -1)
					out.splice(delay_line, 1);

				const delay = life * ph.from * 1000;
				out.splice(life_line + 1, 0, '\tdelay\t\t\t' + (is_weapon ? num(delay) : num(delay) + ' ' + num(delay + interval)));
				out[2] = '\tname\t\t\tp' + p.index + (i === 0 ? 'a' : 'b');
			}

			prims.push(out.join('\n'));
		}

		summary.converted++;

		for (const n of notes)
			ctx.issue(label + ': ' + n);

		summary.notes.push({ emitter: p.index, bone: p.bone, ratePerSecond: rate, lifeSeconds: life, liveParticles: Math.round(rate * life), notes });
	}

	// The complete emitter data, for an engine that simulates WoW emitters itself (NicJK).
	// The original game ignores this file and plays the .efx above.
	{
		const full = with_particle_colors(build_effects_export(m2, {}), ctx.particleColors);
		const tex_paths = {};
		for (const t of full.textures) {
			const id = ctx.resolve_texture(t.index);
			tex_paths[t.index] = id ? await ctx.export_texture(id) : null;
			t.file = tex_paths[t.index];
		}

		// a sprite shader on the whole texture per emitter: the engine picks atlas cells itself
		full.exactShaders = [];
		for (const p of full.particles) {
			const one_cell = Math.max(1, p.textureRows) * Math.max(1, p.textureCols) === 1;
			let map = tex_paths[p.textures[0]];
			if (ctx.export_sprite_texture && (p.blendingType === 4 || (p.multiTexture && one_cell)))
				map = (await sprite_texture(p.multiTexture && !one_cell ? { ...p, multiTexture: false } : p)) ?? map;

			const name = 'gfx/effects/wow/' + ctx.name + '_p' + p.index + 'x';
			full.exactShaders.push(map ? name : null);
			if (map)
				result.shaders.push(sprite_shader(name, [map], p.blendingType, 0, false, false));

			// Multi-texture emitters, exactly: three live layers in one stage ("layerModulate", NicJK renderer).
			// Layers 2 and 3 lie over the whole quad and scroll; every particle starts them somewhere else and
			// at its own speed, so there are several variants of the shader and the engine picks one per particle.
			if (map && p.multiTexture && ctx.export_sprite_texture) {
				const premultiply = p.blendingType === 3 || p.blendingType === 4;
				const ids = [0, 1, 2].map(k => ctx.resolve_texture(p.textures[k]));
				if (ids.every(id => id > 0)) {
					const colors3 = (p.flags & 0x40000000) !== 0;
					const l1 = await ctx.export_sprite_texture([ids[0]], { premultiply });
					const l2 = await ctx.export_sprite_texture([ids[1]], { premultiply });
					const l3 = await ctx.export_sprite_texture([ids[2]], { premultiply, white: !colors3 });
					const stage1 = sprite_shader('x', [l1], p.blendingType, 0, false, false).split('\n').filter(l => /^\t\t(blendFunc|rgbGen|alphaGen)/.test(l));
					const blend_line = stage1.find(l => l.includes('blendFunc'));
					const rows = Math.max(1, p.textureRows), cols = Math.max(1, p.textureCols);
					const scale = p.multiTextureScale ?? [1, 1];
					const mid = p.multiTextureScrollMid ?? [[0, 0], [0, 0]], range = p.multiTextureScrollRange ?? [[0, 0], [0, 0]];
					// a small fixed random sequence: the same export gives the same files
					let seed = 0x9E3779B9 ^ (p.index * 7919);
					const rnd = () => { seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0; return seed / 4294967296; };
					const VARIANTS = 8;
					const layers_name = 'gfx/effects/wow/' + ctx.name + '_p' + p.index + 'm';
					for (let v = 0; v < VARIANTS; v++) {
						const out = [layers_name + v, '{', '\tcull disable', '\t{', '\t\tmap ' + l1, ...stage1, '\t}'];
						[l2, l3].forEach((layer_map, k) => {
							const s = scale[k] || 1;
							const du = mid[k][0] + range[k][0] * (rnd() * 2 - 1), dv = mid[k][1] + range[k][1] * (rnd() * 2 - 1);
							out.push('\t{', '\t\tmap ' + layer_map, blend_line, '\t\trgbGen identity',
								'\t\tlayerModulate' + (k === 1 ? ((p.flags & 0x20000000) !== 0 ? ' rgb4x' : ' rgb2x') : ''),
								// the quad's own corner coordinates (the image itself runs right to left), then the particle's start and scroll
								'\t\ttcMod scale ' + num(-cols * s) + ' ' + num(rows * s),
								'\t\ttcMod transform 1 0 0 1 ' + num(rnd()) + ' ' + num(rnd()),
								'\t\ttcMod scroll ' + num(du) + ' ' + num(dv), '\t}');
						});
						out.push('}', '');
						result.nativeShaders.push(out.join('\n'));
					}

					p.layerShaders = { name: layers_name, count: VARIANTS };
				}
			}
		}

		// ribbons: a sprite shader on their texture, and where their emitter goes through the model's loop
		full.ribbonShaders = [];
		for (const r of full.ribbons) {
			const map = tex_paths[r.textures?.[0]];
			// material blend mode -> the sprite blends (3 and 4: added light, the engine weighs the colour by alpha)
			const mode = m2.materials?.[r.materials?.[0]]?.blendingMode ?? 4;
			r.blend = { 0: 2, 1: 1, 2: 2, 3: 4, 4: 4, 5: 5, 6: 6, 7: 7 }[mode] ?? 4;
			r.path = ctx.ribbon_path ? ctx.ribbon_path(r.position, r.bone) : null;
			const name = 'gfx/effects/wow/' + ctx.name + '_r' + r.index;
			full.ribbonShaders.push(map && r.path ? name : null);
			if (map && r.path)
				result.shaders.push(sprite_shader(name, [map], r.blend, 0, false, false));
		}

		// (with live layers nothing is missing from a multi-texture emitter, so its light is not scaled)
		full.layerGains = full.particles.map(p => (p.layerShaders ? 1 : layer_gains[p.index] ?? 1));
		full.frames = full.particles.map(p => (ctx.emitter_frame ? ctx.emitter_frame(p.position, p.bone) : null));
		full.format = 'wow.export/effects-ja';
		full.game = {
			scale,
			axes, // rows: the loader's (x, z, -y) space -> game model space
			origin, // game units, subtracted from emitter positions for the vanilla effect
			bolt: ctx.bolt ?? null,
			kind: ctx.kind,
			vanillaEffect: null
		};
		result.native = full;
	}

	for (const r of data.ribbons) {
		const native = result.native?.ribbonShaders?.[result.native.ribbons.findIndex(x => x.index === r.index)];
		summary.skipped.push({ ribbon: r.index, reason: 'the original game has no ribbon that follows a bone' + (native ? '; the NicJK emitter module draws it' : '') });
		ctx.issue('ribbon emitter ' + r.index + (native ? ': not in the .efx (the original game has no ribbon that follows a bone); the NicJK emitter module draws it from the .m2fx' : ' not converted: the game has no ribbon that follows a bone (needs an engine extension)'));
	}

	if (prims.length === 0)
		return result;

	const effect_name = 'wow/' + ctx.name;
	const text = '// ' + ctx.name + ' - made by wow.export from World of Warcraft particle emitters\n'
		+ '// play again every ' + interval + ' ms to keep the emitters running\n'
		+ 'repeatDelay\t\t\t\t' + interval + '\n\n' + prims.join('\n');

	result.files.push({ path: 'effects/' + effect_name + '.efx', data: text });
	summary.effect = effect_name;
	if (result.native)
		result.native.game.vanillaEffect = effect_name;
	if (is_weapon)
		result.bladeEffect = effect_name;

	return result;
};

/**
 * The emitter data of a model as the text file the NicJK runtime reads (<model>.m2fx).
 * Values stay in WoW's own units and axes; the header of each part says how they sit in the game model.
 * @param {object[]} parts what convert_effects returned as `native`, one per model piece
 */
const m2fx_text = (parts, anim = null) => {
	const f = (v) => {
		const s = (Math.round(v * 100000) / 100000).toString();
		return s === '-0' ? '0' : s;
	};

	const out = ['m2fx 1', ''];
	// the model's own looped animation: frames and frames per second
	if (anim)
		out.push('anim ' + anim.frames + ' ' + anim.fps, '');

	for (const part of parts) {
		const g = part.game;
		const a = g.axes;
		out.push('part', '{');
		out.push('\tbolt "' + (g.bolt ?? '') + '"');
		// where the bolt point sits in the game model (game units) and the size of a WoW yard
		out.push('\torigin ' + (g.origin ?? [0, 0, 0]).map(f).join(' '));
		out.push('\tscale ' + f(g.scale));
		// WoW's x, y and z axes as directions in the game model
		out.push('\taxisx ' + [a[0], a[3], a[6]].map(f).join(' '));
		out.push('\taxisy ' + [-a[2], -a[5], -a[8]].map(f).join(' '));
		out.push('\taxisz ' + [a[1], a[4], a[7]].map(f).join(' '));
		const loops = part.globalSequences ?? [];
		out.push('\tloops ' + loops.length + (loops.length ? ' ' + loops.join(' ') : ''));

		// sections WoW turns to face the camera: centre in the game model, corners on the screen (left, up)
		for (const bb of part.billboards ?? []) {
			out.push('\tbillboard', '\t{');
			out.push('\t\tshader "' + bb.shader + '"');
			out.push('\t\tcenter ' + bb.center.map(f).join(' '));
			out.push('\t\tverts ' + bb.verts.length + ' ' + bb.verts.map(v => v.map(f).join(' ')).join('  '));
			out.push('\t\ttris ' + (bb.indices.length / 3) + ' ' + bb.indices.join(' '));
			if (bb.scale)
				out.push('\t\tscale ' + bb.scale.gs + ' ' + bb.scale.interp + ' ' + bb.scale.times.length + ' ' + bb.scale.times.map((t, i) => f(t) + ' ' + f(bb.scale.values[i])).join(' '));
			// spin in the plane of the screen, degrees
			if (bb.spin)
				out.push('\t\tspin ' + bb.spin.gs + ' ' + bb.spin.interp + ' ' + bb.spin.times.length + ' ' + bb.spin.times.map((t, i) => f(t) + ' ' + f(bb.spin.values[i])).join(' '));
			out.push('\t}');
		}

		// ribbons: a strip of edges left behind by their emitter, which follows the model's loop along a sampled path
		// (game model units and the emitter's up axis, every `step` ms)
		(part.ribbons ?? []).forEach((r, ri) => {
			const shader = part.ribbonShaders?.[ri];
			if (!shader || !r.path)
				return;

			const first = (t, fallback) => {
				const k = t?.timestamps?.findIndex(a => a?.length > 0) ?? -1;
				return k < 0 ? fallback : t.values[k][0];
			};

			out.push('\tribbon', '\t{');
			out.push('\t\tshader "' + shader + '"');
			out.push('\t\tblend ' + r.blend + ' rate ' + f(r.edgesPerSecond) + ' life ' + f(r.edgeLifetime) + ' rows ' + Math.max(1, r.textureRows) + ' cols ' + Math.max(1, r.textureCols));
			out.push('\t\tcolor ' + [].concat(first(r.tracks.color, [1, 1, 1])).slice(0, 3).map(f).join(' '));
			for (const key of ['alpha', 'heightAbove', 'heightBelow', 'visibility']) {
				const t = r.tracks[key];
				let times = [], values = [];
				const k = t?.timestamps?.findIndex(a => a?.length > 0) ?? -1;
				if (k >= 0) {
					times = t.timestamps[k];
					values = t.values[k];
				}

				const n = Math.min(times.length, values.length, 32);
				const cells = [];
				for (let i = 0; i < n; i++)
					cells.push(times[i] + ' ' + f(Number([].concat(values[i])[0])));

				out.push('\t\ttrack ' + key + ' ' + (t?.globalSequence ?? -1) + ' ' + (t?.interpolation ?? 0) + ' ' + n + (n ? ' ' + cells.join(' ') : ''));
			}

			out.push('\t\tpath ' + f(r.path.loop) + ' ' + f(r.path.step) + ' ' + r.path.samples.length + ' ' + r.path.samples.map(s => s.map(f).join(' ')).join('  '));
			out.push('\t}');
		});

		part.particles.forEach((p, pi) => {
			const shader = part.exactShaders?.[pi];
			if (!shader)
				return;

			out.push('\tparticle', '\t{');
			out.push('\t\tshader "' + shader + '"');
			if (p.layerShaders)
				out.push('\t\tlayers "' + p.layerShaders.name + '" ' + p.layerShaders.count);
			out.push('\t\tflags ' + (p.flags >>> 0) + ' blend ' + p.blendingType + ' emitter ' + p.emitterType + ' headtail ' + p.headOrTail + ' rows ' + Math.max(1, p.textureRows) + ' cols ' + Math.max(1, p.textureCols));
			out.push('\t\tpos ' + p.position.map(f).join(' '));
			// place (game units) and x, y, z axes of the emitter in the game model
			const fr = part.frames?.[pi];
			if (fr)
				out.push('\t\tframe ' + fr.pos.map(f).join(' ') + '  ' + fr.axes.map(a => a.map(f).join(' ')).join('  '));
			out.push('\t\tvary ' + [p.lifespanVary, p.emissionRateVary, p.scaleVary[0], p.scaleVary[1]].map(f).join(' '));
			out.push('\t\tspin ' + [p.baseSpin, p.baseSpinVary, p.spin, p.spinVary].map(f).join(' '));
			out.push('\t\tmisc ' + [p.drag, p.tailLength, (p.colorMult ?? 1) * (part.layerGains?.[pi] ?? 1), p.alphaMult ?? 1, p.compressedGravity ? 1 : 0, p.zSourceOverride ?? -1].map(f).join(' '));

			const curve = (name, track, width) => {
				const n = Math.min(track?.times?.length ?? 0, track?.values?.length ?? 0);
				const cells = [];
				for (let i = 0; i < n; i++)
					cells.push(f(track.times[i]) + ' ' + [].concat(track.values[i]).slice(0, width).map(f).join(' '));

				out.push('\t\t' + name + ' ' + n + (n ? ' ' + cells.join(' ') : ''));
			};

			curve('color', p.colorTrack, 3);
			curve('alpha', p.alphaTrack, 1);
			curve('size', p.scaleTrack, 2);
			curve('headcell', p.headCellTrack, 1);
			curve('tailcell', p.tailCellTrack, 1);

			for (const key of ['emissionSpeed', 'speedVariation', 'verticalRange', 'horizontalRange', 'gravity', 'lifespan', 'emissionRate', 'emissionAreaLength', 'emissionAreaWidth', 'zSource', 'enabled']) {
				const t = p.tracks?.[key];
				let times = [], values = [];
				if (t?.timestamps) {
					for (let s = 0; s < t.timestamps.length; s++) {
						if (t.timestamps[s]?.length > 0) {
							times = t.timestamps[s];
							values = t.values[s];
							break;
						}
					}
				}

				const n = Math.min(times.length, values.length, 32);
				const cells = [];
				for (let i = 0; i < n; i++)
					cells.push(times[i] + ' ' + f(Number(values[i])));

				out.push('\t\ttrack ' + key + ' ' + (t?.globalSequence ?? -1) + ' ' + (t?.interpolation ?? 0) + ' ' + n + (n ? ' ' + cells.join(' ') : ''));
			}

			out.push('\t}');
		});

		out.push('}', '');
	}

	return out.join('\n');
};

module.exports = { convert_effects, reduce_curve, rest_value, m2fx_text };
