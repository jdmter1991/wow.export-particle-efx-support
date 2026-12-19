/*!
	wow.export (https://github.com/Kruithne/wow.export)
	License: MIT
 */

// Jedi Academy map from exported World of Warcraft map tiles, in the NicJK "tworld" format: the drawn world (terrain,
// buildings and doodads, every model once with its placements as instances) in maps/<name>.tworld, which NicJK's
// Vulkan renderer draws; the game's .bsp holds only the collision (ground and buildings), the player starts and the
// sky, and is written by NicJK's collision BSP writer (tools: write_collision_bsp_wow.py) from the triangles saved
// here. Reads the OBJ tile export of wow.export (terrain with baked textures, placement CSVs, WMO doodad CSVs).
//
// Placements follow wow.export's Blender add-on exactly: OBJ files are Y-up (turned +90 degrees about X); an ADT
// placement sits at (MAX - X, -(MAX - Z), Y) with Euler angles (Z, X, 90 + Y) applied X then Y then Z; a WMO's doodads
// sit in the WMO placement's space with the Euler angles of their quaternion plus 90 degrees about X.

const fs = require('fs');
const fsp = fs.promises;
const path = require('path');
const { spawn } = require('child_process');
const JAMapBuilder = require('./JAMapBuilder');
const { read_obj, read_mtl, read_csv, angles_matrix } = JAMapBuilder;
const PNGWriter = require('../../png-writer');

const MAX_SIZE = 51200 / 3; // half the width of the WoW world, in yards
const UNITS_PER_YARD = 36; // 1 yard = 0.9144 m; the game's unit is an inch (39.37 per metre)
const COLLISION_LIMIT = 65000; // collision has to stay within this many units of the origin
// tworld material flags (rd-vulkan/tr_tworld.cpp): blended pass; bits 1-3 animation (1 water ripples); bits 8-15
// opacity * 255 (0 = opaque)
const TWMAT_BLEND = 1;
const TWMAT_WATER = 1 << 1;
const VIEWER_TIME_OF_DAY = 1440;
/** WoW's day in sky slices (half-minutes): every 3 hours, for the renderer's day/night sky. */
const SKY_SLICE_TIMES = [0, 360, 720, 1080, 1440, 1800, 2160, 2520];
// The direction of WoW's sun light over the day (WebWowViewerCpp, wowViewerLib/src/engine/algorithms/mathHelper.cpp:
// directionalLightPhiTable / directionalLightThetaTable, InterpTable, polarToCartesian; used by
// DayNightLightHolder::calcDirectColorDir as the exterior direct light's direction, "from the light"): polar angle
// phi and azimuth theta (radians) by time of day (0..1), WoW world axes (x north, y west, z up).
const WOW_DIR_LIGHT_PHI = [[0, 2.2165682], [0.25, 1.9198622], [0.5, 2.2165682], [0.75, 1.9198622]];
const WOW_DIR_LIGHT_THETA = [[0, 3.9269907], [0.25, 3.9269907], [0.5, 3.9269907], [0.75, 3.9269907]];
/** WebWowViewerCpp's InterpTable: piecewise linear over the day, wrapping at midnight. */
const wow_interp_table = (table, t) => {
	t = Math.min(Math.max(t, 0), 1);
	let i = 0;
	for (; i < table.length; i++)
		if (t <= table[i][0])
			break;
	const first = i !== table.length ? i : 0;
	const second = first ? first - 1 : table.length - 1;
	let td = table[first][0] - table[second][0];
	if (Math.abs(td) < 0.001)
		return table[second][1];
	if (td < 0)
		td += 1;
	let d = t - table[second][0];
	if (d < 0)
		d += 1;
	return table[second][1] + (d / td) * (table[first][1] - table[second][1]);
};
const WATER_DEPTH = 2048; // water volumes reach this far under the surface (game units; the ground stops players)
const WMO_WATER_DEPTH = 384; // a WMO pool or canal: shallow, so floors under it stay dry
// the map viewer's liquid colours by kind (LiquidRenderer LIQUID_COLORS), when LiquidType has none
// The client's preparation of WMO vertex colours (CMapObjGroup::FixColorVertexAlpha, wowdev.wiki/WMO#MOCV_chunk),
// as the map viewer does it (map-viewer/WMORenderer.js fix_color_vertex_alpha): BGRA bytes, in place.
function fix_color_vertex_alpha(colors, amb_color, wmo_flags, group_flags, trans_batch_count, batches) {
	const vert_count = colors.length / 4;
	let begin_second = 0;
	if (trans_batch_count > 0 && batches && batches.length >= trans_batch_count)
		begin_second = batches[trans_batch_count - 1].lastVertex + 1;
	const uses_exterior = !!(group_flags & (0x8 | 0x40));
	if (wmo_flags & 0x08) {
		for (let i = begin_second; i < vert_count; i++)
			colors[i * 4 + 3] = uses_exterior ? 0xFF : 0x00;
		return;
	}
	let amb_r = 0, amb_g = 0, amb_b = 0;
	if (!(wmo_flags & 0x02)) {
		amb_b = amb_color & 0xFF;
		amb_g = (amb_color >> 8) & 0xFF;
		amb_r = (amb_color >> 16) & 0xFF;
	}
	for (let i = 0; i < begin_second; i++) {
		const c = i * 4;
		colors[c] -= amb_b;
		colors[c + 1] -= amb_g;
		colors[c + 2] -= amb_r;
		const alpha = colors[c + 3] / 255.0;
		const r = colors[c + 2], g = colors[c + 1], b = colors[c];
		colors[c + 2] = Math.max(0, Math.floor((r - alpha * r) / 2));
		colors[c + 1] = Math.max(0, Math.floor((g - alpha * g) / 2));
		colors[c] = Math.max(0, Math.floor((b - alpha * b) / 2));
	}
	for (let i = begin_second; i < vert_count; i++) {
		const c = i * 4;
		const r = colors[c + 2], g = colors[c + 1], b = colors[c], a = colors[c + 3];
		colors[c + 2] = Math.min(255, Math.max(0, Math.floor(((r * a) / 64 + r - amb_r) / 2)));
		colors[c + 1] = Math.min(255, Math.max(0, Math.floor(((g * a) / 64 + g - amb_g) / 2)));
		colors[c] = Math.min(255, Math.max(0, Math.floor(((b * a) / 64 + b - amb_b) / 2)));
		colors[c + 3] = uses_exterior ? 0xFF : 0x00;
	}
}

// The Weather.db2 rows WoW's servers send as weather states (TrinityCore's WeatherState): fine, fog, drizzle,
// light / medium / heavy rain, light / medium / heavy snow, light / medium / heavy sandstorm, thunders
const WOW_WEATHER_STATES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 22, 41, 42, 86];
// WoW's storm lightning (Lightning.db2 row 12, the one a Weather row uses), for thunderstorms
const WOW_THUNDER_LIGHTNING = 12;
// The weather WoW's servers give each zone (the zone weather tables of the emulators, AzerothCore game_weather, and
// warcraft.wiki.gg's Weather effects list): Elwynn and Stormwind, Durotar and Orgrimmar, Arathi Basin rain; Alterac
// Valley snow; the other battlegrounds, Eversong and Silvermoon, and Argus none. Northrend (not in the emulators'
// tables; warcraft.wiki.gg Weather effects, 2026-03): Dragonblight rain and snow, the Storm Peaks snow; the Ulduar
// raid's only rain is scripted (Freya), and Icecrown, Crystalsong, both Dalarans and Suramar have no zone weather
// listed (Eversong's pollen and Suramar's arcane sparkles are not weather states)
const WOW_ZONE_CLIMATE = [
	['stormwind', ['rain']], ['elwynn', ['rain']], ['orgrimmar', ['rain']], ['durotar', ['rain']],
	['arathibasin', ['rain']], ['alteracvalley', ['snow']], ['tanaris', ['sand']], ['silithus', ['sand']],
	['uldum', ['sand']], ['badlands', ['sand']], ['dunmorogh', ['snow']], ['winterspring', ['snow']],
	['dragonblight', ['rain', 'snow']], ['stormpeaks', ['snow']]
];
// an AudioBuffer as a 16-bit PCM .wav (mono or stereo)
const wav16 = (buf) => {
	const ch = Math.min(buf.numberOfChannels, 2), n = buf.length, rate = buf.sampleRate;
	const out = Buffer.alloc(44 + n * ch * 2);
	out.write('RIFF', 0); out.writeUInt32LE(36 + n * ch * 2, 4); out.write('WAVE', 8); out.write('fmt ', 12);
	out.writeUInt32LE(16, 16); out.writeUInt16LE(1, 20); out.writeUInt16LE(ch, 22); out.writeUInt32LE(rate, 24);
	out.writeUInt32LE(rate * ch * 2, 28); out.writeUInt16LE(ch * 2, 32); out.writeUInt16LE(16, 34); out.write('data', 36);
	out.writeUInt32LE(n * ch * 2, 40);
	const data = [...Array(ch)].map((_, c) => buf.getChannelData(c));
	for (let i = 0, o = 44; i < n; i++)
		for (let c = 0; c < ch; c++, o += 2)
			out.writeInt16LE(Math.max(-32768, Math.min(32767, Math.round(data[c][i] * 32767))), o);
	return out;
};

const LIQUID_COLORS = {
	water: [0.0, 0.2, 0.5],
	ocean: [0.0, 0.1, 0.4],
	magma: [0.6, 0.15, 0.0],
	slime: [0.2, 0.5, 0.1]
};
const DEG = Math.PI / 180;

const slug = (s, max = 40) => (s.toLowerCase().replace(/[^a-z0-9_]+/g, '_').replace(/^_+|_+$/g, '').slice(0, max) || 'x');

// 3x3 row-major helpers
const mul3 = (a, b) => [0, 1, 2].flatMap(r => [0, 1, 2].map(c => a[r * 3] * b[c] + a[r * 3 + 1] * b[3 + c] + a[r * 3 + 2] * b[6 + c]));
const apply3 = (m, v) => [m[0] * v[0] + m[1] * v[1] + m[2] * v[2], m[3] * v[0] + m[4] * v[1] + m[5] * v[2], m[6] * v[0] + m[7] * v[1] + m[8] * v[2]];
const RX_NEG90 = [1, 0, 0, 0, 0, 1, 0, -1, 0]; // undoes the +90 about X already in the meshes

// Blender's Quaternion((w, x, y, z)).to_euler() (XYZ): angles (a, b, c) with R = Rz(c) Ry(b) Rx(a)
const quat_euler = (w, x, y, z) => {
	const r20 = 2 * (x * z - w * y), r21 = 2 * (y * z + w * x), r22 = 1 - 2 * (x * x + y * y);
	const r10 = 2 * (x * y + w * z), r00 = 1 - 2 * (y * y + z * z);
	const b = Math.asin(Math.max(-1, Math.min(1, -r20)));
	return [Math.atan2(r21, r22), b, Math.atan2(r10, r00)];
};
const euler_matrix = (a, b, c) => angles_matrix(b / DEG, c / DEG, a / DEG); // pitch = Y, yaw = Z, roll = X

class JATWorldBuilder {
	/**
	 * @param {string} export_dir folder of the wow.export OBJ map export
	 * @param {string} name map name (maps/<name>.bsp)
	 * @param {object} opts { game: folder the map is written into (a mod folder), tools: folder of
	 *   write_collision_bsp_wow.py, python: interpreter, title: shown in the game, log }
	 */
	constructor(export_dir, name, opts = {}) {
		this.dir = path.resolve(export_dir);
		this.name = slug(name, 24);
		this.game = path.resolve(opts.game ?? path.join(export_dir, this.name + '_ja'));
		this.tools = opts.tools ?? null;
		this.python = opts.python ?? 'py';
		this.title = opts.title ?? this.name;
		this.log = opts.log ?? (() => {});
		// the WoW map ID: its light (sky, sun, ambient, liquid colours) comes from the game's Light tables
		this.map_id = opts.map_id ?? globalThis.__jamap?.id ?? null;
		this.texture_dir = 'textures/wow/' + this.name.replace(/^wow_/, '');
		this.extra_shaders = []; // whole shader texts (liquids)
		this.col_instances = []; // collision-only meshes: { tris: Float32Array (mesh space, 9 per triangle), m: 12 floats }
		this.col_mesh_of = new Map(); // phys OBJ -> Float32Array | null
		this.water_boxes = []; // [[x0, y0, z0], [x1, y1, z1]] game units
		this.light = null; // WoW light at the map's middle (see read_light)
		this.unit_color = new Map(); // "<obj file>|<mtl name>" -> M2 batch colour { rgb, a } (blends_of)
		this.unit_fx_of = new Map(); // "<obj file>|<mtl name>" -> WoW effect of the batch (unit_fx)
		this.sky_shader = this.texture_dir + '/sky';
		this.issues = [];
		this.materials = []; // { shader, tex, kind }
		this.material_index = new Map(); // shader -> index
		this.textures = new Map(); // source file -> game path
		this.meshes = []; // { verts: Float32Array (8 per vertex), indexes: Uint32Array, subs: [{ material, first, count }], center, radius, collide }
		this.mesh_of = new Map(); // source OBJ + kind -> mesh index
		this.instances = []; // { mesh, m: 12 floats }
		this.files = [];
	}

	issue(text) {
		if (!this.issues.includes(text))
			this.issues.push(text);
		this.log('JA tworld: ' + text);
	}

	async write(rel, data) {
		const full = path.join(this.game, rel);
		await fsp.mkdir(path.dirname(full), { recursive: true });
		await fsp.writeFile(full, data);
		this.files.push(rel);
	}

	/** A texture file copied into the map's texture folder once: its game path without the extension. */
	async texture_ref(file) {
		let tex = this.textures.get(file.toLowerCase());
		if (!tex) {
			const taken = new Set(this.textures.values());
			const base = slug(path.basename(file, path.extname(file)), 30);
			tex = this.texture_dir + '/' + base;
			for (let n = 1; taken.has(tex); n++)
				tex = this.texture_dir + '/' + base.slice(0, 26) + '_' + n;
			const full = path.join(this.game, tex + path.extname(file).toLowerCase());
			await fsp.mkdir(path.dirname(full), { recursive: true });
			await fsp.copyFile(file, full);
			this.files.push(tex + path.extname(file).toLowerCase());
			this.textures.set(file.toLowerCase(), tex);
		}
		return tex;
	}

	/** The material (shader) of a texture file, copied into the map's texture folder once. */
	async material_for(file, kind, blend = null, color = null, fx = null) {
		// blend: how WoW draws it - 'key' (alpha test), 'blend' (alpha blend), 'add', 'mod', 'mod2x', or null (an M2's
		// default alpha test, opaque for the rest)
		if (blend === null && kind === 'm2')
			blend = 'key';
		// WoW's batch colour (M2s): the tint; its alpha is the opacity, or, where the blend has no alpha (one, one;
		// premultiplied), folded into the tint
		let tint = [1, 1, 1], opacity = 1;
		// (a cut-out or opaque batch that WoW draws partly transparent is alpha-blended, as the client does)
		if (color && color.a < 0.999 && (blend === 'key' || blend === null))
			blend = 'blend';
		if (color) {
			tint = [...color.rgb];
			if (blend === 'add' || blend === 'premul' || blend === 'mod' || blend === 'mod2x')
				tint = tint.map(v => v * color.a);
			else
				opacity = color.a;
		}
		const key = (file ?? '') + '|' + kind + '|' + blend + '|' + tint.map(v => v.toFixed(3)).join(',') + '|' + opacity.toFixed(3) + '|' + (fx?.key ?? '');
		if (this.material_index.has(key))
			return this.material_index.get(key);

		let shader = this.texture_dir + '/notexture';
		if (file) {
			try {
				await fsp.access(file);
				const tex = await this.texture_ref(file);
				shader = tex + ({ key: '_c', blend: '_b', add: '_a', addalpha: '_aa', premul: '_pa', mod: '_m', mod2x: '_m2' }[blend] ?? '');
				this.materials_tex = this.materials_tex ?? new Map();
				this.materials_tex.set(shader, { tex, kind, blend });
			} catch (e) {
				this.issue('texture not found: ' + path.relative(this.dir, file));
			}
		}

		// a WoW effect's second texture, copied the same way (maps/<name>.twfx names it)
		let fx_tex2 = null;
		if (fx?.tex2) {
			try {
				await fsp.access(fx.tex2);
				fx_tex2 = await this.texture_ref(fx.tex2);
			} catch (e) {
				this.issue('effect texture not found: ' + path.relative(this.dir, fx.tex2));
			}
		}
		const mfx = fx ? { ...fx, tex2: fx_tex2, mode: fx_tex2 ? fx.mode : (fx.mode & 4) } : null;
		const same = (a, b) => a.every((v, k) => Math.abs(v - b[k]) < 0.002);
		let index = this.materials.findIndex(m => m.shader === shader && same(m.tint ?? [1, 1, 1], tint) && Math.abs((m.opacity ?? 1) - opacity) < 0.002 && (m.fx?.key ?? '') === (mfx?.key ?? ''));
		if (index < 0) {
			index = this.materials.length;
			// (blended materials go to the renderer's blended pass, drawn after the opaque world; the opacity in flag
			// bits 8-15, 0 = opaque)
			const a8 = opacity < 0.999 ? Math.max(1, Math.round(opacity * 255)) : 0;
			this.materials.push({ shader, kind, tint, opacity, fx: mfx, flags: (['blend', 'add', 'addalpha', 'premul', 'mod', 'mod2x'].includes(blend) ? TWMAT_BLEND : 0) | (a8 << 8) });
		}
		this.material_index.set(key, index);
		return index;
	}

	/**
	 * Texture layer count of each of a tile's 256 chunks (row * 16 + column), from the tile's _tex0.adt in the game
	 * data (the export folder is named after the map's directory), or null.
	 */
	async chunk_layers(tile) {
		const m = /^adt_(\d+)_(\d+)\.obj$/i.exec(tile);
		if (!m)
			return null;
		const core = require('../../core');
		if (!core.view?.casc)
			return null;
		const ADTLoader = require('../loaders/ADTLoader');
		const map_dir = path.basename(this.dir).toLowerCase();
		const data = await core.view.casc.getFileByName('world/maps/' + map_dir + '/' + map_dir + '_' + m[1] + '_' + m[2] + '_tex0.adt');
		const adt = new ADTLoader(data);
		adt.loadTex({ flags: 0 });
		return adt.texChunks.map(c => c?.layers?.length ?? 0);
	}

	/**
	 * How WoW blends each material of an exported model (OBJ material name -> 'key' / 'blend' / 'add' / 'mod' /
	 * 'mod2x'), from the JSON wow.export writes next to the OBJ. Opaque materials are left out.
	 */
	async blends_of(file) {
		const out = new Map();
		let j;
		try {
			j = JSON.parse(await fsp.readFile(file.replace(/\.obj$/i, '.json'), 'utf8'));
		} catch (e) {
			return out;
		}
		const textures = j.textures ?? [];
		const set = (name, mode) => {
			if (name && mode && !out.has(name))
				out.set(name, mode);
		};
		if (j.fileType === 'wmo') {
			// WMO blend modes: 0 opaque, 1 alpha key, 2 alpha, 3 additive, 4 modulate, 5 modulate 2x, 6+ additive kinds
			const modes = [null, 'key', 'blend', 'addalpha', 'mod', 'mod2x', 'add', 'add'];
			for (const m of j.materials ?? []) {
				const t = textures.find(t => t.fileDataID === m.texture1);
				set(t?.mtlName, modes[m.blendMode] ?? null);
			}
		} else {
			// M2 blending modes: 0 opaque, 1 alpha key, 2 alpha, 3 no-alpha add, 4 add, 5 mod, 6 mod2x, 7 blend add
			const modes = ['key', 'key', 'blend', 'add', 'addalpha', 'mod', 'mod2x', 'premul'];
			for (const u of j.skin?.textureUnits ?? []) {
				const mode = modes[j.materials?.[u.materialIndex]?.blendingMode] ?? 'key';
				const tex = textures[j.textureCombos?.[u.textureComboIndex]];
				// (a texture drawn both opaque and blended keeps the first, the base layer)
				set(tex?.mtlName, mode);
				// WoW's colour of the batch at the first frame of the first animation: the colour track (rgb) and its
				// alpha track, times the texture weight (M2 colors / textureWeights via transparencyLookup)
				if (tex?.mtlName && !this.unit_color.has(file + '|' + tex.mtlName)) {
					const first = (track) => track?.values?.[0]?.[0] ?? track?.values?.find?.(v => v?.length)?.[0];
					let rgb = [1, 1, 1], a = 1;
					const col = (u.colorIndex !== undefined && u.colorIndex !== 0xFFFF) ? j.colors?.[u.colorIndex] : null;
					if (col) {
						const c = first(col.color);
						if (Array.isArray(c) && c.length >= 3)
							rgb = c.slice(0, 3).map(v => Math.min(Math.max(+v, 0), 1));
						const ca = first(col.alpha);
						if (ca !== undefined)
							a *= Math.min(Math.max(ca / 32767, 0), 1);
					}
					const wi = j.transparencyLookup?.[u.textureWeightComboIndex ?? u.transparencyIndex ?? -1];
					const w = wi !== undefined ? first(j.textureWeights?.[wi]) : undefined;
					if (w !== undefined)
						a *= Math.min(Math.max(w / 32767, 0), 1);
					if (rgb.some(v => v < 0.999) || a < 0.999)
						this.unit_color.set(file + '|' + tex.mtlName, { rgb, a });
				}
				// WoW's effect cards (fog, mist, light shafts, clouds): two-texture combiners, scrolling textures, fading
				// when seen edge-on - see unit_fx
				const fx = (tex?.mtlName && mode !== 'key') ? this.unit_fx(j, u, file) : null;
				if (fx && !this.unit_fx_of.has(file + '|' + tex.mtlName))
					this.unit_fx_of.set(file + '|' + tex.mtlName, fx);
			}
		}
		return out;
	}

	/**
	 * How WoW draws a blended M2 batch beyond its first texture, for NicJK's tworld renderer (maps/<name>.twfx): the
	 * pixel combiner of two textures (Combiners_Mod_Mod: t1 x t2, Mod_Mod2x: 2 x t1 x t2; the map viewer's
	 * mpv_m2.fragment), the second texture on the model's second UV set (Diffuse_T1_T2), the fade of a card seen
	 * edge-on (Diffuse_EdgeFade_*: alpha x (N.V)^2, mpv_m2.vertex calc_edge_fade) and the textures' scrolling (the
	 * texture transforms' translation track, in UV per second). Null for an ordinary batch.
	 */
	unit_fx(j, u, file) {
		const ShaderMapper = require('../ShaderMapper');
		const n = u.textureCount ?? 1;
		let vs = '', ps = '';
		try {
			vs = ShaderMapper.getVertexShader(n, u.shaderID) ?? '';
			ps = ShaderMapper.getPixelShader(n, u.shaderID) ?? '';
		} catch (e) {
			return null;
		}
		const textures = j.textures ?? [];
		const scroll = (k) => {
			const ti = j.textureTransformsLookup?.[u.textureTransformComboIndex + k];
			const tr = (ti !== undefined && ti !== 0xFFFF && ti >= 0) ? j.textureTransforms?.[ti]?.translation : null;
			const ts = tr?.timestamps?.[0], vs_ = tr?.values?.[0];
			if (!ts || !vs_ || ts.length < 2 || vs_.length < 2 || ts[ts.length - 1] <= ts[0])
				return [0, 0];
			const dt = (ts[ts.length - 1] - ts[0]) / 1000, a = vs_[0], b = vs_[vs_.length - 1];
			return [(b[0] - a[0]) / dt, (b[1] - a[1]) / dt];
		};
		let mode = 0, tex2 = null;
		if (n >= 2 && /^Combiners_Mod_Mod(2x)?(_Depth)?$/.test(ps)) {
			const t2 = textures[j.textureCombos?.[u.textureComboIndex + 1]];
			if (t2?.fileNameExternal) {
				tex2 = path.resolve(path.dirname(file), t2.fileNameExternal);
				mode = (/Mod2x/.test(ps) ? 2 : 1) | 8 | (/_T1_T2$/.test(vs) ? 16 : 0);
			}
		}
		if (/EdgeFade/.test(vs))
			mode |= 4;
		const s1 = scroll(0), s2 = tex2 ? scroll(1) : [0, 0];
		if (!mode && !s1[0] && !s1[1])
			return null;
		const f = (v) => v.toFixed(6);
		return { mode, s1, s2, tex2, key: mode + ':' + s1.map(f) + ':' + s2.map(f) + ':' + (tex2 ?? '') };
	}

	/**
	 * The second UV set of an M2 (its vertices in the order of the OBJ's positions, as M2Exporter writes them), or
	 * null when the model cannot be read.
	 */
	async m2_uv2(file) {
		try {
			const j = JSON.parse(await fsp.readFile(file.replace(/\.obj$/i, '.json'), 'utf8'));
			const core = require('../../core');
			if (!j.fileDataID || !core.view?.casc)
				return null;
			const M2Loader = require('../loaders/M2Loader');
			const m = new M2Loader(await core.view.casc.getFile(j.fileDataID));
			await m.load();
			return m.uv2 ?? null;
		} catch (e) {
			return null;
		}
	}

	/**
	 * One OBJ as a mesh: corners welded into vertices, triangles grouped by material.
	 * @param {function} place (x, y, z of the OBJ, Y-up) -> mesh-local position (game units)
	 * @param {function} turn normal -> mesh-local normal
	 */
	async mesh_for(file, kind, place, turn, key = file.toLowerCase() + '|' + kind, keep_tri = null) {
		if (this.mesh_of.has(key))
			return this.mesh_of.get(key);

		let index = -1;
		try {
			const obj = await read_obj(file);
			const mtl = obj.mtllib ? await read_mtl(path.resolve(path.dirname(file), obj.mtllib)) : new Map();
			const blends = kind === 'terrain' ? new Map() : await this.blends_of(file);
			const verts = [], indexes = [], subs = [];
			const weld = new Map();
			// a WMO's vertex light (MOCV, as the client prepares it) per OBJ position: see wmo_vertex_light
			const wl = kind === 'wmo' ? await this.wmo_vertex_light(file, obj.positions.length / 3) : null;
			const vlight = wl ? [] : null;
			const P = new Map(), N = new Map();
			const pos_of = (i) => { let p = P.get(i); if (!p) P.set(i, p = place(obj.positions[i * 3], obj.positions[i * 3 + 1], obj.positions[i * 3 + 2])); return p; };
			const nrm_of = (i) => { let n = N.get(i); if (!n) { n = turn([obj.normals[i * 3], obj.normals[i * 3 + 1], obj.normals[i * 3 + 2]]); const l = Math.hypot(...n) || 1; N.set(i, n = n.map(v => v / l)); } return n; };
			const lo = [Infinity, Infinity, Infinity], hi = [-Infinity, -Infinity, -Infinity];
			let uv2 = null;		// the M2's second UV set once a material needs it (false: not readable)
			const vidx = [];	// the OBJ position of each vertex
			for (let [material, corners] of obj.groups) {
				if (corners.length === 0)
					continue;
				if (keep_tri) {
					const kept = [];
					for (let t = 0; t + 2 < corners.length; t += 3)
						if (keep_tri(obj, corners[t], corners[t + 1], corners[t + 2]))
							kept.push(corners[t], corners[t + 1], corners[t + 2]);
					if (kept.length === 0)
						continue;
					corners = kept;
				}
				const fx = kind === 'm2' ? (this.unit_fx_of.get(file + '|' + material) ?? null) : null;
				const mat = await this.material_for(mtl.get(material) ?? null, kind, blends.get(material) ?? null, this.unit_color.get(file + '|' + material) ?? null, fx);
				// a WoW effect whose second texture lies on the model's second UV set: that set for the whole mesh
				if ((this.materials[mat]?.fx?.mode & 16) && uv2 === null)
					uv2 = (await this.m2_uv2(file)) ?? false;
				const first = indexes.length;
				for (const c of corners) {
					const k = c[0] + '/' + c[1] + '/' + c[2];
					let v = weld.get(k);
					if (v === undefined) {
						v = verts.length / 8;
						weld.set(k, v);
						const p = pos_of(c[0]);
						const n = c[2] >= 0 ? nrm_of(c[2]) : [0, 0, 1];
						const u = c[1] >= 0 ? obj.uvs[c[1] * 2] : 0, t = c[1] >= 0 ? obj.uvs[c[1] * 2 + 1] : 0;
						verts.push(p[0], p[1], p[2], n[0], n[1], n[2], u, 1 - t);
						vidx.push(c[0]);
						if (vlight)
							vlight.push(wl.rgba[c[0] * 4], wl.rgba[c[0] * 4 + 1], wl.rgba[c[0] * 4 + 2], wl.rgba[c[0] * 4 + 3]);
						for (let a = 0; a < 3; a++) {
							lo[a] = Math.min(lo[a], p[a]);
							hi[a] = Math.max(hi[a], p[a]);
						}
					}
					indexes.push(v);
				}
				subs.push({ material: mat, first, count: indexes.length - first });
			}
			if (indexes.length === 0)
				throw new Error('no triangles');
			// (submeshes of one material merged: the renderer draws a submesh per material)
			const center = [0, 1, 2].map(a => (lo[a] + hi[a]) / 2);
			let radius = 0;
			for (let i = 0; i < verts.length; i += 8)
				radius = Math.max(radius, Math.hypot(verts[i] - center[0], verts[i + 1] - center[1], verts[i + 2] - center[2]));
			// (the M2's UVs are stored as they are, like the first set: the OBJ's v is 1 - v, flipped back above)
			let uv2_out = null;
			if (uv2) {
				uv2_out = new Float32Array(vidx.length * 2);
				vidx.forEach((pi, k) => { uv2_out[k * 2] = uv2[pi * 2] ?? 0; uv2_out[k * 2 + 1] = uv2[pi * 2 + 1] ?? 0; });
			} else if (uv2 === false) {
				this.issue('second UV set not read: ' + path.relative(this.dir, file) + ' (its effect uses the first)');
			}
			index = this.meshes.length;
			this.meshes.push({ verts: new Float32Array(verts), indexes: new Uint32Array(indexes), subs, center, radius, kind, file,
				vlight: vlight ? Uint8Array.from(vlight) : null, int_amb: wl ? wl.int_amb : null, uv2: uv2_out,
				vidx: kind === 'terrain' ? Uint32Array.from(vidx) : null });
		} catch (e) {
			this.issue('model not converted: ' + path.relative(this.dir, file) + ' (' + e.message + ')');
		}
		this.mesh_of.set(key, index);
		return index;
	}

	/**
	 * A WMO's vertex light, per position of its OBJ export (the groups with render batches, in order, as
	 * WMOExporter writes them): RGBA bytes, rgb = the client's precomputed light (MOCV after
	 * CMapObjGroup::FixColorVertexAlpha, wowdev.wiki/WMO; the map viewer's fix_color_vertex_alpha), used by the
	 * renderer as 2 x rgb / 255 (WebWowViewerCpp wmoShader: calcLight(..., vColor.rgb * 2.0, ...)), a = how much the
	 * vertex is lit from outside (255: an exterior or exterior-lit group; 0: interior, lit by its vertex light and the
	 * WMO's ambient colour only). A group without MOCV: no vertex light, lit from outside if the group is exterior.
	 * Also int_amb: the WMO's ambient colour (MOHD), the interior groups' ambient. Null where the WMO cannot be read.
	 */
	async wmo_vertex_light(file, count) {
		let j;
		try {
			j = JSON.parse(await fsp.readFile(file.replace(/\.obj$/i, '.json'), 'utf8'));
		} catch (e) {
			return null;
		}
		const id = j.fileDataID;
		const core = require('../../core');
		if (!id || !core.view?.casc)
			return null;
		try {
			const WMOLoader = require('../loaders/WMOLoader');
			const wmo = new WMOLoader(await core.view.casc.getFile(id), id);
			await wmo.load();
			const rgba = new Uint8Array(count * 4);
			for (let i = 0; i < count; i++)
				rgba[i * 4 + 3] = 255;
			const amb = wmo.ambientColor ?? 0, wflags = wmo.flags ?? 0;
			let o = 0;
			for (let g = 0; g < wmo.groupCount; g++) {
				const group = await wmo.getGroup(g);
				if (!group.renderBatches || group.renderBatches.length === 0)
					continue;
				const n = group.vertices.length / 3;
				const gf = group.flags ?? 0;
				const exterior = (gf & (0x8 | 0x40)) !== 0;
				const src = group.vertexColours?.[0];
				if (src && src.length >= n * 4) {
					const c = Uint8Array.from(src.subarray ? src.subarray(0, n * 4) : src.slice(0, n * 4));
					fix_color_vertex_alpha(c, amb, wflags, gf, group.numBatchesA ?? 0, group.renderBatches);
					for (let v = 0; v < n && o + v < count; v++) {
						// (BGRA in the file; an exterior-lit group takes the outside light whatever the alpha:
						// WebWowViewerCpp wmoShader, mix(vColor.w, 1, isExteriorLit))
						rgba[(o + v) * 4] = c[v * 4 + 2];
						rgba[(o + v) * 4 + 1] = c[v * 4 + 1];
						rgba[(o + v) * 4 + 2] = c[v * 4];
						rgba[(o + v) * 4 + 3] = (gf & 0x40) ? 255 : c[v * 4 + 3];
					}
				} else {
					for (let v = 0; v < n && o + v < count; v++)
						rgba[(o + v) * 4 + 3] = exterior ? 255 : 0;
				}
				o += n;
			}
			if (o !== count)
				this.issue('WMO vertex light: ' + path.basename(file) + ' has ' + o + ' vertices in its groups, the OBJ ' + count);
			return { rgba, int_amb: [(amb >> 16) & 255, (amb >> 8) & 255, amb & 255].map(v => v / 255) };
		} catch (e) {
			this.issue('WMO vertex light not read: ' + path.basename(file) + ' (' + e.message + ')');
			return null;
		}
	}

	/**
	 * maps/<name>.twvl: the WMOs' vertex light for NicJK's WoW lighting mode. "TWVL", version 1, vertex count,
	 * mesh count, then 4 bytes per vertex of the world file (rgb: precomputed light, used as 2 x rgb / 255; a: 255 =
	 * lit from outside .. 0 = interior), then per mesh its interior ambient colour (3 floats). Only when a mesh has any.
	 */
	async write_vertex_light() {
		if (!this.meshes.some(m => m.vlight))
			return;
		let nv = 0;
		for (const m of this.meshes)
			nv += m.verts.length / 8;
		const buf = Buffer.alloc(16 + nv * 4 + this.meshes.length * 12);
		buf.write('TWVL', 0, 'latin1');
		buf.writeUInt32LE(1, 4); buf.writeUInt32LE(nv, 8); buf.writeUInt32LE(this.meshes.length, 12);
		let o = 16;
		for (const m of this.meshes) {
			const n = m.verts.length / 8;
			for (let v = 0; v < n; v++, o += 4) {
				if (m.vlight) {
					buf[o] = m.vlight[v * 4]; buf[o + 1] = m.vlight[v * 4 + 1]; buf[o + 2] = m.vlight[v * 4 + 2]; buf[o + 3] = m.vlight[v * 4 + 3];
				} else {
					buf[o + 3] = 255;
				}
			}
		}
		for (const m of this.meshes) {
			const a = m.int_amb ?? [0, 0, 0];
			buf.writeFloatLE(a[0], o); buf.writeFloatLE(a[1], o + 4); buf.writeFloatLE(a[2], o + 8);
			o += 12;
		}
		await this.write('maps/' + this.name + '.twvl', buf);
	}

	/**
	 * maps/<name>.twfx and maps/<name>.tuv2: WoW's effect cards (unit_fx) for NicJK's tworld renderer. .twfx is text,
	 * "twfx 1", then one line per material with an effect: material index, mode (1 = t1 x t2, 2 = 2 x t1 x t2, + 4
	 * edge fade, + 8 second texture, + 16 the second texture on the second UV set), the first texture's scroll u v
	 * and the second's (UV per second), the second texture (or -). .tuv2: "TUV2", version 1, entry count, then per
	 * mesh with a second UV set its index, vertex count and two floats per vertex. Only when the map has any.
	 */
	async write_effects() {
		const lines = [];
		this.materials.forEach((m, i) => {
			if (m.fx && (m.fx.mode || m.fx.s1.some(v => v) || m.fx.s2.some(v => v)))
				lines.push([i, m.fx.mode, ...m.fx.s1, ...m.fx.s2].map(v => Number.isInteger(v) ? v : v.toFixed(6)).join(' ') + ' ' + (m.fx.tex2 ?? '-'));
		});
		if (lines.length)
			await this.write('maps/' + this.name + '.twfx', 'twfx 1\n' + lines.join('\n') + '\n');
		const with_uv2 = this.meshes.map((m, i) => [m, i]).filter(([m]) => m.uv2 && m.uv2.length === m.verts.length / 4);
		if (with_uv2.length) {
			let size = 12;
			for (const [m] of with_uv2)
				size += 8 + m.uv2.length * 4;
			const buf = Buffer.alloc(size);
			buf.write('TUV2', 0, 'latin1');
			buf.writeUInt32LE(1, 4); buf.writeUInt32LE(with_uv2.length, 8);
			let o = 12;
			for (const [m, i] of with_uv2) {
				buf.writeUInt32LE(i, o); buf.writeUInt32LE(m.uv2.length / 2, o + 4); o += 8;
				for (const v of m.uv2) { buf.writeFloatLE(v, o); o += 4; }
			}
			await this.write('maps/' + this.name + '.tuv2', buf);
		}
		if (lines.length)
			this.log('JA tworld: ' + lines.length + ' materials with WoW effects (maps/' + this.name + '.twfx), ' + with_uv2.length + ' meshes with a second UV set');
	}

	/**
	 * An M2's own collision mesh (<model>.phys.obj, written by wow.export with "export collision"), placed like the
	 * model: what WoW lets players bump into (tree trunks, crates, fences), not the leaves and grass.
	 */
	async place_collision(file, rot, scale, origin, model_place) {
		const phys = file.replace(/\.obj$/i, '.phys.obj');
		let tris = this.col_mesh_of.get(phys.toLowerCase());
		if (tris === undefined) {
			tris = null;
			try {
				const obj = await read_obj(phys);
				const out = [];
				for (const [, corners] of obj.groups)
					for (const c of corners) {
						const i = c[0] * 3;
						out.push(...model_place(obj.positions[i], obj.positions[i + 1], obj.positions[i + 2]));
					}
				if (out.length >= 9)
					tris = new Float32Array(out);
			} catch (e) {
				// (no collision mesh: the model is walked through, as in WoW)
			}
			this.col_mesh_of.set(phys.toLowerCase(), tris);
		}
		this.place_tris(tris, rot, scale, origin);
	}

	/**
	 * A WMO's liquids (MLIQ of its groups, from the JSON next to the OBJ): meshes in mesh space per liquid kind, and
	 * the rows of liquid cells (four mesh-space corners and the kind) for water volumes. Cached per WMO.
	 * The map viewer leaves these out; WoW draws them (canals, fountains, pools inside buildings).
	 */
	async wmo_liquids(file, model_place) {
		const key = file.toLowerCase();
		this.wmo_liq_of = this.wmo_liq_of ?? new Map();
		if (this.wmo_liq_of.has(key))
			return this.wmo_liq_of.get(key);
		let out = null;
		try {
			const j = JSON.parse(await fsp.readFile(file.replace(/\.obj$/i, '.json'), 'utf8'));
			const UNIT = 4.1666625;
			const parts = new Map(), rows = [];
			for (const g of j.groups ?? []) {
				const lq = g.liquid;
				if (g.enabled === false || !lq || !lq.vertices?.length || !lq.tiles?.length)
					continue;
				for (let ty = 0; ty < lq.tileY; ty++) {
					let run = -1, run_info = null;
					for (let tx = 0; tx <= lq.tileX; tx++) {
						const tile = tx < lq.tileX ? lq.tiles[ty * lq.tileX + tx] : 0x0F;
						const on = (tile & 0x0F) !== 0x0F;
						// the kind: the group's LiquidType when the WMO says so (MOHD flag 4), else the tile's legacy kind
						const type = on ? (((j.flags ?? 0) & 4) && g.liquidType ? g.liquidType : [1, 2, 3, 4][tile & 3]) : 0;
						const info = on ? await this.liquid_info(type, 0) : null;
						const P = (x, y) => {
							const v = lq.vertices[y * lq.vertX + x];
							const wx = lq.corner[0] + x * UNIT, wy = lq.corner[1] + y * UNIT, wz = v?.height ?? lq.corner[2];
							return model_place(wx, wz, -wy);
						};
						if (on) {
							let part = parts.get(info);
							if (!part)
								parts.set(info, part = { verts: [], indexes: [] });
							const base = part.verts.length / 8;
							for (const [x, y] of [[tx, ty], [tx + 1, ty], [tx, ty + 1], [tx + 1, ty + 1]]) {
								const p = P(x, y);
								const wx = lq.corner[0] + x * UNIT, wy = lq.corner[1] + y * UNIT;
								part.verts.push(p[0], p[1], p[2], 0, 0, 1, wx * 0.06 * (info.float0 || 1), wy * 0.06 * (info.float0 || 1));
							}
							part.indexes.push(base, base + 1, base + 2, base + 1, base + 3, base + 2);
						}
						// rows of cells of one kind become water volumes
						if (run >= 0 && (!on || info !== run_info)) {
							if (run_info.category !== 'magma')
								rows.push({ corners: [P(run, ty), P(tx, ty), P(run, ty + 1), P(tx, ty + 1)] });
							run = -1;
						}
						if (on && run < 0) {
							run = tx;
							run_info = info;
						}
					}
				}
			}
			const meshes = [];
			for (const [info, part] of parts) {
				const material = await this.liquid_material(info);
				const verts = new Float32Array(part.verts);
				const lo = [Infinity, Infinity, Infinity], hi = [-Infinity, -Infinity, -Infinity];
				for (let i = 0; i < verts.length; i += 8)
					for (let a = 0; a < 3; a++) {
						lo[a] = Math.min(lo[a], verts[i + a]);
						hi[a] = Math.max(hi[a], verts[i + a]);
					}
				const center = [0, 1, 2].map(a => (lo[a] + hi[a]) / 2);
				let radius = 0;
				for (let i = 0; i < verts.length; i += 8)
					radius = Math.max(radius, Math.hypot(verts[i] - center[0], verts[i + 1] - center[1], verts[i + 2] - center[2]));
				meshes.push(this.meshes.length);
				this.meshes.push({ verts, indexes: new Uint32Array(part.indexes), subs: [{ material, first: 0, count: part.indexes.length }], center, radius, kind: 'liquid', file });
			}
			if (meshes.length || rows.length)
				out = { meshes, rows };
		} catch (e) {
			out = null;
		}
		this.wmo_liq_of.set(key, out);
		return out;
	}

	/** Place a WMO's liquids: their meshes, and water volumes around each row of cells (world-space bounds). */
	place_wmo_liquids(liq, rot, scale, origin) {
		if (!liq)
			return;
		for (const mesh of liq.meshes)
			this.place(mesh, rot, scale, origin);
		const r = rot.map(v => v * scale);
		for (const row of liq.rows) {
			const pts = row.corners.map(p => [r[0] * p[0] + r[1] * p[1] + r[2] * p[2] + origin[0], r[3] * p[0] + r[4] * p[1] + r[5] * p[2] + origin[1], r[6] * p[0] + r[7] * p[1] + r[8] * p[2] + origin[2]]);
			const top = Math.max(...pts.map(p => p[2]));
			this.water_boxes.push([
				[Math.min(...pts.map(p => p[0])), Math.min(...pts.map(p => p[1])), top - WMO_WATER_DEPTH],
				[Math.max(...pts.map(p => p[0])), Math.max(...pts.map(p => p[1])), top]
			]);
		}
	}

	/** A collision-only placement of mesh-space triangles. */
	place_tris(tris, rot, scale, origin) {
		if (!tris || tris.length < 9)
			return;
		const r = rot.map(v => v * scale);
		this.col_instances.push({ tris, m: [r[0], r[1], r[2], origin[0], r[3], r[4], r[5], origin[1], r[6], r[7], r[8], origin[2]] });
	}

	/**
	 * What WoW collides with in a WMO: the triangles of its groups (LOD 0, the groups the export enabled) flagged
	 * collidable in MOPY / MPY2 - collision faces (also the invisible ones, material 0xFF) and render faces that are
	 * not detail. Read from the group files in the game data (ids in the JSON next to the OBJ), in mesh space.
	 * Null when that is not possible (the render mesh is solid then).
	 */
	async wmo_collision(file, model_place) {
		const key = file.toLowerCase();
		this.wmo_col_of = this.wmo_col_of ?? new Map();
		if (this.wmo_col_of.has(key))
			return this.wmo_col_of.get(key);
		let out = null;
		try {
			const core = require('../../core');
			const j = JSON.parse(await fsp.readFile(file.replace(/\.obj$/i, '.json'), 'utf8'));
			const groups = j.groups ?? [];
			const ids = j.groupIDs ?? [];
			if (!core.view?.casc || groups.length === 0 || ids.length < groups.length)
				throw new Error('no group ids');
			const tris = [];
			for (let g = 0; g < groups.length; g++) {
				if (groups[g].enabled === false)
					continue;
				const data = await core.view.casc.getFile(ids[g]);
				let flags = null, flag_size = 1, indices = null, verts = null;
				const read_chunks = (end) => {
					while (data.offset + 8 <= end) {
						const id = data.readUInt32LE(), size = data.readUInt32LE(), next = data.offset + size;
						if (id === 0x4D4F4750) { // MOGP: 68-byte header, then the group's chunks
							data.move(68);
							read_chunks(next);
						} else if (id === 0x4D4F5059) { // MOPY: flags u8, material u8
							flags = data.readUInt8(size); flag_size = 2;
						} else if (id === 0x4D505932) { // MPY2: flags u16, material u16
							flags = data.readUInt16LE(size / 2); flag_size = 2;
							flags.mpy2 = true;
						} else if (id === 0x4D4F5649) { // MOVI
							indices = data.readUInt16LE(size / 2);
						} else if (id === 0x4D4F5658) { // MOVX
							indices = data.readUInt32LE(size / 4);
						} else if (id === 0x4D4F5654) { // MOVT
							verts = data.readFloatLE(size / 4);
						}
						data.seek(next);
					}
				};
				read_chunks(data.byteLength);
				if (!flags || !indices || !verts)
					throw new Error('group ' + g + ' without collision data');
				for (let t = 0; t * 3 + 2 < indices.length; t++) {
					const f = flags.mpy2 ? flags[t * 2] : flags[t * 2], mat = flags.mpy2 ? flags[t * 2 + 1] : flags[t * 2 + 1];
					const collidable = (f & 0x08) || ((f & 0x20) && !(f & 0x04)) || mat === (flags.mpy2 ? 0xFFFF : 0xFF);
					if (!collidable)
						continue;
					for (let k = 0; k < 3; k++) {
						const v = indices[t * 3 + k] * 3;
						// (the OBJ's axes: x, z, -y of the file)
						tris.push(...model_place(verts[v], verts[v + 2], -verts[v + 1]));
					}
				}
			}
			if (tris.length === 0)
				throw new Error('no face is flagged collidable');
			out = new Float32Array(tris);
		} catch (e) {
			this.issue('WMO collision flags not read for ' + path.basename(file) + ' (' + e.message + '): its drawn mesh is solid');
			out = null;
		}
		this.wmo_col_of.set(key, out);
		return out;
	}

	/** Place a mesh: rotation (3x3, applied to the mesh), uniform scale and origin (game units). */
	place(mesh, rot, scale, origin) {
		if (mesh < 0)
			return;
		const m = this.meshes[mesh];
		const r = rot.map(v => v * scale);
		const mat = [r[0], r[1], r[2], origin[0], r[3], r[4], r[5], origin[1], r[6], r[7], r[8], origin[2]];
		const c = apply3(r, m.center);
		this.instances.push({ mesh, m: mat, center: [c[0] + origin[0], c[1] + origin[1], c[2] + origin[2]], radius: m.radius * scale });
	}

	async build() {
		const S = UNITS_PER_YARD;
		const entries = await fsp.readdir(this.dir);
		const tiles = entries.filter(f => /^adt_\d+_\d+\.obj$/i.test(f)).sort();
		if (tiles.length === 0)
			throw new Error('No map tiles (adt_X_Y.obj) in ' + this.dir + '. Export the map tiles as OBJ first.');

		// centre: the middle of the terrain's extent (yards, Z up)
		const lo = [Infinity, Infinity, Infinity], hi = [-Infinity, -Infinity, -Infinity];
		const tile_mid = new Map();
		for (const tile of tiles) {
			const obj = await read_obj(path.join(this.dir, tile));
			const tl = [Infinity, Infinity], th = [-Infinity, -Infinity];
			for (let i = 0; i < obj.positions.length; i += 3) {
				tl[0] = Math.min(tl[0], obj.positions[i]); th[0] = Math.max(th[0], obj.positions[i]);
				tl[1] = Math.min(tl[1], -obj.positions[i + 2]); th[1] = Math.max(th[1], -obj.positions[i + 2]);
			}
			tile_mid.set(tile, [(tl[0] + th[0]) / 2, (tl[1] + th[1]) / 2]);
			for (let i = 0; i < obj.positions.length; i += 3) {
				const g = [obj.positions[i], -obj.positions[i + 2], obj.positions[i + 1]];
				for (let k = 0; k < 3; k++) {
					lo[k] = Math.min(lo[k], g[k]);
					hi[k] = Math.max(hi[k], g[k]);
				}
			}
		}
		// The middle: where the buildings are (the playable part of a WoW map - a battleground's bases, a city - is
		// built up; the tiles around it are scenery), else the middle of the terrain. The player starts are nearest it
		// and the collision reaches 65000 units from it.
		const centre = [(lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2, lo[2]];
		{
			// (the densest group of buildings: a map with several built-up areas far apart - a raid - keeps the
			// biggest one in the middle)
			const pts = [];
			for (const csv_file of entries.filter(f => /^adt_\d+_\d+_ModelPlacementInformation\.csv$/i.test(f)))
				for (const row of await read_csv(path.join(this.dir, csv_file)))
					if ((row.Type ?? '').toLowerCase() === 'wmo')
						pts.push([MAX_SIZE - parseFloat(row.PositionX), -(MAX_SIZE - parseFloat(row.PositionZ))]);
			if (pts.length > 0) {
				const R = 800;
				let best = pts[0], best_n = -1;
				for (const p of pts) {
					const n = pts.filter(q => Math.hypot(q[0] - p[0], q[1] - p[1]) < R).length;
					if (n > best_n)
						[best, best_n] = [p, n];
				}
				const near = pts.filter(q => Math.hypot(q[0] - best[0], q[1] - best[1]) < R);
				centre[0] = near.reduce((s, q) => s + q[0], 0) / near.length;
				centre[1] = near.reduce((s, q) => s + q[1], 0) / near.length;
			}
		}
		// Better: the playable area as the game's own world map shows it (UiMapAssignment: a battleground's field, a
		// city, a raid's floor). Scenery can be more built up than the playable part (Isle of Conquest's ridge,
		// Elwynn Forest beside Stormwind), so this wins where the map has one.
		const play = await this.playable_region(centre);
		if (play) {
			centre[0] = (play.region[1] + play.region[4]) / 2;
			centre[1] = -(play.region[0] + play.region[3]) / 2;
		}
		// what lies further than this from the middle is left out (yards)
		const keep_radius = this.keep_radius ?? 3000;
		const too_far = (yards) => Math.hypot(yards[0] - centre[0], yards[1] - centre[1]) > keep_radius;
		this.centre = centre;
		const to_game = (g) => [(g[0] - centre[0]) * S, (g[1] - centre[1]) * S, (g[2] - centre[2]) * S];
		// the playable area in game units (x0, y0, x1, y1): the player starts go in it
		this.play_box = play ? [(play.region[1] - centre[0]) * S, (-play.region[3] - centre[1]) * S, (play.region[4] - centre[0]) * S, (-play.region[0] - centre[1]) * S] : null;
		this.play_name = play?.name ?? null;
		const stats = { tiles: 0, wmo: 0, m2: 0, doodadsInWmo: 0, uniqueModels: 0 };

		// terrain: one mesh per tile, already in place
		for (const tile of tiles) {
			if (too_far(tile_mid.get(tile))) {
				stats.tilesLeftOut = (stats.tilesLeftOut ?? 0) + 1;
				continue;
			}
			// chunks without texture layers are not drawn by WoW or the map viewer (the bake leaves them black): left out,
			// so nothing stands on ground that is not there
			let keep_tri = null;
			try {
				const layers = await this.chunk_layers(tile);
				if (layers?.some(n => n === 0)) {
					keep_tri = (obj, a, b, c) => {
						if (a[1] < 0 || b[1] < 0 || c[1] < 0)
							return true;
						const u = (obj.uvs[a[1] * 2] + obj.uvs[b[1] * 2] + obj.uvs[c[1] * 2]) / 3;
						const t = (obj.uvs[a[1] * 2 + 1] + obj.uvs[b[1] * 2 + 1] + obj.uvs[c[1] * 2 + 1]) / 3;
						const col = Math.min(15, Math.max(0, Math.floor(u * 16)));
						const row = Math.min(15, Math.max(0, Math.floor((1 - t) * 16)));
						return layers[row * 16 + col] > 0;
					};
					stats.untexturedChunks = (stats.untexturedChunks ?? 0) + layers.filter(n => n === 0).length;
				}
			} catch (e) {
				// (an export without the chunk list keeps every chunk)
			}
			const mesh = await this.mesh_for(path.join(this.dir, tile), 'terrain', (x, y, z) => to_game([x, -z, y]), (n) => [n[0], -n[2], n[1]], undefined, keep_tri);
			if (mesh >= 0) {
				this.meshes[mesh].collide = true;
				this.place(mesh, [1, 0, 0, 0, 1, 0, 0, 0, 1], 1, [0, 0, 0]);
				stats.tiles++;
			}
		}

		// models: meshes turned +90 about X (Y-up OBJ to Z-up) and scaled to game units once; placements as instances
		const model_place = (x, y, z) => [x * S, -z * S, y * S];
		const model_turn = (n) => [n[0], -n[2], n[1]];
		const seen = new Set();
		this.pfx_candidates = [];
		for (const csv_file of entries.filter(f => /^adt_\d+_\d+_ModelPlacementInformation\.csv$/i.test(f)).sort()) {
			for (const row of await read_csv(path.join(this.dir, csv_file))) {
				const type = (row.Type ?? '').toLowerCase();
				if (type !== 'wmo' && type !== 'm2')
					continue;
				const id = type + ':' + row.ModelId;
				if (row.ModelId && row.ModelId !== '0') {
					if (seen.has(id))
						continue; // (objects on a tile border are listed by both tiles)
					seen.add(id);
				}
				const file = path.resolve(this.dir, row.ModelFile);
				if (too_far([MAX_SIZE - parseFloat(row.PositionX), -(MAX_SIZE - parseFloat(row.PositionZ))]))
					continue;
				const mesh = await this.mesh_for(file, type, model_place, model_turn);
				if (mesh < 0)
					continue;
				const wmo_col = type === 'wmo' ? await this.wmo_collision(file, model_place) : null;
				if (type === 'wmo' && !wmo_col)
					this.meshes[mesh].collide = true;
				const s = parseFloat(row.ScaleFactor) || 1;
				const yards = [MAX_SIZE - parseFloat(row.PositionX), -(MAX_SIZE - parseFloat(row.PositionZ)), parseFloat(row.PositionY)];
				const origin = to_game(yards);
				const rot = angles_matrix(parseFloat(row.RotationX) || 0, 90 + (parseFloat(row.RotationY) || 0), parseFloat(row.RotationZ) || 0);
				this.place(mesh, rot, s, origin);
				if (wmo_col)
					this.place_tris(wmo_col, rot, s, origin);
				if (type === 'wmo')
					this.place_wmo_liquids(await this.wmo_liquids(file, model_place), rot, s, origin);
				if (type === 'm2') {
					await this.place_collision(file, rot, s, origin, model_place);
					this.pfx_candidates.push({ file, rot, s, origin });
				}
				stats[type]++;

				// a WMO's doodads, in the WMO placement's space
				if (type === 'wmo') {
					const dcsv = file.replace(/\.obj$/i, '_ModelPlacementInformation.csv');
					let drows = [];
					try {
						drows = await read_csv(dcsv);
					} catch (e) {
						drows = [];
					}
					for (const d of drows) {
						const dfile = path.resolve(path.dirname(dcsv), d.ModelFile);
						const dmesh = await this.mesh_for(dfile, 'm2', model_place, model_turn);
						if (dmesh < 0)
							continue;
						const e = quat_euler(parseFloat(d.RotationW) || 0, parseFloat(d.RotationX) || 0, parseFloat(d.RotationY) || 0, parseFloat(d.RotationZ) || 0);
						const rd = euler_matrix(e[0] + 90 * DEG, e[1], e[2]);
						const ds = parseFloat(d.ScaleFactor) || 1;
						const local = apply3(rot, [parseFloat(d.PositionX) * S * s, parseFloat(d.PositionY) * S * s, parseFloat(d.PositionZ) * S * s]);
						const drot = mul3(mul3(rot, rd), RX_NEG90), dorigin = [origin[0] + local[0], origin[1] + local[1], origin[2] + local[2]];
						this.place(dmesh, drot, s * ds, dorigin);
						await this.place_collision(dfile, drot, s * ds, dorigin, model_place);
						this.pfx_candidates.push({ file: dfile, rot: drot, s: s * ds, origin: dorigin });
						stats.doodadsInWmo++;
					}
				}
			}
		}
		stats.uniqueModels = this.meshes.length - stats.tiles;

		// WoW's light at the middle of the map, then the liquids (their colours come from it)
		await this.read_light(centre);
		await this.build_liquids(tiles.filter(t => !too_far(tile_mid.get(t))), to_game, stats);
		this.stats = stats;

		await this.write_tworld();
		await this.write_vertex_light();
		await this.write_effects();
		// WoW's own terrain texturing for the renderer's r_tworldWoWTerrain (JATerrainWriter); the baked tiles stay
		try {
			this.terrain_report = await require('./JATerrainWriter').write_terrain(this);
			for (const t of this.terrain_report?.issues ?? [])
				this.issue('WoW terrain: ' + t);
		} catch (e) {
			this.issue('WoW terrain not written: ' + e.message);
		}
		await this.write_shaders();
		const col = await this.write_collision();
		await this.write_entities(col);
		await this.write_sky();
		try { await this.write_sky_model(); } catch (e) { this.issue('live sky model not written (' + e.message + ')'); }
		await this.write_twlight();
		await this.write_weather();
		try { await this.write_particles(); } catch (e) { this.issue('map particle effects not written: ' + e.message); }
		await this.write('scripts/' + this.name + '.arena', '{\nmap "' + this.name + '"\nlongname "' + this.title.replace(/"/g, '') + '"\ntype "ffa duel team"\n}\n');

		this.report = { map: this.name, title: this.title, centreYards: centre, unitsPerYard: S, playable: this.play_name, playBox: this.play_box, stats, meshes: this.meshes.length, instances: this.instances.length, materials: this.materials.length, collision: col.report, spawns: col.spawns.length, issues: this.issues,
			// every file the map needs in the game folder (its pk3's list), as game paths
			files: [...new Set(this.files.map(f => String(f).replace(/\\/g, '/')))].sort() };
		await fsp.writeFile(path.join(this.dir, this.name + '_tworld_report.json'), JSON.stringify(this.report, null, '\t'));
		// (a copy beside the map: the staging folder is removed once the map is built)
		await fsp.mkdir(path.join(this.game, 'maps'), { recursive: true });
		await fsp.writeFile(path.join(this.game, 'maps', this.name + '_tworld_report.json'), JSON.stringify(this.report, null, '\t'));
		return this.report;
	}

	/**
	 * The direction towards WoW's sun light at the viewer's time of day, in game axes: the client's day table (see
	 * WOW_DIR_LIGHT_PHI), or the LightParams' own sun direction where it overrides it (Flags & 0x200: SunPolar,
	 * SunAzimuth in degrees; WebWowViewerCpp DayNightLightHolder::calcLightParamResult / calcDirectColorDir).
	 */
	async wow_sun_dir(light_param_id, time = VIEWER_TIME_OF_DAY) {
		const t = time / 2880;
		let phi = wow_interp_table(WOW_DIR_LIGHT_PHI, t), theta = wow_interp_table(WOW_DIR_LIGHT_THETA, t);
		try {
			if (light_param_id > 0) {
				const WDCReader = require('../../db/WDCReader');
				if (!this._light_params_db) {
					this._light_params_db = new WDCReader('DBFilesClient/LightParams.db2');
					await this._light_params_db.parse();
				}
				const row = this._light_params_db.getRow(light_param_id);
				if (row && (row.Flags & 0x200)) {
					phi = row.SunPolar * DEG;
					theta = row.SunAzimuth * DEG;
					this.sun_override = true;
				}
			}
		} catch (e) {
			this.issue('LightParams not read (' + e.message + '): the sun of the day table');
		}
		// "from the light" in WoW world axes; towards it is the opposite. Game axes = (world y, -world x, z).
		const from = [Math.sin(phi) * Math.cos(theta), Math.sin(phi) * Math.sin(theta), Math.cos(phi)];
		const to = from.map(v => -v);
		return [to[1], -to[0], to[2]];
	}

	/**
	 * WoW's light at the middle of the map, as the map viewer works it out (FogDataProvider: Light, LightParams,
	 * LightData at the viewer's default time of day): sun direction and colour, ambient, the six sky colours (top to
	 * horizon) and the close river / ocean colours.
	 */
	async read_light(centre) {
		if (this.map_id === null || this.map_id === undefined)
			return;
		try {
			const FogDataProvider = require('../../map-viewer/FogDataProvider');
			const fog = new FogDataProvider(this.map_id);
			fog.time_of_day = VIEWER_TIME_OF_DAY;
			await fog.load();
			if (!fog.loaded)
				return;
			// The light zones (Light, ZoneLight) are found from the position FogDataProvider.update works out as
			// (MAP_COORD_BASE - p[0], MAP_COORD_BASE - p[2], p[1]) = WoW world x (north), y (west), height. The
			// builder's yards are (world y, -world x, height), so p = (BASE + y, height, BASE - x) of ours.
			fog.update([MAX_SIZE + centre[1], centre[2] + 50, MAX_SIZE - centre[0]]);
			// (kept for the sky: the map's own skybox model, write_sky)
			this.fog = fog;
			this.sky_eye = [centre[0], centre[2] + 50, -centre[1]];
			// WoW's light where several Light zones overlap: the client starts from the map's default light and mixes
			// each zone's LightParams over it by that zone's weight, inner zones last (WebWowViewerCpp,
			// DayNightLightHolder::getLightResultsFromDB: mixStructure(colours, zone, blend) per zone). The map
			// viewer adds the weighted colours instead, which went above 1 where zones overlap (Orgrimmar's sky 3.5,
			// the Seat of the Pantheon's ambient 0.71 0.93 1.09 instead of its own 0.21 0.35 0.42); then no exposure
			// is needed: LightData colours are 8-bit, used as they are by the client.
			const p = [MAX_SIZE + centre[1], centre[2] + 50, MAX_SIZE - centre[0]];
			const blends = fog._calculate_light_blends(MAX_SIZE - p[0], MAX_SIZE - p[2], p[1]);
			// (zone order: the default first, then by size, the largest first, so the innermost zone mixes last)
			const radius_of = (pid) => {
				const l = fog._lights.find(l => l.light_params[0] === pid);
				return l ? l.falloff_end : Infinity;
			};
			const order = blends.map((b, i) => ({ ...b, i, r: i === 0 && fog._default_light ? Infinity : radius_of(b.light_param_id) }))
				.sort((a, b) => (b.r - a.r) || (a.i - b.i));
			this.light_order = order;
			const at = this.mix_light(fog, order, VIEWER_TIME_OF_DAY);
			if (!at)
				return;
			const { light, sky, river, ocean, top_param } = at;
			// WoW's whole day (write_twlight's day lines): the same mix every half hour, with the sun of the day table
			this.day = [];
			for (let time = 0; time < 2880; time += 60) {
				const d = this.mix_light(fog, order, time);
				if (d)
					this.day.push({ time, sun: await this.wow_sun_dir(d.top_param, time), ...d.light, sky: d.sky, river: d.river, ocean: d.ocean, fog_end: d.fog_end });
			}
			// WoW's day in bad weather (the storm LightParams of every zone, Light.LightParamsID[2]): the renderer blends
			// towards it by the weather's strength (write_twlight's storm lines)
			this.storm = [];
			for (let time = 0; time < 2880; time += 60) {
				const d = this.mix_light(fog, order, time, 2);
				if (d)
					this.storm.push({ time, sun: await this.wow_sun_dir(d.top_param, time), ...d.light, sky: d.sky, river: d.river, ocean: d.ocean, fog_start: d.fog_start, fog_density: d.fog_density, fog_end: d.fog_end, fog_color: d.fog_color });
			}
			// the viewer's sky renderer (write_sky) draws these colours too
			fog._sky_colors = sky;
			this.fog = fog;
			this.sky_eye = [centre[0], centre[2] + 50, -centre[1]];
			const sun = await this.wow_sun_dir(top_param);
			this.light = {
				sun_dir: sun,
				direct: light.direct,
				ambient: light.ambient,
				horizon: light.horizon,
				ground: light.ground,
				sky,
				exposure: { sky: 1, light: 1 },
				river,
				ocean,
				param: top_param
			};
		} catch (e) {
			this.issue('light not read (' + e.message + '): plain daylight used');
		}
	}

	/**
	 * WoW's light mixed from the light zones around the map centre (read_light's order) at a time of day (0-2880
	 * half-minutes): ambient, horizon, ground and direct colours, the six sky colours, the close river and ocean
	 * colours, the fog end (yards) and the LightParams of the strongest zone. Null without any.
	 */
	mix_light(fog, order, time, slot = 0) {
		const mixv = (a, b, t) => a.map((v, k) => v + (b[k] - v) * t);
		let light = null, sky = null, river = null, ocean = null, fog_end = 0, fog_start = 0, fog_density = 0, fog_color = null, top_param = 0, top_blend = -1;
		// (slot 2: each light zone's storm LightParams, Light.LightParamsID[2], which WoW shows in rain, snow, sand
		// and fog; a zone without one keeps its clear light)
		const slot_of = (pid) => {
			if (!slot)
				return pid;
			const l = (fog._default_light && fog._default_light.light_params[0] === pid) ? fog._default_light : fog._lights.find(l => l.light_params[0] === pid);
			return (l && l.light_params[slot] > 0) ? l.light_params[slot] : pid;
		};
		for (const { light_param_id: clear_id, blend } of order) {
			if (clear_id <= 0)
				continue;
			const light_param_id = slot_of(clear_id);
			const r = fog._calc_fog_for_param(light_param_id, time);
			if (!r)
				continue;
			const lc0 = r.light_colors;
			if (!light) {
				light = { ambient: [...lc0.ambient], horizon: [...lc0.horizon_ambient], ground: [...lc0.ground_ambient], direct: [...lc0.direct] };
				sky = r.sky_colors.map(c => [...c]);
				river = [...r.liquid_colors.close_river_color];
				ocean = [...r.liquid_colors.close_ocean_color];
				fog_end = r.fog_end;
				fog_start = r.fog_start;
				fog_density = r.fog_density;
				fog_color = [...r.fog_color];
			} else {
				light.ambient = mixv(light.ambient, lc0.ambient, blend);
				light.horizon = mixv(light.horizon, lc0.horizon_ambient, blend);
				light.ground = mixv(light.ground, lc0.ground_ambient, blend);
				light.direct = mixv(light.direct, lc0.direct, blend);
				sky = sky.map((c, k) => mixv(c, r.sky_colors[k], blend));
				river = mixv(river, r.liquid_colors.close_river_color, blend);
				ocean = mixv(ocean, r.liquid_colors.close_ocean_color, blend);
				fog_end += (r.fog_end - fog_end) * blend;
				fog_start += (r.fog_start - fog_start) * blend;
				fog_density += (r.fog_density - fog_density) * blend;
				fog_color = mixv(fog_color, r.fog_color, blend);
			}
			if (blend >= top_blend) {
				top_blend = blend;
				top_param = light_param_id;
			}
		}
		if (!light)
			return null;
		// (a horizon or ground ambient of 0 means the sky-facing ambient, as the client does)
		const zero = (c) => Math.max(...c) < 0.004;
		if (zero(light.horizon)) light.horizon = [...light.ambient];
		if (zero(light.ground)) light.ground = [...light.ambient];
		return { light, sky, river, ocean, fog_end, fog_start, fog_density, fog_color, top_param };
	}

	/**
	 * The playable area of the map as the game's world map shows it: the UiMapAssignment region (WoW world
	 * coordinates: min x, y, z, max x, y, z) of the world map named like this map's title (Stormwind City on
	 * Eastern Kingdoms, a battleground, a raid's floors). Of several, the one around `near` (yards, the builder's
	 * frame: wow y, -wow x), else the biggest. Null where there is none.
	 */
	async playable_region(near) {
		if (this.map_id === null || this.map_id === undefined)
			return null;
		let ua, um;
		try {
			const WDCReader = require('../../db/WDCReader');
			ua = new WDCReader('DBFilesClient/UiMapAssignment.db2'); await ua.parse();
			um = new WDCReader('DBFilesClient/UiMap.db2'); await um.parse();
		} catch (e) {
			this.issue('no world map regions (' + e.message + '): the middle is where the buildings are');
			return null;
		}
		const words = (s) => (s ?? '').toLowerCase().replace(/[^a-z0-9 ]/g, ' ').split(/\s+/).filter(w => w.length > 2 && w !== 'the' && w !== 'city');
		const title = words(this.title);
		const list = [];
		for (const [, row] of ua.getAllRows()) {
			if (row.MapID !== this.map_id || !row.Region)
				continue;
			const name = um.getRow(row.UiMapID)?.Name_lang ?? '';
			const r = row.Region;
			const w = words(name);
			if (r[3] - r[0] >= 1 && r[4] - r[1] >= 1 && title.length > 0 && title.every(t => w.includes(t)))
				list.push({ id: row.UiMapID, name, region: r, area: (r[3] - r[0]) * (r[4] - r[1]) });
		}
		if (list.length === 0)
			return null;
		const inside = list.filter(e => near && near[0] >= e.region[1] && near[0] <= e.region[4] && -near[1] >= e.region[0] && -near[1] <= e.region[3]);
		const pick = (inside.length > 0 ? inside : list).sort((a, b) => b.area - a.area)[0];
		return pick;
	}

	/** LiquidType / LiquidObject / LiquidTypeXTexture, loaded once (as the map viewer's LiquidRenderer reads them). */
	async liquid_tables() {
		if (this._liquid_tables)
			return this._liquid_tables;
		const WDCReader = require('../../db/WDCReader');
		const load = async (name) => {
			try {
				const t = new WDCReader('DBFilesClient/' + name + '.db2');
				await t.parse();
				t.preload();
				return t;
			} catch (e) {
				return null;
			}
		};
		const lt = await load('LiquidType'), lo = await load('LiquidObject'), ltxt = await load('LiquidTypeXTexture');
		const textures = new Map();
		if (ltxt)
			for (const [, row] of ltxt.getAllRows()) {
				if (!row.LiquidTypeID)
					continue;
				if (!textures.has(row.LiquidTypeID))
					textures.set(row.LiquidTypeID, []);
				textures.get(row.LiquidTypeID).push({ id: row.FileDataID, order: row.OrderIndex ?? 0 });
			}
		for (const list of textures.values())
			list.sort((a, b) => a.order - b.order);
		return this._liquid_tables = { lt, lo, textures };
	}

	/** How the map viewer draws a liquid (LiquidRenderer._get_liquid_info): colour, flags, UV mode and texture. */
	async liquid_info(liquid_type, liquid_object) {
		const key = liquid_type + '_' + liquid_object;
		this._liquid_info = this._liquid_info ?? new Map();
		if (this._liquid_info.has(key))
			return this._liquid_info.get(key);
		const { lt, lo, textures } = await this.liquid_tables();
		const category = [2, 14, 15].includes(liquid_type) ? 'ocean' : [3, 4, 7, 8, 19].includes(liquid_type) ? 'magma' : [5, 6, 9, 17, 20, 21].includes(liquid_type) ? 'slime' : 'water';
		const info = { type: liquid_type, category, material_id: 1, color: LIQUID_COLORS[category], flags: 0, float0: 1, float1: 0, texture_id: 0 };
		let type = liquid_type;
		if (liquid_object >= 42 && lo) {
			const row = lo.getRow(liquid_object);
			if (row)
				type = row.LiquidTypeID ?? type;
		}
		info.type = type;
		const row = lt?.getRow(type);
		if (row) {
			info.material_id = row.MaterialID ?? 1;
			info.flags = row.Flags ?? 0;
			if (row.Float) {
				info.float0 = row.Float[0] ?? 1;
				info.float1 = row.Float[1] ?? 0;
			}
			const c = row.Color;
			if (c && (c[0] > 0 || c[1] > 0 || c[2] > 0))
				info.color = [c[2] / 255, c[1] / 255, c[0] / 255];
			const list = textures.get(type);
			if (list?.length)
				info.texture_id = list[0].id;
			else if (row.Texture?.[0]) {
				const listfile = require('../../casc/listfile');
				info.texture_id = listfile.getByFilename(row.Texture[0].replace(/\\/g, '/').replace(/%d/g, '0').toLowerCase()) || 0;
			}
		}
		// the viewer's colour: the scene's close ocean / river colour for ocean and ordinary water
		if (this.light) {
			if (info.flags & 1024)
				info.color = this.light.ocean;
			else if (info.flags === 15)
				info.color = this.light.river;
		}
		info.magma = [2, 4].includes(info.material_id);
		this._liquid_info.set(key, info);
		return info;
	}

	/**
	 * The liquid's material: the viewer draws colour + texture at 0.7 opacity, lit (magma unlit); the texture written
	 * here is that sum, drawn blended at 0.7 by the renderer (water gets its ripples).
	 */
	async liquid_material(info) {
		const shader = this.texture_dir + '/liquid_' + info.type;
		let index = this.materials.findIndex(m => m.shader === shader);
		if (index >= 0)
			return index;
		const rel = shader + '.png';
		let ok = false;
		if (info.texture_id) {
			try {
				const core = require('../../core');
				const BLPFile = require('../../casc/blp');
				const blp = new BLPFile(await core.view.casc.getFile(info.texture_id));
				const src = blp.toUInt8Array(0, 0b1111);
				const png = new PNGWriter(blp.width, blp.height);
				const px = png.getPixelData();
				for (let i = 0; i < blp.width * blp.height; i++) {
					for (let k = 0; k < 3; k++)
						px[i * 4 + k] = Math.min(255, Math.round(info.color[k] * 255 + src[i * 4 + k]));
					px[i * 4 + 3] = 255;
				}
				await fsp.mkdir(path.dirname(path.join(this.game, rel)), { recursive: true });
				await png.write(path.join(this.game, rel));
				this.files.push(rel);
				ok = true;
			} catch (e) {
				this.issue('liquid texture ' + info.texture_id + ' not read (' + e.message + ')');
			}
		}
		if (!ok) {
			const png = new PNGWriter(8, 8);
			const px = png.getPixelData();
			for (let i = 0; i < 64; i++) {
				for (let k = 0; k < 3; k++)
					px[i * 4 + k] = Math.round(Math.min(1, info.color[k]) * 255);
				px[i * 4 + 3] = 255;
			}
			await fsp.mkdir(path.dirname(path.join(this.game, rel)), { recursive: true });
			await png.write(path.join(this.game, rel));
			this.files.push(rel);
		}
		const stage = ['\t{', '\t\tmap ' + shader, '\t\tblendFunc GL_SRC_ALPHA GL_ONE_MINUS_SRC_ALPHA', '\t\trgbGen lightingDiffuse'];
		if (info.magma && (Math.abs(info.float0) > 0.001 || Math.abs(info.float1) > 0.001))
			stage.push('\t\ttcMod scroll ' + info.float0.toFixed(4) + ' ' + info.float1.toFixed(4));
		stage.push('\t}');
		const parms = info.category === 'magma' ? ['\tsurfaceparm nonsolid', '\tsurfaceparm lava'] : info.category === 'slime' ? ['\tsurfaceparm nonsolid', '\tsurfaceparm slime'] : ['\tsurfaceparm nonsolid', '\tsurfaceparm water'];
		this.extra_shaders.push([shader, '{', '\tqer_trans 0.7', ...parms, '\tsurfaceparm trans', '\tsurfaceparm nomarks', '\tcull none', ...stage, '}', ''].join('\n'));
		index = this.materials.length;
		this.materials.push({ shader, kind: 'liquid', flags: TWMAT_BLEND | (info.magma ? 0 : TWMAT_WATER) | (178 << 8) });
		return index;
	}

	/**
	 * The liquids of the kept tiles (MH2O, from each tile's root ADT in the game data), built as the map viewer
	 * builds them: a mesh per liquid kind per tile, and water volumes (rows of liquid cells) for the BSP writer.
	 */
	async build_liquids(tiles, to_game, stats) {
		const core = require('../../core');
		if (!core.view?.casc)
			return;
		const ADTLoader = require('../loaders/ADTLoader');
		const map_dir = path.basename(this.dir).toLowerCase();
		const S = UNITS_PER_YARD;
		const UNIT = (51200 / 3 / 32) / 16 / 8; // a liquid cell: a chunk is 8 x 8 cells
		let cells = 0;
		for (const tile of tiles) {
			const m = /^adt_(\d+)_(\d+)\.obj$/i.exec(tile);
			if (!m)
				continue;
			let root;
			try {
				root = new ADTLoader(await core.view.casc.getFileByName('world/maps/' + map_dir + '/' + map_dir + '_' + m[1] + '_' + m[2] + '.adt'));
				root.loadRoot();
			} catch (e) {
				continue;
			}
			if (!root.liquidChunks)
				continue;
			const parts = new Map(); // info -> { verts, indexes }
			for (let i = 0; i < 256; i++) {
				const chunk = root.liquidChunks[i];
				const pos = root.chunks?.[i]?.position;
				if (!chunk?.instances || !pos)
					continue;
				for (const inst of chunk.instances) {
					if (!inst || !inst.width || !inst.height)
						continue;
					const vw = inst.width + 1, vh = inst.height + 1;
					const heights = inst.vertexData?.height;
					if (!heights || heights.length < vw * vh)
						continue;
					const info = await this.liquid_info(inst.liquidType, inst.liquidObject);
					let part = parts.get(info);
					if (!part)
						parts.set(info, part = { verts: [], indexes: [] });
					const base = part.verts.length / 8;
					const has_uv = info.magma && inst.vertexData.uv;
					const g = [];
					for (let row = 0; row < vh; row++)
						for (let col = 0; col < vw; col++) {
							const idx = row * vw + col;
							const vx = pos[1] - (col + inst.xOffset) * UNIT, vy = heights[idx], vz = pos[0] - (row + inst.yOffset) * UNIT;
							const p = to_game([vx, -vz, vy]);
							g.push(p);
							let u, v;
							if (has_uv && inst.vertexData.uv[idx]) {
								u = inst.vertexData.uv[idx].x * 3 / 256;
								v = inst.vertexData.uv[idx].y * 3 / 256;
							} else {
								u = vx * 0.06;
								v = vz * 0.06;
								if (!info.magma) {
									const a = info.float1 * DEG, s = info.float0 || 1;
									[u, v] = [(u * Math.cos(a) - v * Math.sin(a)) * s, (u * Math.sin(a) + v * Math.cos(a)) * s];
								}
							}
							part.verts.push(p[0], p[1], p[2], 0, 0, 1, u, v);
						}
					// cells (the existence bitmap), and rows of cells as water volumes
					const has = (r, c) => {
						const q = r * inst.width + c;
						return !(inst.bitmap?.length > 0) || ((q >> 3) < inst.bitmap.length && (inst.bitmap[q >> 3] & (1 << (q & 7))));
					};
					for (let r = 0; r < inst.height; r++) {
						let run = -1;
						for (let c = 0; c <= inst.width; c++) {
							const on = c < inst.width && has(r, c);
							if (on) {
								const tl = base + r * vw + c, tr = tl + 1, bl = base + (r + 1) * vw + c, br = bl + 1;
								part.indexes.push(tl, tr, bl, tr, br, bl);
								cells++;
								if (run < 0)
									run = c;
							} else if (run >= 0) {
								if (info.category !== 'magma') {
									const pts = [g[r * vw + run], g[r * vw + c], g[(r + 1) * vw + run], g[(r + 1) * vw + c]];
									const top = Math.max(...pts.map(p => p[2]));
									this.water_boxes.push([
										[Math.min(...pts.map(p => p[0])), Math.min(...pts.map(p => p[1])), top - WATER_DEPTH],
										[Math.max(...pts.map(p => p[0])), Math.max(...pts.map(p => p[1])), top]
									]);
								}
								run = -1;
							}
						}
					}
				}
			}
			for (const [info, part] of parts) {
				if (part.indexes.length === 0)
					continue;
				const material = await this.liquid_material(info);
				const verts = new Float32Array(part.verts);
				const lo = [Infinity, Infinity, Infinity], hi = [-Infinity, -Infinity, -Infinity];
				for (let i = 0; i < verts.length; i += 8)
					for (let a = 0; a < 3; a++) {
						lo[a] = Math.min(lo[a], verts[i + a]);
						hi[a] = Math.max(hi[a], verts[i + a]);
					}
				const center = [0, 1, 2].map(a => (lo[a] + hi[a]) / 2);
				let radius = 0;
				for (let i = 0; i < verts.length; i += 8)
					radius = Math.max(radius, Math.hypot(verts[i] - center[0], verts[i + 1] - center[1], verts[i + 2] - center[2]));
				const index = this.meshes.length;
				this.meshes.push({ verts, indexes: new Uint32Array(part.indexes), subs: [{ material, first: 0, count: part.indexes.length }], center, radius, kind: 'liquid', file: tile });
				this.place(index, [1, 0, 0, 0, 1, 0, 0, 0, 1], 1, [0, 0, 0]);
				stats.liquidMeshes = (stats.liquidMeshes ?? 0) + 1;
			}
		}
		// rows with the same x extent and surface that touch in y become one volume
		const r = (v) => Math.round(v * 4) / 4;
		const groups = new Map();
		for (const b of this.water_boxes) {
			const k = r(b[0][0]) + ',' + r(b[1][0]) + ',' + r(b[1][2]);
			if (!groups.has(k))
				groups.set(k, []);
			groups.get(k).push(b);
		}
		const merged = [];
		for (const list of groups.values()) {
			list.sort((a, b) => a[0][1] - b[0][1]);
			let cur = null;
			for (const b of list) {
				if (cur && b[0][1] <= cur[1][1] + 0.5)
					cur[1][1] = Math.max(cur[1][1], b[1][1]);
				else
					merged.push(cur = [[...b[0]], [...b[1]]]);
			}
		}
		this.water_boxes = merged;
		stats.liquidCells = cells;
		stats.waterBoxes = this.water_boxes.length;
	}

	/** maps/<name>.tworld (version 2; docs: NicJK tools/naboo/docs/UPDATE_city_v2.md, reader rd-vulkan/tr_tworld.cpp) */
	async write_tworld() {
		const nm = this.materials.length, nmesh = this.meshes.length, ni = this.instances.length;
		let nsub = 0, nv = 0, nidx = 0;
		for (const m of this.meshes) {
			nsub += m.subs.length;
			nv += m.verts.length / 8;
			nidx += m.indexes.length;
		}
		const size = 112 + 80 * nm + 60 * nmesh + 16 * nsub + 68 * ni + 32 * nv + 4 * nidx;
		if (size >= 2 ** 31)
			throw new Error('the world file would be ' + Math.round(size / 1048576) + ' MB; the game reads at most 2 GB: export fewer tiles');
		const buf = Buffer.alloc(size);
		let o = 0;
		const u32 = (v) => { buf.writeUInt32LE(v >>> 0, o); o += 4; };
		const f32 = (v) => { buf.writeFloatLE(v, o); o += 4; };

		const lo = [Infinity, Infinity, Infinity], hi = [-Infinity, -Infinity, -Infinity];
		for (const inst of this.instances)
			for (let a = 0; a < 3; a++) {
				lo[a] = Math.min(lo[a], inst.center[a] - inst.radius);
				hi[a] = Math.max(hi[a], inst.center[a] + inst.radius);
			}
		this.bounds = { lo, hi };

		buf.write('TWLD', o, 'latin1'); o += 4;
		u32(2);
		[nm, nmesh, nsub, ni, nv, nidx].forEach(u32);
		lo.forEach(f32); hi.forEach(f32);
		f32(39.37);
		// WoW's light at the middle of the map (LightData, at the map viewer's time of day), else a plain day
		const L = this.light;
		const sun = L ? L.sun_dir : [0.5, 0.3, 0.81], sl = Math.hypot(...sun) || 1;
		sun.forEach(v => f32(v / sl));
		(L ? L.direct : [0.62, 0.57, 0.52]).forEach(f32); // sun colour
		(L ? L.ambient : [0.38, 0.4, 0.45]).forEach(f32); // ambient
		const rgb = (c) => (Math.round(Math.min(1, c[0]) * 255) << 16) | (Math.round(Math.min(1, c[1]) * 255) << 8) | Math.round(Math.min(1, c[2]) * 255);
		u32(L ? rgb(L.sky[0]) : 0x5a8ccc); u32(L ? rgb(L.sky[5]) : 0xc8d4e0); f32(0); f32(0); // sky colours for reflections; source origin

		for (const m of this.materials) {
			buf.write(m.shader.slice(0, 63), o, 'latin1');
			o += 64;
			(m.tint ?? [1, 1, 1]).forEach(f32);
			u32(m.flags ?? 0);
		}

		let fv = 0, fi = 0, fs_ = 0;
		for (const m of this.meshes) {
			const n = m.verts.length / 8;
			u32(fv); u32(n); u32(fi); u32(m.indexes.length);
			u32(1); u32(fs_); u32(0); u32(0); u32(m.subs.length); u32(0); u32(0);
			m.center.forEach(f32); f32(m.radius);
			fv += n; fi += m.indexes.length; fs_ += m.subs.length;
		}
		for (const m of this.meshes)
			for (const s of m.subs) {
				u32(s.material); u32(s.first); u32(s.count); u32(0);
			}
		for (const inst of this.instances) {
			u32(inst.mesh);
			inst.m.forEach(f32);
			inst.center.forEach(f32);
			f32(inst.radius);
		}
		for (const m of this.meshes)
			for (let i = 0; i < m.verts.length; i++)
				f32(m.verts[i]);
		for (const m of this.meshes)
			for (let i = 0; i < m.indexes.length; i++)
				u32(m.indexes[i]);
		if (o !== size)
			throw new Error('tworld size mismatch ' + o + ' / ' + size);
		await this.write('maps/' + this.name + '.tworld', buf);
	}

	async write_shaders() {
		const out = ['// ' + this.name + ' - made by wow.export from a World of Warcraft map (drawn by NicJK\'s tworld renderer)', ''];
		out.push(this.texture_dir + '/notexture', '{', '\t{', '\t\tmap $whiteimage', '\t\trgbGen lightingDiffuse', '\t}', '}', '');
		for (const [shader, { tex, blend }] of this.materials_tex ?? []) {
			// (blended surfaces: no depth write, so what is behind them still draws; glows are not lit)
			const stage = {
				key: ['\t\talphaFunc GE128', '\t\trgbGen lightingDiffuse'],
				blend: ['\t\tblendFunc GL_SRC_ALPHA GL_ONE_MINUS_SRC_ALPHA', '\t\trgbGen lightingDiffuse'],
				add: ['\t\tblendFunc GL_ONE GL_ONE', '\t\trgbGen identity'],
				// WoW's "Add" (M2 blending mode 4, WMO blend mode 3): source alpha, one - the glow cards fade out by
				// their texture's alpha instead of drawing as bright squares
				addalpha: ['\t\tblendFunc GL_SRC_ALPHA GL_ONE', '\t\trgbGen identity'],
				// WoW's "BlendAdd" (M2 blending mode 7): premultiplied alpha
				premul: ['\t\tblendFunc GL_ONE GL_ONE_MINUS_SRC_ALPHA', '\t\trgbGen identity'],
				mod: ['\t\tblendFunc GL_DST_COLOR GL_ZERO', '\t\trgbGen identity'],
				mod2x: ['\t\tblendFunc GL_DST_COLOR GL_SRC_COLOR', '\t\trgbGen identity']
			}[blend] ?? ['\t\trgbGen lightingDiffuse'];
			out.push(shader, '{', '\tcull none');
			if (blend === 'add' || blend === 'addalpha' || blend === 'premul' || blend === 'mod' || blend === 'mod2x')
				out.push('\tsurfaceparm nonsolid', '\tsurfaceparm trans');
			out.push('\t{', '\t\tmap ' + tex, ...stage, '\t}', '}', '');
		}
		out.push(...this.extra_shaders);
		// the map's own sky (write_sky: WoW's sky colours)
		out.push(this.sky_shader, '{', '\tsurfaceparm sky', '\tsurfaceparm noimpact', '\tsurfaceparm nolightmap', '\tskyParms ' + this.texture_dir + '/sky 512 -', '}', '');
		await this.write('shaders/' + this.name + '.shader', out.join('\n'));

		// the collision BSP's own shaders (textures/wowmap_sys/*: shared by every map made here)
		await this.write('shaders/wowmap_sys.shader', [
			'textures/wowmap_sys/col', '{', '\tsurfaceparm nodraw', '\tsurfaceparm nomarks', '\tsurfaceparm nolightmap', '}', '',
			'textures/wowmap_sys/collision', '{', '\tsurfaceparm nodraw', '\tsurfaceparm nomarks', '\tsurfaceparm nolightmap', '}', '',
			'textures/wowmap_sys/botclip', '{', '\tsurfaceparm nodraw', '\tsurfaceparm nonsolid', '\tsurfaceparm botclip', '}', '',
			'textures/wowmap_sys/trigger', '{', '\tsurfaceparm nodraw', '\tsurfaceparm nonsolid', '\tsurfaceparm trigger', '}', '',
			'textures/wowmap_sys/water', '{', '\tsurfaceparm nodraw', '\tsurfaceparm nonsolid', '\tsurfaceparm water', '}', '',
			'textures/wowmap_sys/sky', '{', '\tsurfaceparm sky', '\tsurfaceparm noimpact', '\tsurfaceparm nolightmap', '\tskyParms textures/wowmap_sys/env/sky 512 -', '}', ''
		].join('\n'));
	}

	/** World-space triangles of the ground and the buildings (game units), within the collision limit. */
	async write_collision() {
		const tris = [];
		for (const inst of this.instances) {
			const m = this.meshes[inst.mesh];
			if (!m.collide)
				continue;
			const M = inst.m;
			const w = (i) => {
				const x = m.verts[i * 8], y = m.verts[i * 8 + 1], z = m.verts[i * 8 + 2];
				return [M[0] * x + M[1] * y + M[2] * z + M[3], M[4] * x + M[5] * y + M[6] * z + M[7], M[8] * x + M[9] * y + M[10] * z + M[11]];
			};
			for (let t = 0; t + 2 < m.indexes.length; t += 3) {
				const a = w(m.indexes[t]), b = w(m.indexes[t + 1]), c = w(m.indexes[t + 2]);
				if ([a, b, c].some(p => p.some(v => Math.abs(v) > COLLISION_LIMIT)))
					continue;
				tris.push(a, b, c);
			}
		}
		// the doodads' own collision meshes
		let doodad_tris = 0;
		for (const { tris: src, m: M } of this.col_instances) {
			for (let i = 0; i + 8 < src.length; i += 9) {
				const p = [0, 3, 6].map(k => {
					const x = src[i + k], y = src[i + k + 1], z = src[i + k + 2];
					return [M[0] * x + M[1] * y + M[2] * z + M[3], M[4] * x + M[5] * y + M[6] * z + M[7], M[8] * x + M[9] * y + M[10] * z + M[11]];
				});
				if (p.some(q => q.some(v => Math.abs(v) > COLLISION_LIMIT)))
					continue;
				tris.push(p[0], p[1], p[2]);
				doodad_tris++;
			}
		}
		// water volumes (swimmable liquids) for the BSP writer: collision/water_boxes.npy, float32 (n, 2, 3)
		{
			const boxes = this.water_boxes.filter(b => b.every(p => p.every(v => Math.abs(v) <= COLLISION_LIMIT)));
			const n = boxes.length;
			let header = "{'descr': '<f4', 'fortran_order': False, 'shape': (" + n + ', 2, 3), }';
			header += ' '.repeat((64 - ((10 + header.length + 1) % 64)) % 64) + '\n';
			const npy = Buffer.alloc(10 + header.length + n * 24);
			npy.write('\x93NUMPY', 0, 'latin1');
			npy.writeUInt8(1, 6); npy.writeUInt8(0, 7);
			npy.writeUInt16LE(header.length, 8);
			npy.write(header, 10, 'latin1');
			let o = 10 + header.length;
			for (const b of boxes)
				for (const p of b)
					for (const v of p) {
						npy.writeFloatLE(v, o);
						o += 4;
					}
			await fsp.mkdir(path.join(this.dir, 'collision'), { recursive: true });
			await fsp.writeFile(path.join(this.dir, 'collision', 'water_boxes.npy'), npy);
		}
		const n = tris.length / 3;
		// .npy, float32 (n, 3, 3)
		let header = "{'descr': '<f4', 'fortran_order': False, 'shape': (" + n + ', 3, 3), }';
		const pad = 64 - ((10 + header.length + 1) % 64);
		header += ' '.repeat(pad % 64) + '\n';
		const npy = Buffer.alloc(10 + header.length + n * 36);
		npy.write('\x93NUMPY', 0, 'latin1');
		npy.writeUInt8(1, 6); npy.writeUInt8(0, 7);
		npy.writeUInt16LE(header.length, 8);
		npy.write(header, 10, 'latin1');
		let o = 10 + header.length;
		for (const p of tris)
			for (const v of p) {
				npy.writeFloatLE(v, o);
				o += 4;
			}
		await fsp.mkdir(path.join(this.dir, 'collision'), { recursive: true });
		await fsp.writeFile(path.join(this.dir, 'collision', 'collision_tris.npy'), npy);
		return { tris, report: { triangles: n, placedTriangles: doodad_tris, waterBoxes: this.water_boxes.length } };
	}

	/**
	 * Player starts on open floor (upward ground with nothing over it for 192 units), spread out, nearest the middle
	 * first; and the .map with the world settings that the BSP writer copies.
	 */
	async write_entities(col) {
		const tris = col.tris;
		const CELL = 512;
		const grid = new Map();
		const key = (x, y) => Math.floor(x / CELL) + ',' + Math.floor(y / CELL);
		for (let t = 0; t < tris.length; t += 3) {
			const a = tris[t], b = tris[t + 1], c = tris[t + 2];
			const x0 = Math.min(a[0], b[0], c[0]), x1 = Math.max(a[0], b[0], c[0]);
			const y0 = Math.min(a[1], b[1], c[1]), y1 = Math.max(a[1], b[1], c[1]);
			if (x1 - x0 > CELL * 8 || y1 - y0 > CELL * 8)
				continue;
			for (let gx = Math.floor(x0 / CELL); gx <= Math.floor(x1 / CELL); gx++)
				for (let gy = Math.floor(y0 / CELL); gy <= Math.floor(y1 / CELL); gy++) {
					const k = gx + ',' + gy;
					if (!grid.has(k))
						grid.set(k, []);
					grid.get(k).push(t);
				}
		}
		// heights of the triangles over a point, with their normals' z
		const hits = (x, y) => {
			const out = [];
			for (const t of grid.get(key(x, y)) ?? []) {
				const a = tris[t], b = tris[t + 1], c = tris[t + 2];
				const d = (b[1] - c[1]) * (a[0] - c[0]) + (c[0] - b[0]) * (a[1] - c[1]);
				if (Math.abs(d) < 1e-9)
					continue;
				const l1 = ((b[1] - c[1]) * (x - c[0]) + (c[0] - b[0]) * (y - c[1])) / d;
				const l2 = ((c[1] - a[1]) * (x - c[0]) + (a[0] - c[0]) * (y - c[1])) / d;
				const l3 = 1 - l1 - l2;
				if (l1 < 0 || l2 < 0 || l3 < 0)
					continue;
				const z = l1 * a[2] + l2 * b[2] + l3 * c[2];
				const ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2], vx = c[0] - a[0], vy = c[1] - a[1], vz = c[2] - a[2];
				const nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
				out.push({ z, up: Math.abs(nz) / (Math.hypot(nx, ny, nz) || 1) });
			}
			return out;
		};
		// doodads (not solid: bushes, trees, rocks, crates) a start must stay out of: their bounding spheres
		const props = new Map();
		for (const inst of this.instances) {
			if (this.meshes[inst.mesh].kind !== 'm2' || inst.radius < 12)
				continue;
			const r = inst.radius + 32;
			for (let gx = Math.floor((inst.center[0] - r) / CELL); gx <= Math.floor((inst.center[0] + r) / CELL); gx++)
				for (let gy = Math.floor((inst.center[1] - r) / CELL); gy <= Math.floor((inst.center[1] + r) / CELL); gy++) {
					const k = gx + ',' + gy;
					if (!props.has(k))
						props.set(k, []);
					props.get(k).push(inst);
				}
		}
		const in_prop = (x, y, z) => (props.get(key(x, y)) ?? []).some(inst => Math.hypot(inst.center[0] - x, inst.center[1] - y) < inst.radius * 0.8 + 32
			&& inst.center[2] - inst.radius < z + 80 && inst.center[2] + inst.radius > z);
		const { lo, hi } = this.bounds;
		const span = Math.max(hi[0] - lo[0], hi[1] - lo[1]);
		const step = Math.max(128, Math.round(span / 160));
		const cands = [];
		for (let x = Math.max(lo[0], -COLLISION_LIMIT + 512); x < Math.min(hi[0], COLLISION_LIMIT - 512); x += step)
			for (let y = Math.max(lo[1], -COLLISION_LIMIT + 512); y < Math.min(hi[1], COLLISION_LIMIT - 512); y += step) {
				const h = hits(x, y).sort((p, q) => q.z - p.z);
				if (h.length === 0)
					continue;
				// the top surface: walkable, with open sky above it
				const top = h[0];
				if (top.up < 0.8)
					continue;
				// (the same floor 48 units around, so not on a ledge)
				const flat = [[48, 0], [-48, 0], [0, 48], [0, -48]].every(([dx, dy]) => {
					const h2 = hits(x + dx, y + dy).sort((p, q) => q.z - p.z);
					return h2.length > 0 && Math.abs(h2[0].z - top.z) < 24;
				});
				const wet = this.water_boxes.some(b => x >= b[0][0] && x <= b[1][0] && y >= b[0][1] && y <= b[1][1] && top.z < b[1][2] + 16 && top.z > b[0][2]);
				if (flat && !wet && !in_prop(x, y, top.z))
					cands.push([x, y, top.z]);
			}
		cands.sort((a, b) => Math.hypot(a[0], a[1]) - Math.hypot(b[0], b[1]));
		const spawns = [];
		for (const c of cands) {
			if (spawns.length >= 32)
				break;
			if (spawns.every(s => Math.hypot(s[0] - c[0], s[1] - c[1]) >= 256))
				spawns.push(c);
		}
		if (spawns.length === 0)
			this.issue('no open floor found for player starts');
		col.spawns = spawns;
		const ents = ['{\n"classname" "worldspawn"\n"message" "' + this.title.replace(/"/g, '') + '"\n"_blocksize" "1024 1024 0"\n"distanceCull" "60000"\n}\n'];
		spawns.forEach((s, i) => {
			const yaw = Math.round(Math.atan2(-s[1], -s[0]) / DEG);
			ents.push('{\n"classname" "' + (i === 0 ? 'info_player_start' : 'info_player_deathmatch') + '"\n"origin" "' + Math.round(s[0]) + ' ' + Math.round(s[1]) + ' ' + Math.round(s[2] + 25) + '"\n"angle" "' + yaw + '"\n}\n');
		});
		await fsp.mkdir(path.join(this.dir, 'maps'), { recursive: true });
		await fsp.writeFile(path.join(this.dir, 'maps', this.name + '.map'), '// ' + this.name + ' - made by wow.export (entities only: the BSP writer copies them)\n' + ents.join(''));
	}

	/** A plain daylight sky box (six faces, a gradient from the zenith colour to the horizon). */
	/**
	 * maps/<name>.twlight: WoW's light for NicJK's WoW lighting mode (r_tworldWoWLight), as the map viewer shades
	 * (mpv_light.inc.glsl): albedo * (hemispheric ambient by the normal's z: sky-facing, horizon, ground + direct *
	 * N.L). Game axes, linear colours after the exposure of read_light.
	 */
	async write_twlight() {
		const L = this.light;
		if (!L)
			return;
		const f = (a) => a.map(v => (+v).toFixed(5)).join(' ');
		const sl = Math.hypot(...L.sun_dir) || 1;
		await this.write('maps/' + this.name + '.twlight', [
			'twlight 1',
			'sun ' + f(L.sun_dir.map(v => v / sl)),
			'direct ' + f(L.direct),
			'ambient ' + f(L.ambient),
			'horizon ' + f(L.horizon),
			'ground ' + f(L.ground),
			'fog 0 0 0 0 0',
			// WoW's day, every half hour (time in half-minutes 0-2880): sun x y z, direct, ambient, horizon, ground,
			// sky top, sky fog (the horizon), close river, close ocean (r g b each)
			// the sky box at times of day (sky_<time>_<face>, write_sky), cross-faded by the renderer
			...(this.sky_slices ?? []).sort((a, b) => a.time - b.time).map(sl => 'skyslice ' + sl.time + ' ' + sl.prefix),
			// the same in bad weather (the storm LightParams' sky)
			...(this.storm_slices ?? []).sort((a, b) => a.time - b.time).map(sl => 'stormslice ' + sl.time + ' ' + sl.prefix),
			// the live WoW sky (write_sky_model; the engine's r_tworldWoWSky)
			...(this.sky_model_path ? ['skymodel ' + this.sky_model_path] : []),
			...(this.day ?? []).map(d => 'day ' + d.time + ' ' + f([...d.sun.map(v => v / (Math.hypot(...d.sun) || 1)), ...d.direct, ...d.ambient, ...d.horizon, ...d.ground, ...d.sky[0], ...d.sky[5], ...d.river, ...d.ocean])),
			// WoW's day in bad weather, the same 27 values from the storm LightParams, then its fog: start and end (game
			// units) and colour (the renderer's WoW weather blends towards these by the weather's strength)
			...(this.storm ?? []).map(d => 'storm ' + d.time + ' ' + f([...d.sun.map(v => v / (Math.hypot(...d.sun) || 1)), ...d.direct, ...d.ambient, ...d.horizon, ...d.ground, ...d.sky[0], ...d.sky[5], ...d.river, ...d.ocean, Math.max(0, d.fog_start) * UNITS_PER_YARD, d.fog_density * 0.0005 / UNITS_PER_YARD, d.fog_end * UNITS_PER_YARD, ...d.fog_color])),
			''
		].join('\n'));
	}

	/**
	 * maps/<name>.twweather (version 2): WoW's weather for NicJK's g_wowWeather (game G_WoWWeatherFrame, renderer
	 * tr_wowweather.cpp), as the client draws it:
	 * - "climate <kinds>": the weather WoW's servers give this zone (WOW_ZONE_CLIMATE; rain, snow, sand; none = always
	 *   fine). The game shows the host's real weather only as kinds the zone has (g_wowWeatherClimate 1).
	 * - "state <id> <type> <sky> <count> <opacity> <r> <g> <b> <lightning> <sound>": a Weather.db2 row the server sends
	 *   (the server's weather states are row IDs: 1 fog, 2 drizzle, 3-5 rain, 6-8 snow, 22/41/42 sandstorm, 86
	 *   thunders); type 0 none/fog, 1 rain, 2 snow, 3 sand; sky = TransitionSkyBox, how far the light goes to the storm
	 *   LightParams; count / opacity = OverrideCount / OverrideOpacity (0 = as the volume says); the effect colour;
	 *   its Lightning.db2 row (0 none); its ambient sound loop (a .wav, or -).
	 * - "volume <id> <file>": the row's particulate volumes (WeatherXParticulate), WoW's .pvdata JSON as "key value"
	 *   lines in weather/<name>.pv, textures as weather/<fid>.png (with their alpha).
	 * - "lightning <id> <22 numbers> <sound>": Lightning.db2's strike, end, fade and interval times (min max, seconds),
	 *   brightness, flash and bolt colours, ground / bolt / cloud brightness and the thunder sound.
	 * The volumes, textures and sounds are shared by all maps (the weather/ folder).
	 */
	async write_weather() {
		const core = require('../../core');
		if (!core.view?.casc)
			return;
		const WDCReader = require('../../db/WDCReader');
		const table = async (n) => {
			try {
				const db = new WDCReader('DBFilesClient/' + n + '.db2');
				await db.parse();
				return [...db.getAllRows().values()];
			} catch (e) {
				this.issue(n + '.db2 not read (' + e.message + ')');
				return [];
			}
		};
		const weather = await table('Weather');
		if (!weather.length)
			return;
		const wxp = await table('WeatherXParticulate');
		const lightning = await table('Lightning');
		const soundAmb = await table('SoundAmbience');
		const kitEntries = await table('SoundKitEntry');
		const BLPFile = require('../../casc/blp');
		const listfile = require('../../casc/listfile');
		const lines = ['twweather 2', 'climate ' + (this.weather_climate().join(' ') || 'none')];
		const done_tex = new Map(), done_snd = new Map(), done_vol = new Map();

		const texture = async (fid) => {
			if (!fid)
				return '-';
			if (done_tex.has(fid))
				return done_tex.get(fid);
			const rel = 'weather/' + fid + '.png';
			let out = '-';
			try {
				const blp = new BLPFile(await core.view.casc.getFile(fid));
				const rgba = blp.toBuffer(0).raw ?? blp.toBuffer(0);
				blp._prepare(0);
				const png = new PNGWriter(blp.scaledWidth, blp.scaledHeight);
				const px = png.getPixelData();
				for (let k = 0; k < px.length && k < rgba.length; k++)
					px[k] = rgba[k];
				const full = path.join(this.game, rel);
				await fsp.mkdir(path.dirname(full), { recursive: true });
				await png.write(full);
				this.files.push(rel);
				out = rel;
			} catch (e) {
				this.issue('weather texture ' + fid + ' not exported (' + e.message + ')');
			}
			done_tex.set(fid, out);
			return out;
		};
		// a SoundKit's first file as a .wav (the game plays .wav and .mp3; WoW's are Ogg Vorbis, decoded here)
		const sound = async (kit) => {
			if (!kit)
				return '-';
			if (done_snd.has(kit))
				return done_snd.get(kit);
			let out = '-';
			const entry = kitEntries.find(e => e.SoundKitID === kit);
			if (entry?.FileDataID) {
				const rel = 'sound/wow/weather/' + entry.FileDataID + '.wav';
				try {
					const file = await core.view.casc.getFile(entry.FileDataID);
					file.seek(0);
					const bytes = Buffer.from(file.readUInt8(file.byteLength));
					const ctx = new OfflineAudioContext(1, 1, 44100);
					const buf = await ctx.decodeAudioData(bytes.buffer.slice(bytes.byteOffset, bytes.byteOffset + bytes.byteLength));
					await fsp.mkdir(path.dirname(path.join(this.game, rel)), { recursive: true });
					await fsp.writeFile(path.join(this.game, rel), wav16(buf));
					this.files.push(rel);
					out = rel;
				} catch (e) {
					this.issue('weather sound ' + entry.FileDataID + ' not exported (' + e.message + ')');
				}
			}
			done_snd.set(kit, out);
			return out;
		};
		const volume = async (fid) => {
			if (done_vol.has(fid))
				return done_vol.get(fid);
			let out = null;
			try {
				const file = await core.view.casc.getFile(fid);
				file.seek(0);
				const raw = Buffer.from(file.readUInt8(file.byteLength));
				// (header: a type, 0 = JSON, then 0x932c64b4)
				const json = JSON.parse(raw.toString('utf8', 8).replace(/\0+$/, ''));
				const name = (listfile.getByID(fid) ?? String(fid)).replace(/^.*\//, '').replace(/\.pvdata$/i, '');
				const kv = [];
				const flat = (pre, v) => {
					if (v && typeof v === 'object' && !Array.isArray(v)) {
						for (const [k, x] of Object.entries(v))
							flat(pre ? pre + '.' + k : k, x);
					} else if (Array.isArray(v)) {
						kv.push(pre + ' ' + v.length + ' ' + v.map(n => typeof n === 'object' ? [n.x, n.y, n.z ?? 0].join(' ') : n).join(' '));
					} else {
						kv.push(pre + ' ' + (typeof v === 'boolean' ? (v ? 1 : 0) : v));
					}
				};
				flat('', json);
				kv.push('texture ' + await texture(json.textureID));
				kv.push('groundTexture ' + await texture(json.groundTextureID));
				const rel = 'weather/' + name + '.pv';
				await this.write(rel, kv.join('\n') + '\n');
				out = rel;
			} catch (e) {
				this.issue('weather volume ' + fid + ' not exported (' + e.message + ')');
			}
			done_vol.set(fid, out);
			return out;
		};
		const used_lightning = new Set();
		for (const id of WOW_WEATHER_STATES) {
			const r = weather.find(w => w.ID === id);
			if (!r)
				continue;
			const amb = soundAmb.find(a => a.ID === r.SoundAmbienceID);
			const kit = r.AmbienceID || (Array.isArray(amb?.AmbienceID) ? amb.AmbienceID[0] : amb?.AmbienceID) || 0;
			const c = Array.isArray(r.EffectColor) ? r.EffectColor : [1, 1, 1];
			const sky = r.Field_9_0_1_33978_001 === 1 ? 1 : r.TransitionSkyBox;
			lines.push(['state', id, r.Type, (+sky).toFixed(3), (+r.OverrideCount).toFixed(3), (+r.OverrideOpacity).toFixed(3),
				...c.map(v => Math.min(Math.max(v > 1.001 ? v / 255 : v, 0), 1).toFixed(3)), r.LightningID ?? 0, await sound(kit)].join(' '));
			if (r.LightningID)
				used_lightning.add(r.LightningID);
			for (const x of wxp.filter(x => x.ParentWeatherID === id)) {
				const v = await volume(x.FileDataID);
				if (v)
					lines.push('volume ' + id + ' ' + v);
			}
		}
		// the thunderstorm's lightning (WOW_THUNDER_LIGHTNING: WoW's own storm lightning row), with any a state names
		used_lightning.add(WOW_THUNDER_LIGHTNING);
		for (const id of used_lightning) {
			const l = lightning.find(l => l.ID === id);
			if (!l)
				continue;
			const rgb = (n) => { const u = n >>> 0; return [(u >> 16) & 255, (u >> 8) & 255, u & 255].map(v => (v / 255).toFixed(3)); };
			lines.push(['lightning', id, l.MinStrikeTime, l.MaxStrikeTime, l.MinEndTime, l.MaxEndTime, l.MinFadeTime, l.MaxFadeTime,
				l.MinIntervalTime, l.MaxIntervalTime, l.Brightness, ...rgb(l.FlashColor), ...rgb(l.BoltColor),
				l.GroundBrightnessScalar, l.BoltBrightnessScalar, l.CloudBrightnessScalar, l.MinStrikeStrength, l.MaxStrikeStrength,
				await sound((Array.isArray(l.SoundKitID) ? l.SoundKitID : [l.SoundKitID]).find(k => k > 0) ?? 0)].join(' '));
		}
		await this.write('maps/' + this.name + '.twweather', lines.join('\n') + '\n');
	}

	/**
	 * The weather WoW's servers give this map's zone (WOW_ZONE_CLIMATE, by the map's name), as kinds: rain, snow,
	 * sand. Empty: always fine.
	 */
	weather_climate() {
		const key = (this.name + ' ' + this.title).toLowerCase().replace(/[^a-z]/g, '');
		for (const [match, kinds] of WOW_ZONE_CLIMATE)
			if (key.includes(match))
				return kinds;
		return [];
	}

	/**
	 * The sky as the map viewer draws it (SkyRenderer's dome with WoW's sky colours, then SkyboxM2Renderer's model
	 * for the map's LightSkybox), seen from the middle of the map at the viewer's time of day: rendered into six
	 * 90-degree views, then resampled into the game's sky box faces. False when there is no WoW light to draw from.
	 */
	async render_sky() {
		if (!this.fog || !this.sky_eye || typeof document === 'undefined')
			return false;
		const GLContext = require('../gl/GLContext');
		const SkyRenderer = require('../../map-viewer/SkyRenderer');
		const SkyboxM2Renderer = require('../../map-viewer/SkyboxM2Renderer');
		const N = 512, W = 512;
		const canvas = document.createElement('canvas');
		canvas.width = N; canvas.height = N;
		const ctx = new GLContext(canvas, { antialias: true, alpha: false, preserveDrawingBuffer: true });
		const gl = ctx.gl;
		const dome = new SkyRenderer(ctx);
		const box = new SkyboxM2Renderer(ctx);
		const views = [];
		try {
			const colors = this.light?.sky ?? this.fog.sky_colors;
			dome.set_sky_colors(colors);
			const info = this.fog.skybox_info;
			if (info && info.file_data_id > 0) {
				box.set_model(info.file_data_id, info.flags);
				// (the model and its textures load in the background)
				const t0 = Date.now();
				while (!box._vao && Date.now() - t0 < 60000)
					await new Promise(r => setTimeout(r, 100));
				if (box._vao)
					this.sky_model = info.file_data_id;
				else
					this.issue('skybox model ' + info.file_data_id + ' did not load: sky colours only');
			}
			const eye = this.sky_eye;
			const near = 0.5, far = 200000;
			const proj = new Float32Array([1, 0, 0, 0, 0, 1, 0, 0, 0, 0, (far + near) / (near - far), -1, 0, 0, 2 * far * near / (near - far), 0]);
			const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
			const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
			const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
			const norm = (a) => { const l = Math.hypot(...a) || 1; return a.map(v => v / l); };
			// the sky at each time: the viewer's time (the map's sky box, sky_<face>), then WoW's day in slices
			// (sky_<time>_<face>, the renderer's day/night: .twlight "skyslice" lines)
			// and the same slices in bad weather (the storm LightParams' sky colours: skystorm_<time>_<face>, .twlight
			// "stormslice" lines; the renderer blends them over by the weather's strength)
			// (sky_only_storm: only these, the map's other slices kept)
			const passes = this.sky_only_storm ? [] : [...new Set([VIEWER_TIME_OF_DAY, ...SKY_SLICE_TIMES])].map(time => ({ time, storm: false }));
			if (this.storm?.length && this.sky_storm !== false)
				passes.push(...SKY_SLICE_TIMES.map(time => ({ time, storm: true })));
			for (const { time, storm } of passes) {
				const cols = storm ? (this.mix_light(this.fog, this.light_order, time, 2)?.sky ?? colors) : time === VIEWER_TIME_OF_DAY ? colors : (this.mix_light(this.fog, this.light_order, time)?.sky ?? colors);
				dome.set_sky_colors(cols);
				box.update(new Float32Array(eye), 0, time);
				const vw = [];
				// viewer space is Y up
				for (const [f, up] of [[[1, 0, 0], [0, 1, 0]], [[-1, 0, 0], [0, 1, 0]], [[0, 1, 0], [0, 0, -1]], [[0, -1, 0], [0, 0, 1]], [[0, 0, 1], [0, 1, 0]], [[0, 0, -1], [0, 1, 0]]]) {
					const z = norm(sub([0, 0, 0], f)); // (eye - target)
					const x = norm(cross(up, z)), y = cross(z, x);
					const view = new Float32Array([x[0], y[0], z[0], 0, x[1], y[1], z[1], 0, x[2], y[2], z[2], 0, -dot(x, eye), -dot(y, eye), -dot(z, eye), 1]);
					ctx.set_viewport(N, N);
					ctx.set_clear_color(cols[5][0], cols[5][1], cols[5][2], 1);
					ctx.clear(true, true);
					dome.render(view, proj);
					box.render(view, proj);
					const px = new Uint8Array(N * N * 4);
					gl.readPixels(0, 0, N, N, gl.RGBA, gl.UNSIGNED_BYTE, px);
					vw.push({ f, r: x, u: y, px });
				}
				views.push({ time, storm, vw });
			}
		} finally {
			box.dispose();
			dome.dispose();
			gl.getExtension('WEBGL_lose_context')?.loseContext();
		}
		// the game's faces (tr_sky's st_to_vec): direction of texel (s, t), s = 2u - 1 left to right, t = 1 - 2v
		// bottom to top, in game axes; the viewer's axes are (x, z, -y) of the game's
		const face_dir = {
			// (tr_sky MakeSkyVec: side 0 = +x is rt, side 1 = -x is lf, side 2 = +y is bk - sky_texorder 0 2 1 3 4 5)
			rt: (s, t) => [1, -s, t], lf: (s, t) => [-1, s, t], bk: (s, t) => [s, 1, t],
			ft: (s, t) => [-s, -1, t], up: (s, t) => [-t, -s, 1], dn: (s, t) => [t, -s, -1]
		};
		if (!this.sky_only_storm)
			this.sky_slices = [];
		this.storm_slices = [];
		for (const { time, storm, vw: views_t } of views)
		for (const face of ['rt', 'lf', 'bk', 'ft', 'up', 'dn']) {
			const views = views_t;
			const png = new PNGWriter(W, W);
			const out = png.getPixelData();
			for (let v = 0; v < W; v++)
				for (let u = 0; u < W; u++) {
					const g = face_dir[face]((2 * u + 1) / W - 1, 1 - (2 * v + 1) / W);
					const d = [g[0], g[2], -g[1]];
					let best = views[0], bd = -Infinity;
					for (const vw of views) {
						const k = d[0] * vw.f[0] + d[1] * vw.f[1] + d[2] * vw.f[2];
						if (k > bd)
							[best, bd] = [vw, k];
					}
					const nx = (d[0] * best.r[0] + d[1] * best.r[1] + d[2] * best.r[2]) / bd;
					const ny = (d[0] * best.u[0] + d[1] * best.u[1] + d[2] * best.u[2]) / bd;
					const col = Math.min(N - 1, Math.max(0, Math.floor((nx + 1) / 2 * N)));
					const row = Math.min(N - 1, Math.max(0, Math.floor((ny + 1) / 2 * N)));
					const si = (row * N + col) * 4, di = (v * W + u) * 4;
					out[di] = best.px[si]; out[di + 1] = best.px[si + 1]; out[di + 2] = best.px[si + 2]; out[di + 3] = 255;
				}
			const stem = storm ? 'skystorm_' + String(time).padStart(4, '0') + '_' : time === VIEWER_TIME_OF_DAY ? 'sky_' : 'sky_' + String(time).padStart(4, '0') + '_';
			const rel = this.texture_dir + '/' + stem + face + '.png';
			if (face === 'rt' && SKY_SLICE_TIMES.includes(time))
				(storm ? this.storm_slices : this.sky_slices).push({ time, prefix: this.texture_dir + '/' + stem });
			await fsp.mkdir(path.dirname(path.join(this.game, rel)), { recursive: true });
			await png.write(path.join(this.game, rel));
			this.files.push(rel);
		}
		return true;
	}

	async write_sky() {
		// the map's own sky as the map viewer draws it: WoW's sky dome colours and the map's skybox model (clouds,
		// planets, Argus...) from LightSkybox, rendered from the middle of the map into the six faces
		try {
			if (await this.render_sky())
				return;
		} catch (e) {
			this.issue('sky not rendered from the viewer (' + e.message + '): sky colours only');
		}
		const W = 256;
		// the map viewer's sky dome (SkyRenderer): WoW's six sky colours (top, middle, band 1, band 2, smog, fog) at
		// these elevations, blended in between; below the horizon the fog colour. Without WoW's light, a plain day.
		const sky = this.light?.sky ?? [[90, 140, 204], [110, 158, 214], [140, 175, 218], [165, 190, 220], [185, 202, 222], [200, 212, 224]].map(c => c.map(v => v / 255));
		const stops = [[90, sky[0]], [70, sky[0]], [40, sky[1]], [20, sky[2]], [8, sky[3]], [2, sky[4]], [-2.86, sky[5]]];
		const at = (elev) => {
			if (elev >= 90)
				return sky[0];
			for (let s = 0; s + 1 < stops.length; s++) {
				const [e0, c0] = stops[s], [e1, c1] = stops[s + 1];
				if (elev <= e0 && elev >= e1) {
					const t = (e0 - elev) / (e0 - e1);
					return [0, 1, 2].map(k => c0[k] + (c1[k] - c0[k]) * t);
				}
			}
			return sky[5];
		};
		for (const face of ['rt', 'lf', 'bk', 'ft', 'up', 'dn']) {
			const png = new PNGWriter(W, W);
			const px = png.getPixelData();
			for (let y = 0; y < W; y++)
				for (let x = 0; x < W; x++) {
					// elevation of the pixel's direction: the side faces run from +45 degrees at the top to -45 at the
					// bottom in their middle column; the top and bottom faces are around the zenith and the nadir
					const a = (2 * x + 1) / W - 1, b = (2 * y + 1) / W - 1;
					const elev = face === 'up' ? Math.atan2(1, Math.hypot(a, b)) / DEG : face === 'dn' ? -Math.atan2(1, Math.hypot(a, b)) / DEG : Math.atan2(-b, Math.hypot(1, a)) / DEG;
					const c = at(elev).map(v => Math.round(Math.min(1, Math.max(0, v)) * 255));
					const i = (y * W + x) * 4;
					px[i] = c[0]; px[i + 1] = c[1]; px[i + 2] = c[2]; px[i + 3] = 255;
				}
			const rel = this.texture_dir + '/sky_' + face + '.png';
			await fsp.mkdir(path.dirname(path.join(this.game, rel)), { recursive: true });
			await png.write(path.join(this.game, rel));
			this.files.push(rel);
		}
	}

	/**
	 * maps/<name>.twsky: the map's LightSkybox M2 for NicJK's live WoW sky (r_tworldWoWSky 1), drawn by the engine as
	 * WoW draws it: the sky dome with WoW's six sky colours, then the model around the camera, animated (skinned on the
	 * CPU), with its colours, texture weights and texture transforms over the time of day. Binary, little-endian:
	 *
	 *   header      'TWSK', int32 version (1), int32 LightSkybox flags, float radius (game units, bind pose),
	 *               int32 vertexes, indexes, textures, batches, bones, timelines, tracks, sky frames
	 *   textures    { char path[64] (no extension), int32 flags (1 = clamp) } per texture
	 *   timelines   { int32 mode (0 = WoW's day: the frames spread evenly over 0..2880 half-minutes; 1 = real time,
	 *               looping), float duration (ms, mode 1), int32 frames } per timeline
	 *   tracks      { int32 timeline (-1 = constant: one frame), int32 components, int32 frames,
	 *               float values[frames * components] } per track; interpolated linearly, wrapping around
	 *   bones       { int32 parent (-1 = none), int32 track (the bone's local matrix: 12 floats, rows of a 3x4,
	 *               -1 = identity) } per bone; a bone's matrix is its parent's times its local one
	 *   batches     { int32 first index, index count, blend (M2: 0 opaque, 1 alpha key, 2 alpha, 3 no-alpha add,
	 *               4 add, 5 mod, 6 mod2x, 7 blend add), combine (0 texture 1, 1 texture 1 * texture 2, 2 the same * 2,
	 *               3 texture 1 + texture 2), material flags (1 unlit, 4 two-sided, 8 no depth test, 16 no depth
	 *               write), texture coordinates of each texture (0 UV1, 1 UV2, 2 sphere map) x2, edge fade (0/1),
	 *               texture x2 (-1 = none), texture transform track x2 (6 floats: u' = a u + b v + c,
	 *               v' = d u + e v + f; -1 = none), colour track (rgb), alpha track, texture weight track (-1 = 1),
	 *               WoW pixel shader name hash (unused) } = 16 int32 per batch, in drawing order
	 *   vertexes    { float position[3] (game units), normal[3], uv1[2], uv2[2], uint8 bones[4], weights[4] } (48 bytes)
	 *   indexes     uint16 per index
	 *   sky         sky frames x six colours (rgb, top to the horizon's fog) over WoW's day, as the timeline mode 0
	 *
	 * Game axes: the M2's own (x, y, z up) = the game's; positions times 36 (yards to game units). Bone matrices are
	 * worked out as the map viewer's skybox renderer does (pivot, translation, rotation, scale), in game axes.
	 */
	async write_sky_model() {
		const info = this.fog?.skybox_info;
		if (!info || !(info.file_data_id > 0))
			return false;
		const core = require('../../core');
		const M2Loader = require('../loaders/M2Loader');
		const BLPFile = require('../../casc/blp');
		const ShaderMapper = require('../ShaderMapper');
		const casc = core.view.casc;
		const m2 = new M2Loader(await casc.getFile(info.file_data_id));
		await m2.load();
		const skin = m2.skins?.[0];
		if (!skin || !m2.vertices?.length) {
			this.issue('skybox model ' + info.file_data_id + ' has no geometry: no live sky');
			return false;
		}
		if (!skin.isLoaded)
			await skin.load();
		const S = UNITS_PER_YARD;
		const flags = info.flags | 0;
		// the animation the map viewer plays (Stand, else 147), its aliases followed
		let ai = -1;
		if (m2.animations?.length) {
			ai = m2.animations.findIndex(a => a.id === 0);
			if (ai < 0)
				ai = m2.animations.findIndex(a => a.id === 147);
			if (ai >= 0) {
				await m2.loadAnimsForIndex(ai);
				for (let guard = 0; m2.animations[ai] && (m2.animations[ai].flags & 0x40) && guard < 16; guard++) {
					ai = m2.animations[ai].aliasNext;
					await m2.loadAnimsForIndex(ai);
				}
			}
		}
		const duration = ai >= 0 ? (m2.animations[ai]?.duration ?? 0) : 0;
		const loops = m2.globalLoops ?? [];

		// timelines: the animation (WoW's day when the skybox follows the time of day, else real time), then each
		// global sequence (real time); frames: every 10 half-minutes of the day, or every 50 ms of a loop (at most 512)
		const timelines = [];
		const tl_main = duration > 0 ? timelines.push((flags & 1) ? { mode: 0, dur: duration, frames: 288 } : { mode: 1, dur: duration, frames: Math.min(512, Math.max(2, Math.ceil(duration / 50))) }) - 1 : -1;
		const tl_global = loops.map(d => d > 0 ? timelines.push({ mode: 1, dur: d, frames: Math.min(512, Math.max(2, Math.ceil(d / 50))) }) - 1 : -1);
		// the timeline of a track and the time (ms of its own clock) of frame k of that timeline
		const timeline_of = (blk) => {
			if (!blk?.timestamps?.length)
				return -1;
			const a = blk.timestamps.length <= ai || ai < 0 ? 0 : ai;
			if (!blk.timestamps[a] || blk.timestamps[a].length < 2)
				return -1;
			const gs = blk.globalSeq;
			if (gs !== undefined && gs < loops.length)
				return tl_global[gs];
			return tl_main;
		};
		const frame_time = (tl, k) => tl < 0 ? 0 : (timelines[tl].mode === 0 ? k / timelines[tl].frames * timelines[tl].dur : k / timelines[tl].frames * timelines[tl].dur);
		// a track's value at a time (M2RendererGL's _animate_track: keys of the animation, else the first set)
		const lerp = (a, b, t) => a + (b - a) * t;
		const lerpv = (a, b, t) => a.map((v, i) => lerp(v, b[i], t));
		const slerp = (a, b, t) => {
			let [bx, by, bz, bw] = b;
			let cos = a[0] * bx + a[1] * by + a[2] * bz + a[3] * bw;
			if (cos < 0) { cos = -cos; bx = -bx; by = -by; bz = -bz; bw = -bw; }
			let s0 = 1 - t, s1 = t;
			if (1 - cos > 1e-6) {
				const om = Math.acos(cos), so = Math.sin(om);
				s0 = Math.sin((1 - t) * om) / so;
				s1 = Math.sin(t * om) / so;
			}
			return [s0 * a[0] + s1 * bx, s0 * a[1] + s1 * by, s0 * a[2] + s1 * bz, s0 * a[3] + s1 * bw];
		};
		const track_at = (blk, t, def, mix) => {
			if (!blk?.timestamps?.length)
				return def;
			const a = blk.timestamps.length <= ai || ai < 0 ? 0 : ai;
			const ts = blk.timestamps[a], vs = blk.values[a];
			if (!ts?.length)
				return def;
			if (ts.length === 1 || t <= ts[0])
				return vs[0];
			if (t >= ts[ts.length - 1])
				return vs[vs.length - 1];
			let lo = 0, hi = ts.length - 1;
			while (lo < hi) {
				const mid = (lo + hi + 1) >> 1;
				if (ts[mid] <= t) lo = mid; else hi = mid - 1;
			}
			const dt = ts[lo + 1] - ts[lo];
			if (blk.interpolation === 0 || dt <= 0)
				return vs[lo];
			return mix(vs[lo], vs[lo + 1], Math.min((t - ts[lo]) / dt, 1));
		};

		const tracks = [];
		const add_track = (tl, comps, fn) => {
			const frames = tl < 0 ? 1 : timelines[tl].frames;
			const values = new Float32Array(frames * comps);
			for (let k = 0; k < frames; k++)
				values.set(fn(frame_time(tl, k)), k * comps);
			tracks.push({ tl, comps, frames, values });
			return tracks.length - 1;
		};

		// 4x4 helpers, column-major (the viewer's)
		const mmul = (a, b) => {
			const o = new Array(16);
			for (let c = 0; c < 4; c++)
				for (let r = 0; r < 4; r++)
					o[c * 4 + r] = a[r] * b[c * 4] + a[4 + r] * b[c * 4 + 1] + a[8 + r] * b[c * 4 + 2] + a[12 + r] * b[c * 4 + 3];
			return o;
		};
		const mtrans = (x, y, z) => [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, x, y, z, 1];
		const mscale = (x, y, z) => [x, 0, 0, 0, 0, y, 0, 0, 0, 0, z, 0, 0, 0, 0, 1];
		const mquat = (x, y, z, w) => {
			const x2 = x + x, y2 = y + y, z2 = z + z, xx = x * x2, xy = x * y2, xz = x * z2, yy = y * y2, yz = y * z2, zz = z * z2, wx = w * x2, wy = w * y2, wz = w * z2;
			return [1 - (yy + zz), xy + wz, xz - wy, 0, xy - wz, 1 - (xx + zz), yz + wx, 0, xz + wy, yz - wx, 1 - (xx + yy), 0, 0, 0, 0, 1];
		};
		// viewer (Y up: x, z, -y of the game's) to game axes, 3x4 rows, translation in game units
		const to_game = (m) => {
			const A = (r, c) => m[c * 4 + r];
			// C = [[1,0,0],[0,0,-1],[0,1,0]]: game = C viewer; G = C A C^T
			const C = [[1, 0, 0], [0, 0, -1], [0, 1, 0]];
			const out = [];
			for (let r = 0; r < 3; r++) {
				for (let c = 0; c < 3; c++) {
					let s = 0;
					for (let i = 0; i < 3; i++)
						for (let j = 0; j < 3; j++)
							s += C[r][i] * A(i, j) * C[c][j];
					out.push(s);
				}
				out.push(S * (C[r][0] * m[12] + C[r][1] * m[13] + C[r][2] * m[14]));
			}
			return out;
		};

		// bones: each one's local matrix (the viewer's compute_bone_matrices) on its timeline
		const bones = [];
		let mixed = 0;
		for (const bone of m2.bones ?? []) {
			const tls = [bone.translation, bone.rotation, bone.scale].map(timeline_of).filter(t => t >= 0);
			const has = [bone.translation, bone.rotation, bone.scale].some(b => b?.timestamps?.length && b.timestamps[b.timestamps.length <= ai || ai < 0 ? 0 : ai]?.length);
			if (new Set(tls).size > 1)
				mixed++;
			let track = -1;
			if (has) {
				const tl = tls.length ? tls[0] : -1;
				const [px, py, pz] = bone.pivot;
				track = add_track(tl, 12, (t) => {
					let m = mtrans(px, py, pz);
					const tr = track_at(bone.translation, t, null, lerpv);
					if (tr) m = mmul(m, mtrans(tr[0], tr[1], tr[2]));
					const q = track_at(bone.rotation, t, null, slerp);
					if (q) m = mmul(m, mquat(q[0], q[1], q[2], q[3]));
					const s = track_at(bone.scale, t, null, lerpv);
					if (s) m = mmul(m, mscale(s[0], s[1], s[2]));
					return to_game(mmul(m, mtrans(-px, -py, -pz)));
				});
			}
			bones.push({ parent: bone.parentBone >= 0 && bone.parentBone < m2.bones.length ? bone.parentBone : -1, track });
		}
		if (mixed)
			this.issue('skybox model: ' + mixed + ' bones animate on two clocks; sampled on the first');

		// colours, texture weights, texture transforms (M2RendererGL: _update_submesh_colors, _update_tex_weights,
		// _update_tex_matrices), each once
		const color_track = new Map(), alpha_track = new Map(), weight_track = new Map(), tt_track = new Map();
		const color_of = (i) => {
			if (!color_track.has(i)) {
				const c = m2.colors[i];
				color_track.set(i, add_track(timeline_of(c.color), 3, (t) => track_at(c.color, t, [1, 1, 1], lerpv).slice(0, 3)));
				alpha_track.set(i, add_track(timeline_of(c.alpha), 1, (t) => [track_at(c.alpha, t, 32767, lerp) / 32768]));
			}
			return [color_track.get(i), alpha_track.get(i)];
		};
		const weight_of = (i) => {
			if (!weight_track.has(i)) {
				const w = m2.textureWeights[i];
				weight_track.set(i, add_track(timeline_of(w), 1, (t) => [track_at(w, t, 32767, lerp) / 32768]));
			}
			return weight_track.get(i);
		};
		const transform_of = (i) => {
			if (!tt_track.has(i)) {
				const tt = m2.textureTransforms[i];
				const tl = [tt.translation, tt.rotation, tt.scaling].map(timeline_of).find(t => t >= 0) ?? -1;
				tt_track.set(i, add_track(tl, 6, (t) => {
					let m = mtrans(0, 0, 0);
					if (tt.rotation?.values?.length) {
						const q = track_at(tt.rotation, t, [0, 0, 0, 1], slerp);
						m = mmul(mmul(mmul(m, mtrans(0.5, 0.5, 0)), mquat(q[0], q[1], q[2], q[3])), mtrans(-0.5, -0.5, 0));
					}
					if (tt.scaling?.values?.length) {
						const s = track_at(tt.scaling, t, [1, 1, 1], lerpv);
						m = mmul(mmul(mmul(m, mtrans(0.5, 0.5, 0)), mscale(s[0], s[1], s[2])), mtrans(-0.5, -0.5, 0));
					}
					if (tt.translation?.values?.length) {
						const tr = track_at(tt.translation, t, [0, 0, 0], lerpv);
						m = mmul(m, mtrans(tr[0], tr[1], tr[2]));
					}
					return [m[0], m[4], m[12], m[1], m[5], m[13]];
				}));
			}
			return tt_track.get(i);
		};

		// WoW's pixel combiners as the engine draws them: [combine, texture 1 without alpha, texture 2 without alpha]
		const COMBINE = {
			Combiners_Opaque: [0, 1, 0], Combiners_Mod: [0, 0, 0], Combiners_Mod_Depth: [0, 0, 0], Illum: [0, 0, 0],
			Combiners_Mod_Dual_Crossfade: [0, 0, 0], Combiners_Opaque_Alpha: [0, 1, 0], Combiners_Opaque_Alpha_Alpha: [0, 1, 0],
			Combiners_Opaque_Mod: [1, 1, 0], Combiners_Opaque_Opaque: [1, 1, 1], Combiners_Mod_Mod: [1, 0, 0],
			Combiners_Mod_Opaque: [1, 0, 1], Combiners_Mod_Mod_Depth: [1, 0, 0], Combiners_Opaque_ModNA_Alpha: [1, 1, 1],
			Combiners_Mod_Mod_Mod_Const: [1, 0, 0],
			Combiners_Opaque_Mod2x: [2, 1, 0], Combiners_Opaque_Mod2xNA: [2, 1, 1], Combiners_Mod_Mod2x: [2, 0, 0],
			Combiners_Mod_Mod2xNA: [2, 0, 1], Combiners_Opaque_Mod2xNA_Alpha: [2, 1, 1], Combiners_Opaque_Mod2xNA_Alpha_Add: [2, 1, 1],
			Combiners_Opaque_Mod2xNA_Alpha_3s: [2, 1, 1], Combiners_Opaque_Mod2xNA_Alpha_Alpha: [2, 1, 1],
			Combiners_Opaque_Mod2xNA_Alpha_UnshAlpha: [2, 1, 1],
			Combiners_Mod_Add: [3, 0, 1], Combiners_Mod_AddNA: [3, 0, 1], Combiners_Opaque_AddAlpha: [3, 1, 0],
			Combiners_Opaque_AddAlpha_Alpha: [3, 1, 0], Combiners_Mod_AddAlpha: [3, 0, 0], Combiners_Mod_AddAlpha_Alpha: [3, 0, 0],
			Combiners_Opaque_AddAlpha_Wgt: [3, 1, 0], Combiners_Mod_AddAlpha_Wgt: [3, 0, 0], Combiners_Mod_Add_Alpha: [3, 0, 1],
			Combiners_Opaque_Mod_Add_Wgt: [3, 1, 0]
		};
		// the texture coordinates of each texture by WoW's vertex shader (0 UV1, 1 UV2, 2 sphere map) and edge fade
		const UVS = {
			Diffuse_T1: [0, 0], Diffuse_Env: [2, 2], Diffuse_T1_T2: [0, 1], Diffuse_T1_Env: [0, 2], Diffuse_Env_T1: [2, 0],
			Diffuse_Env_Env: [2, 2], Diffuse_T1_Env_T1: [0, 2], Diffuse_T1_T1: [0, 0], Diffuse_T1_T1_T1: [0, 0],
			Diffuse_EdgeFade_T1: [0, 0, 1], Diffuse_T2: [1, 1], Diffuse_T1_Env_T2: [0, 2], Diffuse_EdgeFade_T1_T2: [0, 1, 1],
			Diffuse_EdgeFade_Env: [2, 2, 1], Diffuse_T1_T2_T1: [0, 1], Diffuse_T1_T2_T3: [0, 1], Color_T1_T2_T3: [1, 1],
			BW_Diffuse_T1: [0, 0], BW_Diffuse_T1_T2: [0, 1]
		};
		const textures = [], texture_index = new Map();
		const texture_of = async (fid, tex_flags, no_alpha) => {
			const key = fid + (no_alpha ? '_na' : '');
			if (texture_index.has(key))
				return texture_index.get(key);
			const rel = this.texture_dir + '/skym_' + key;
			try {
				const blp = new BLPFile(await casc.getFile(fid));
				const full = path.join(this.game, rel + '.png');
				await fsp.mkdir(path.dirname(full), { recursive: true });
				await blp.toPNG(no_alpha ? 0b0111 : 0b1111).writeToFile(full);
				this.files.push(rel + '.png');
			} catch (e) {
				this.issue('skybox texture ' + fid + ' not exported (' + e.message + ')');
				texture_index.set(key, -1);
				return -1;
			}
			// (M2 texture flags: 1 wrap u, 2 wrap v; the engine clamps both or neither)
			textures.push({ path: rel, flags: (tex_flags & 3) === 3 ? 0 : 1 });
			texture_index.set(key, textures.length - 1);
			return textures.length - 1;
		};
		const hash = (s) => { let h = 0; for (const ch of s ?? '') h = (h * 31 + ch.charCodeAt(0)) | 0; return h; };

		// batches: every texture unit of the skin, in M2RendererGL's order (priority plane, material layer, then the
		// blend mode: opaque, alpha key, alpha, then the adds and mods), else as in the file
		const EGX = [0, 1, 2, 10, 3, 4, 5, 13];
		const blend_of = (tu) => EGX[m2.materials?.[tu.materialIndex]?.blendingMode ?? 0] ?? 0;
		const units = skin.textureUnits.map((tu, i) => ({ tu, i })).sort((a, b) => ((a.tu.priority ?? 0) - (b.tu.priority ?? 0))
			|| ((a.tu.materialLayer ?? 0) - (b.tu.materialLayer ?? 0)) || (blend_of(a.tu) - blend_of(b.tu)) || (a.i - b.i));
		const batches = [];
		for (const { tu } of units) {
			const sm = skin.subMeshes[tu.skinSectionIndex];
			if (!sm)
				continue;
			const mat = m2.materials?.[tu.materialIndex] ?? { blendingMode: 0, flags: 0 };
			const ps = ShaderMapper.getPixelShader(tu.textureCount, tu.shaderID) ?? 'Combiners_Mod';
			const vs = ShaderMapper.getVertexShader(tu.textureCount, tu.shaderID) ?? 'Diffuse_T1';
			let [combine, na0, na1] = COMBINE[ps] ?? [0, 0, 0];
			const uvs = UVS[vs] ?? [0, 0];
			const tex = [-1, -1], ttk = [-1, -1];
			const n = Math.min(tu.textureCount, 2);
			for (let j = 0; j < n; j++) {
				const ti = m2.textureCombos[tu.textureComboIndex + j];
				const t = m2.textures[ti];
				if (!t || !(t.fileDataID > 0))
					continue;
				tex[j] = await texture_of(t.fileDataID, t.flags, j ? na1 : na0);
				const lk = m2.textureTransformsLookup?.[tu.textureTransformComboIndex + j];
				if (uvs[j] !== 2 && lk !== undefined && lk < (m2.textureTransforms?.length ?? 0))
					ttk[j] = transform_of(lk);
			}
			if (tex[1] < 0)
				combine = 0;
			const [ct, at] = tu.colorIndex < (m2.colors?.length ?? 0) ? color_of(tu.colorIndex) : [-1, -1];
			const wl = m2.transparencyLookup?.[tu.textureWeightComboIndex];
			const wt = wl !== undefined && wl < (m2.textureWeights?.length ?? 0) ? weight_of(wl) : -1;
			batches.push([sm.triangleStart, sm.triangleCount, mat.blendingMode, combine, mat.flags, uvs[0], uvs[1], uvs[2] ?? 0,
				tex[0], tex[1], ttk[0], ttk[1], ct, at, wt, hash(ps)]);
		}

		// the sky dome's colours over WoW's day (every 10 half-minutes)
		const sky_frames = this.light_order ? 288 : 0;
		const sky = new Float32Array(sky_frames * 18);
		for (let k = 0; k < sky_frames; k++) {
			const s = this.mix_light(this.fog, this.light_order, k * 10)?.sky ?? this.light?.sky;
			for (let c = 0; c < 6; c++)
				for (let e = 0; e < 3; e++)
					sky[k * 18 + c * 3 + e] = s?.[c]?.[e] ?? 0;
		}

		// geometry, game axes
		const nv = m2.vertices.length / 3;
		const idx = skin.triangles.map(i => skin.indices[i]);
		let radius = 0;
		const vb = Buffer.alloc(nv * 48);
		for (let i = 0; i < nv; i++) {
			const v = m2.vertices, nr = m2.normals, o = i * 48;
			const p = [v[i * 3] * S, -v[i * 3 + 2] * S, v[i * 3 + 1] * S];
			radius = Math.max(radius, Math.hypot(...p));
			p.forEach((x, k) => vb.writeFloatLE(x, o + k * 4));
			[nr[i * 3], -nr[i * 3 + 2], nr[i * 3 + 1]].forEach((x, k) => vb.writeFloatLE(x, o + 12 + k * 4));
			vb.writeFloatLE(m2.uv[i * 2], o + 24); vb.writeFloatLE(m2.uv[i * 2 + 1], o + 28);
			vb.writeFloatLE(m2.uv2?.[i * 2] ?? 0, o + 32); vb.writeFloatLE(m2.uv2?.[i * 2 + 1] ?? 0, o + 36);
			for (let k = 0; k < 4; k++) {
				vb.writeUInt8(m2.boneIndices?.[i * 4 + k] ?? 0, o + 40 + k);
				vb.writeUInt8(m2.boneWeights?.[i * 4 + k] ?? (k ? 0 : 255), o + 44 + k);
			}
		}

		const parts = [];
		const ints = (...a) => { const b = Buffer.alloc(a.length * 4); a.forEach((x, i) => b.writeInt32LE(x | 0, i * 4)); parts.push(b); };
		const floats = (a) => { parts.push(Buffer.from(new Float32Array(a).buffer)); };
		parts.push(Buffer.from('TWSK', 'latin1'));
		ints(1, flags);
		floats([radius]);
		ints(nv, idx.length, textures.length, batches.length, bones.length, timelines.length, tracks.length, sky_frames);
		for (const t of textures) {
			const b = Buffer.alloc(68);
			b.write(t.path.slice(0, 63), 0, 'latin1');
			b.writeInt32LE(t.flags, 64);
			parts.push(b);
		}
		for (const t of timelines) {
			ints(t.mode);
			floats([t.dur]);
			ints(t.frames);
		}
		for (const t of tracks) {
			ints(t.tl, t.comps, t.frames);
			parts.push(Buffer.from(t.values.buffer));
		}
		for (const b of bones)
			ints(b.parent, b.track);
		for (const b of batches)
			ints(...b);
		parts.push(vb);
		const ib = Buffer.alloc(idx.length * 2);
		idx.forEach((x, i) => ib.writeUInt16LE(x, i * 2));
		parts.push(ib);
		floats(sky);
		const rel = 'maps/' + this.name + '.twsky';
		await this.write(rel, Buffer.concat(parts));
		this.sky_model_path = rel;
		this.sky_model_info = { file_data_id: info.file_data_id, flags, vertexes: nv, batches: batches.length, bones: bones.length, timelines: timelines.map(t => t.mode + ':' + t.dur + ':' + t.frames), tracks: tracks.length, textures: textures.length, anim: ai >= 0 ? m2.animations[ai].id : -1, shaders: [...new Set(units.map(({ tu }) => ShaderMapper.getVertexShader(tu.textureCount, tu.shaderID) + '/' + ShaderMapper.getPixelShader(tu.textureCount, tu.shaderID) + '/b' + (m2.materials?.[tu.materialIndex]?.blendingMode)))] };
		return true;
	}

	/**
	 * The map's particle effects (WoW's M2 particle and ribbon emitters on the placed models: torches, braziers, the
	 * smoke around Sargeras' sword). Every model with emitters is exported once by the model exporter (JAExporter, a
	 * static model at the map's scale), which writes both effect versions: the stock .efx and the exact WoW emitter
	 * data (.m2fx) that NicJK's runtime plays (cgame cg_m2fx.c). maps/<name>.twpfx lists where they are:
	 *   twpfx 1
	 *   pfx <m2fx path> <efx path|-> <origin x y z> <forward x y z> <left x y z> <up x y z> <scale>
	 * (game units; the axes are the model's in the world, as the .tworld instance places its mesh).
	 */
	async write_particles() {
		const core = require('../../core');
		if (!core.view?.casc || !this.pfx_candidates?.length)
			return;
		const M2Loader = require('../loaders/M2Loader');
		const JAExporter = require('./JAExporter');
		const listfile = require('../../casc/listfile');
		const by_file = new Map();
		for (const c of this.pfx_candidates) {
			const k = c.file.toLowerCase();
			if (!by_file.has(k))
				by_file.set(k, []);
			by_file.get(k).push(c);
		}
		const f = (v) => (Math.round(v * 1000) / 1000).toString();
		const lines = ['twpfx 1'];
		let models = 0, placed = 0;
		for (const list of by_file.values()) {
			let j;
			try {
				j = JSON.parse(await fsp.readFile(list[0].file.replace(/\.obj$/i, '.json'), 'utf8'));
			} catch (e) {
				continue;
			}
			if (!j.fileDataID)
				continue;
			let m2;
			try {
				m2 = new M2Loader(await core.view.casc.getFile(j.fileDataID));
				await m2.load();
			} catch (e) {
				continue;
			}
			if (!m2.effects || (m2.effects.particles.length === 0 && m2.effects.ribbons.length === 0))
				continue;
			const fileName = listfile.getByID(j.fileDataID) ?? (j.fileDataID + '.m2');
			let res;
			try {
				const ex = new JAExporter(m2, { fileDataID: j.fileDataID });
				res = await ex.export(this.game, { fileName, name: path.basename(fileName, '.m2'), kind: 'static', scale: UNITS_PER_YARD, effectsOnly: true });
				for (const t of ex.issues)
					this.issue('particles of ' + path.basename(fileName) + ': ' + t);
			} catch (e) {
				this.issue('particles of ' + path.basename(fileName) + ' not exported: ' + e.message);
				continue;
			}
			// what the model export wrote (effects, .m2fx, effect shaders, textures, models) ships with the map
			for (const x of res?.files ?? [])
				this.files.push(String(x).replace(/\\/g, '/'));
			const m2fx = res?.nativeEffects?.file;
			if (!m2fx)
				continue;
			const efx = (res.files ?? []).find(x => /\.efx$/i.test(x)) ?? '-';
			models++;
			for (const c of list) {
				const r = c.rot;
				lines.push(['pfx', m2fx, efx, ...c.origin.map(f), f(r[0]), f(r[3]), f(r[6]), f(r[1]), f(r[4]), f(r[7]), f(r[2]), f(r[5]), f(r[8]), f(c.s)].join(' '));
				placed++;
			}
		}
		this.pfx_report = { models, placed };
		if (models)
			await this.write('maps/' + this.name + '.twpfx', lines.join('\n') + '\n');
	}

	/** The collision BSP (NicJK's writer, a copy in the tools folder): maps/<name>.bsp in the game folder. */
	async compile() {
		if (!this.tools)
			throw new Error('the folder of write_collision_bsp_wow.py is not set');
		const out = path.join(this.game, 'maps', this.name + '.bsp');
		const run = (what, args) => new Promise((resolve, reject) => {
			const proc = spawn(this.python, args, { windowsHide: true });
			let tail = '';
			const on = (d) => tail = (tail + d.toString()).slice(-4000);
			proc.stdout.on('data', on);
			proc.stderr.on('data', on);
			proc.on('error', reject);
			proc.on('close', (code) => code === 0 ? resolve(tail) : reject(new Error(what + ' failed (' + code + '): ' + tail)));
		});
		await run('collision BSP writer', [path.join(this.tools, 'write_collision_bsp_wow.py'), this.dir, this.name, '--mapdir', path.join(this.dir, 'maps'), '--out', out, '--sky', this.sky_shader]);
		// the player starts: on the floor a player can walk to in the playable area (fix_spawns.py, from the world file)
		const sp = [path.join(this.tools, 'fix_spawns.py'), path.join(this.game, 'maps', this.name + '.tworld'), out];
		if (this.play_box)
			sp.push('--box', ...this.play_box.map(v => String(Math.round(v))));
		this.spawn_log = await run('player starts', sp);
		this.files.push('maps/' + this.name + '.bsp');
		return out;
	}
}

module.exports = JATWorldBuilder;
