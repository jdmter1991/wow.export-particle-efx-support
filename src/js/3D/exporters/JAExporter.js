/*!
	wowexport (https://github.com/Kruithne/wow.export)
	License: MIT
 */

// Jedi Academy export of an M2 model: a folder laid out like a .pk3
// (models/, shaders/, ext_data/, effects/) plus a report of what was
// written and what could not be represented.
//
// Model kinds:
//   static   models/map_objects/wow/<name>.md3 (one frame)
//   weapon   models/weapons2/wow_<name>/saber_w.glm on the one-bone "*default"
//            skeleton, with blade tags and a .sab file, so it is usable as a saber
//   skeletal models/players/wow_<name>/model.glm + model.gla (the model's own
//            skeleton), animation.cfg, model_default.skin and an .npc file

const path = require('path');
const fsp = require('fs').promises;
const core = require('../../core');
const log = require('../../log');
const listfile = require('../../casc/listfile');
const DBItemDisplays = require('../../db/caches/DBItemDisplays');
const BLPFile = require('../../casc/blp');
const PNGWriter = require('../../png-writer');
const BoneMapper = require('../BoneMapper');
const SKELLoader = require('../loaders/SKELLoader');
const ShaderMapper = require('../ShaderMapper');
const GeosetMapper = require('../GeosetMapper');
const JA = require('../writers/JAModelWriter');
const { convert_effects, m2fx_text } = require('./JAEffectsExport');
const Rig = require('./JAHumanoidRig');
const db2 = require('../../casc/db2');

const FRAME_MS = 50; // Jedi Academy animations run at 20 frames per second
const MAX_BONES_STOCK = 72;
const MAX_BONES_NICJK = 256;

// conversion of a vector from the loader's Y-up space into game space (rows)
const AXES_DEFAULT = [1, 0, 0, 0, 0, -1, 0, 1, 0]; // WoW x forward, y left, z up = the game's axes
// a weapon's length (WoW +x) becomes the hilt's +z; WoW's up becomes the hilt's +x, which is
// the side that faces up when the weapon is held out (checked in game against the model viewer)
const AXES_WEAPON = [0, 1, 0, 0, 0, 1, 1, 0, 0];
// How WoW holds a weapon, as seen from the game's own hand tag: a weapon model is turned by this (rows; hilt axes
// above -> the stock humanoid's *r_hand frame) so a stock character holds it as WoW does. It is the WoW grip of a
// human (from the first frame of Stand) against the game's *r_hand, averaged over the saber stances, running and
// swings (they differ by up to 10 degrees, as the game turns its hand tag bone in each move). Models made here
// turn their own hand and holster tags back by it, so they keep WoW's grip exactly.
const WEAPON_GRIP = [
	[-0.20472, -0.968, 0.14515],
	[0.95912, -0.16878, 0.22716],
	[-0.19539, 0.18572, 0.96298]
];
// a sword has no hum: its loop is a tenth of a second of silence (an empty name makes the game complain)
const SILENT_SOUND = 'sound/weapons/wow/silence.wav';
const silent_wav = () => {
	const n = 2205, b = Buffer.alloc(44 + n * 2);
	b.write('RIFF', 0); b.writeUInt32LE(36 + n * 2, 4); b.write('WAVEfmt ', 8);
	b.writeUInt32LE(16, 16); b.writeUInt16LE(1, 20); b.writeUInt16LE(1, 22); b.writeUInt32LE(22050, 24);
	b.writeUInt32LE(44100, 28); b.writeUInt16LE(2, 32); b.writeUInt16LE(16, 34); b.write('data', 36); b.writeUInt32LE(n * 2, 40);
	return b;
};
// a held weapon has one detail level, its whole mesh: the layers WoW draws with the second UV set get it only at
// the first level (model.uv2), so lower levels smeared the Titanargus scythe's energy into fog; and a weapon is a
// small part of what is drawn
const WEAPON_LODS = [1];
// WoW's sheathe types: where an item is worn when not drawn. Back for two-handers (1), staves and polearms (2),
// shields (4) and the large ones (5, 7); the hip for one-handers (3) and off-hand items (6).
const SHEATHE_BACK = new Set([1, 2, 4, 5, 7]);
// WoW's sheath attachment points (26/27 back, 28 shield, 30/31 staff, 32/33 hips) and which one a sheathe type uses
// for the main and the off hand: wowhead's model viewer's table (the main hand on the left hip, the off hand on the right)
const WOW_SHEATH_POINTS = [26, 27, 28, 30, 31, 32, 33];
const SHEATH_ATTACHMENTS = { 1: [26, 27], 2: [30, 31], 3: [32, 33], 4: [26, 27], 5: [26, 27], 6: [26, 27], 7: [26, 27], 8: [26, 27], 9: [33, 28] };
let item_tables = null;	// display id -> item ids (read once)
/**
 * How WoW wears a weapon model: from the items that use it (Item.InventoryType and SheatheType, the most common
 * among them). Name rules (_1h_ / _2h_, staff, polearm) only when no item uses it.
 */
const weapon_item_info = async (file_data_id, file_name) => {
	const tally = new Map(), names = new Map();
	try {
		await DBItemDisplays.initializeItemDisplays();
		const displays = (DBItemDisplays.getItemDisplaysByFileDataID(file_data_id) ?? []).map(d => d.ID);
		if (displays.length > 0) {
			if (!item_tables) {
				const app_display = new Map();
				for (const [id, row] of await db2.ItemAppearance.getAllRows())
					app_display.set(id, row.ItemDisplayInfoID);
				item_tables = new Map();
				for (const row of (await db2.ItemModifiedAppearance.getAllRows()).values()) {
					const d = app_display.get(row.ItemAppearanceID);
					if (!d)
						continue;
					if (!item_tables.has(d))
						item_tables.set(d, []);
					item_tables.get(d).push(row.ItemID);
				}
			}
			for (const d of displays) {
				for (const item_id of item_tables.get(d) ?? []) {
					const item = await db2.Item.getRow(item_id);
					if (!item || !item.SheatheType)
						continue;
					const key = item.SheatheType + ':' + (item.InventoryType === 17 ? 2 : 1);
					tally.set(key, (tally.get(key) ?? 0) + 1);
					if (!names.has(key)) {
						const sparse = await db2.ItemSparse.getRow(item_id);
						if (sparse?.Display_lang)
							names.set(key, sparse.Display_lang);
					}
				}
			}
		}
	} catch (e) {
		// the name decides
	}
	if (tally.size > 0) {
		const [key, count] = [...tally].sort((a, b) => b[1] - a[1])[0];
		const [sheathe, hands] = key.split(':').map(Number);
		return { sheathe, hands, source: count + ' item(s)', item: names.get(key) ?? null };
	}
	const name = String(file_name ?? '').toLowerCase();
	const two = /_2h_|staff|polearm/.test(name);
	return { sheathe: /staff|polearm/.test(name) ? 2 : two ? 1 : 3, hands: two ? 2 : 1, source: 'file name', item: null };
};
const grip_vec = (v) => WEAPON_GRIP.map(r => r[0] * v[0] + r[1] * v[1] + r[2] * v[2]);
// a tag's x and y axes given the weapon's own axes there: the frame turned back by the grip
const grip_tag_axes = (x, y) => {
	const z = [x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0]];
	const col = (j) => [0, 1, 2].map(r => WEAPON_GRIP[j][0] * x[r] + WEAPON_GRIP[j][1] * y[r] + WEAPON_GRIP[j][2] * z[r]);
	return [col(0), col(1)];
};

// WoW animation id -> the game's animation names that play it
const ANIMATION_MAP = {
	0: ['BOTH_STAND1', 'BOTH_STAND2', 'BOTH_STAND3', 'BOTH_STAND4', 'BOTH_STAND6', 'BOTH_STAND1IDLE1', 'BOTH_STAND2IDLE1', 'BOTH_STAND2IDLE2', 'BOTH_STAND5IDLE1', 'BOTH_GUARD_IDLE1', 'BOTH_SLEEP1'],
	1: ['BOTH_DEATH1', 'BOTH_DEATH2', 'BOTH_DEATH3', 'BOTH_DEATH4', 'BOTH_DEATH5', 'BOTH_DEATH6', 'BOTH_DEATH7', 'BOTH_DEATH8', 'BOTH_DEATH9', 'BOTH_DEATH10', 'BOTH_DEATH11', 'BOTH_DEATH12', 'BOTH_DEATH13', 'BOTH_DEATH14', 'BOTH_DEATH15', 'BOTH_DEATH16', 'BOTH_DEATH17', 'BOTH_DEATH18', 'BOTH_DEATH19', 'BOTH_DEATH20'],
	4: ['BOTH_WALK1', 'BOTH_WALK2', 'BOTH_WALK5', 'BOTH_WALK6', 'BOTH_WALK7'],
	5: ['BOTH_RUN1', 'BOTH_RUN2', 'BOTH_RUN4', 'BOTH_SPRINT'],
	6: ['BOTH_DEAD1', 'BOTH_DEAD2', 'BOTH_DEAD3', 'BOTH_DEAD4', 'BOTH_DEAD5', 'BOTH_DEAD6', 'BOTH_DEAD7', 'BOTH_DEAD8', 'BOTH_DEAD9', 'BOTH_DEAD10'],
	8: ['BOTH_PAIN1', 'BOTH_PAIN2', 'BOTH_PAIN3', 'BOTH_PAIN4', 'BOTH_PAIN5', 'BOTH_PAIN6', 'BOTH_PAIN7', 'BOTH_PAIN8', 'BOTH_PAIN9', 'BOTH_PAIN10', 'BOTH_PAIN11', 'BOTH_PAIN12', 'BOTH_PAIN13', 'BOTH_PAIN14', 'BOTH_PAIN15', 'BOTH_PAIN16', 'BOTH_PAIN17', 'BOTH_PAIN18'],
	13: ['BOTH_WALKBACK1', 'BOTH_WALKBACK2', 'BOTH_RUNBACK1', 'BOTH_RUNBACK2'],
	16: ['BOTH_MELEE1', 'BOTH_MELEE2', 'BOTH_ATTACK1', 'BOTH_ATTACK2', 'BOTH_ATTACK3'],
	37: ['BOTH_JUMP1'],
	38: ['BOTH_INAIR1'],
	39: ['BOTH_LAND1'],
	41: ['BOTH_SWIM_IDLE1'],
	42: ['BOTH_SWIMFORWARD']
};

// used when the model lacks the animation on the left
const ANIMATION_FALLBACK = { 1: 0, 4: 5, 5: 4, 6: 1, 8: 0, 13: 4, 16: 0, 37: 0, 38: 0, 39: 0, 41: 0, 42: 5 };

const NO_LOOP = new Set([1, 6, 8, 16, 37, 39]);

const slug = (s, max = 24) => (s.toLowerCase().replace(/[^a-z0-9_]+/g, '_').replace(/^_+|_+$/g, '').slice(0, max) || 'model');

const mul_axes = (m, x, y, z) => [
	m[0] * x + m[1] * y + m[2] * z,
	m[3] * x + m[4] * y + m[5] * z,
	m[6] * x + m[7] * y + m[8] * z
];

/**
 * Rotation matrix (row-major 3x3) of a quaternion [x, y, z, w].
 */
const quat_to_mat3 = (q) => {
	const [x, y, z, w] = q;
	const x2 = x + x, y2 = y + y, z2 = z + z;
	const xx = x * x2, xy = x * y2, xz = x * z2;
	const yy = y * y2, yz = y * z2, zz = z * z2;
	const wx = w * x2, wy = w * y2, wz = w * z2;
	return [
		1 - (yy + zz), xy - wz, xz + wy,
		xy + wz, 1 - (xx + zz), yz - wx,
		xz - wy, yz + wx, 1 - (xx + yy)
	];
};

const find_key = (times, t) => {
	let lo = 0, hi = times.length - 1;
	while (lo < hi - 1) {
		const mid = (lo + hi) >> 1;
		if (times[mid] <= t)
			lo = mid;
		else
			hi = mid;
	}

	return lo;
};

/**
 * Sample one M2 track of a bone.
 * @returns {number[]|null} the value, or null when the track has no keys for the sequence
 */
const sample_track = (track, anim_index, time_ms, global_loops, is_quat, seq_duration = 0) => {
	if (!track?.timestamps)
		return null;

	let index = anim_index;
	let t = time_ms;
	if (track.globalSeq !== 0xFFFF && track.globalSeq < global_loops.length) {
		index = 0;
		const loop = global_loops[track.globalSeq];
		t = loop > 0 ? time_ms % loop : 0;
	} else if (seq_duration > 0) {
		t = time_ms % seq_duration;
	}

	const times = track.timestamps[index];
	const values = track.values[index];
	if (!times || times.length === 0)
		return null;

	if (times.length === 1 || t <= times[0])
		return values[0];

	if (t >= times[times.length - 1])
		return values[values.length - 1];

	const k = find_key(times, t);
	const a = values[k], b = values[k + 1];
	const dt = times[k + 1] - times[k];
	if (track.interpolation === 0 || dt <= 0)
		return a;

	const f = (t - times[k]) / dt;
	if (!is_quat)
		return [a[0] + (b[0] - a[0]) * f, a[1] + (b[1] - a[1]) * f, a[2] + (b[2] - a[2]) * f];

	// shortest-path normalised lerp
	const dot = a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3];
	const s = dot < 0 ? -1 : 1;
	const q = [a[0] + (b[0] * s - a[0]) * f, a[1] + (b[1] * s - a[1]) * f, a[2] + (b[2] * s - a[2]) * f, a[3] + (b[3] * s - a[3]) * f];
	const len = Math.hypot(q[0], q[1], q[2], q[3]) || 1;
	return [q[0] / len, q[1] / len, q[2] / len, q[3] / len];
};

class JAExporter {
	/**
	 * @param {M2Loader} m2 loaded model
	 * @param {object} opts
	 * @param {number} opts.fileDataID
	 * @param {Array} [opts.variantTextures]
	 * @param {Array} [opts.geosetMask]
	 */
	constructor(m2, opts = {}) {
		this.m2 = m2;
		this.fileDataID = opts.fileDataID;
		this.variantTextures = opts.variantTextures ?? [];
		this.geosetMask = opts.geosetMask ?? null;
		// texture type -> PNG data URI, for textures composed by the app (character skins)
		this.dataTextures = opts.dataTextures ?? new Map();
		// sections only the helmet hides (exported for a skin without the helmet)
		this.helmetHidden = opts.helmetHidden ?? null;
		// equipment on a character: { name, m2, renderer, textures, attachmentId, collection, boneIndices }
		this.equipment = opts.equipment ?? [];
		// the item skin's particle colours ([set][start|mid|end] = [r, g, b]): an artifact's red pommel fire
		this.particleColors = opts.particleColors ?? null;
		this.src = { m2, variantTextures: this.variantTextures, dataTextures: this.dataTextures, geosetMask: this.geosetMask, helmetHidden: this.helmetHidden, prefix: '' };
		this.issues = [];
		this.files = [];
	}

	issue(text) {
		if (!this.issues.includes(text))
			this.issues.push(text);

		log.write('JA export (%s): %s', this.name, text);
	}

	/**
	 * Decide what kind of game asset a model becomes.
	 */
	static detect_kind(file_name, m2) {
		const f = (file_name ?? '').toLowerCase().replace(/\\/g, '/');
		if (f.includes('/objectcomponents/weapon/') || f.includes('/objectcomponents/shield/'))
			return 'weapon';

		if (f.startsWith('creature/') || f.startsWith('character/'))
			return 'skeletal';

		return 'static';
	}

	/**
	 * Characters left for a file name inside the model folder (game paths hold 63).
	 */
	name_room() {
		return Math.max(6, 62 - this.model_dir.length - 1);
	}

	async write_file(rel, data) {
		const full = path.join(this.root, rel);
		await fsp.mkdir(path.dirname(full), { recursive: true });
		await fsp.writeFile(full, data);
		this.files.push(rel.replace(/\\/g, '/'));
	}

	/**
	 * The texture file a texture slot resolves to (replaceable slots use the chosen skin).
	 */
	resolve_texture(index) {
		const src = this.src;
		const tex = src.m2.textures[index];
		const type = src.m2.textureTypes[index];
		if (tex === undefined)
			return 0;

		if (type > 0) {
			if (src.dataTextures?.has(type))
				return 'data-' + type;

			if (type >= 11 && type < 14)
				return src.variantTextures[type - 11] ?? 0;

			if (type > 1 && type < 5)
				return src.variantTextures[type - 2] ?? 0;

			return tex.fileDataID || 0;
		}

		return tex.fileDataID;
	}

	/**
	 * A texture the app composed (data URI) written as PNG; returns its game path.
	 */
	async export_data_texture(key) {
		if (this.texture_paths.has(key))
			return this.texture_paths.get(key);

		let game_path = null;
		try {
			const uri = this.dataTextures.get(Number(key.slice(5)));
			const game = this.model_dir + '/skin_' + key.slice(5);
			const full = path.join(this.root, game + '.png');
			await fsp.mkdir(path.dirname(full), { recursive: true });
			await fsp.writeFile(full, Buffer.from(uri.replace(/^data[^,]+,/, ''), 'base64'));
			this.files.push(game + '.png');
			game_path = game;
		} catch (e) {
			this.issue('composed texture ' + key + ' not written: ' + e.message);
		}

		this.texture_paths.set(key, game_path);
		return game_path;
	}

	/**
	 * Write a texture as PNG into the model folder once; returns its game path without extension.
	 */
	async export_texture(file_data_id) {
		if (typeof file_data_id === 'string')
			return this.export_data_texture(file_data_id);

		if (this.texture_paths.has(file_data_id))
			return this.texture_paths.get(file_data_id);

		let game_path = null;
		try {
			const file_name = listfile.getByID(file_data_id);
			const room = this.name_room();
			let base = slug(file_name ? path.basename(file_name, '.blp') : 'tex_' + file_data_id, room);
			// (a name taken already gets a number; counted up, so a second clash cannot loop for ever)
			const stem = base.slice(0, room - 4);
			for (let n = this.texture_paths.size; [...this.texture_paths.values()].flat().includes(this.model_dir + '/' + base); n++)
				base = stem + '_' + n;

			game_path = this.model_dir + '/' + base;
			const full = path.join(this.root, game_path + '.png');
			await fsp.mkdir(path.dirname(full), { recursive: true });

			const data = await core.view.casc.getFile(file_data_id);
			const blp = new BLPFile(data);
			await blp.saveToPNG(full, 0b1111);
			this.files.push(game_path + '.png');
		} catch (e) {
			this.issue('texture ' + file_data_id + ' not exported: ' + e.message);
			game_path = null;
		}

		this.texture_paths.set(file_data_id, game_path);
		return game_path;
	}

	/**
	 * Pixels of a texture: { w, h, px } (RGBA bytes), or null.
	 */
	async load_pixels(file_data_id) {
		if (typeof file_data_id !== 'number' || !(file_data_id > 0))
			return null;

		this.pixel_cache ??= new Map();
		if (this.pixel_cache.has(file_data_id))
			return this.pixel_cache.get(file_data_id);

		let out = null;
		try {
			const blp = new BLPFile(await core.view.casc.getFile(file_data_id));
			const px = blp.toUInt8Array(0, 0b1111);
			out = { w: blp.width, h: blp.height, px };
		} catch (e) {
			this.issue('texture ' + file_data_id + ' could not be read: ' + e.message);
		}

		this.pixel_cache.set(file_data_id, out);
		return out;
	}

	/**
	 * Write RGBA pixels as a PNG in the model folder; returns the game path without extension.
	 */
	async write_pixels(base, w, h, px) {
		const room = this.name_room();
		let name = slug(base, room);
		const stem = name.slice(0, room - 4);
		for (let n = this.files.length % 1000; this.files.includes(this.model_dir + '/' + name + '.png'); n++)
			name = stem + '_' + n;

		const game_path = this.model_dir + '/' + name;
		const full = path.join(this.root, game_path + '.png');
		await fsp.mkdir(path.dirname(full), { recursive: true });
		const png = new PNGWriter(w, h);
		png.getPixelData().set(px);
		await png.getBuffer().writeToFile(full);
		this.files.push(game_path + '.png');
		return game_path;
	}

	/**
	 * A texture for a sprite that is added to the scene: WoW weighs the colour by the texture's
	 * alpha, the game's additive sprites cannot, so the alpha is multiplied into the colour.
	 * With more ids (multi-texture emitters) the layers are multiplied first: layer k is tiled
	 * `scales[k - 1]` times over the quad, the product times `gain`.
	 */
	async export_sprite_texture(ids, opts = {}) {
		const key = 'sprite:' + ids.join(',') + ':' + JSON.stringify(opts);
		if (this.texture_paths.has(key))
			return this.texture_paths.get(key);

		let game_path = null;
		const layers = [];
		for (const id of ids)
			layers.push(await this.load_pixels(id));

		const first = layers[0];
		if (first && layers.every(l => l !== null)) {
			const w = first.w, h = first.h;
			const out = new Uint8Array(w * h * 4);
			const gain = opts.gain ?? 1;
			const scales = opts.scales ?? [];
			for (let y = 0; y < h; y++) {
				for (let x = 0; x < w; x++) {
					const o = (y * w + x) * 4;
					let r = first.px[o] / 255, g = first.px[o + 1] / 255, b = first.px[o + 2] / 255, a = first.px[o + 3] / 255;
					if (opts.white)
						r = g = b = 1; // a layer that only contributes its alpha
					for (let k = 1; k < layers.length; k++) {
						const l = layers[k];
						const s = scales[k - 1] || 1;
						const lx = Math.floor(((x / w) * s % 1) * l.w) % l.w, ly = Math.floor(((y / h) * s % 1) * l.h) % l.h;
						const lo = (ly * l.w + lx) * 4;
						if (opts.colors === undefined || k < opts.colors) {
							r *= l.px[lo] / 255;
							g *= l.px[lo + 1] / 255;
							b *= l.px[lo + 2] / 255;
						}

						a *= l.px[lo + 3] / 255;
					}

					const m = opts.premultiply === false ? gain : gain * a;
					out[o] = Math.min(255, Math.round(r * m * 255));
					out[o + 1] = Math.min(255, Math.round(g * m * 255));
					out[o + 2] = Math.min(255, Math.round(b * m * 255));
					out[o + 3] = opts.premultiply === false ? Math.round(a * 255) : 255;
				}
			}

			const file_name = listfile.getByID(ids[0]);
			game_path = await this.write_pixels((file_name ? path.basename(file_name, '.blp') : 'tex_' + ids[0]).slice(0, 18) + '_fx' + this.texture_paths.size, w, h, out);
		}

		this.texture_paths.set(key, game_path);
		return game_path;
	}

	/**
	 * Frames of a layer multiplied by a second texture that scrolls over it (what a WoW pixel
	 * shader does in one draw): a loop the game plays as an animated texture.
	 * @param {number} base_id texture of the layer
	 * @param {number} over_id texture that multiplies it
	 * @param {number[]} rel scroll of the second texture relative to the layer, uv per second
	 * @returns {{ maps: string[], fps: number }|null}
	 */
	/**
	 * A .uv2 file (NicJK): "GUV2", version 1, the surface count, then per surface its vertex count and two floats a
	 * vertex, the second UV set (the first where a surface has none). The renderer takes it for the detail level whose
	 * surfaces have these vertex counts: the full one.
	 * @param {object[]} surfaces the GLM's surfaces, in order
	 * @returns {Buffer}
	 */
	uv2_file(surfaces) {
		const total = surfaces.reduce((n, s) => n + s.positions.length / 3, 0);
		const buf = Buffer.alloc(12 + surfaces.length * 4 + total * 8);
		buf.write('GUV2', 0, 'latin1');
		buf.writeInt32LE(1, 4);
		buf.writeInt32LE(surfaces.length, 8);
		let at = 12;
		for (const s of surfaces) {
			const count = s.positions.length / 3;
			const uv = s.uvs2 ?? s.uvs;
			buf.writeInt32LE(count, at); at += 4;
			for (let i = 0; i < count * 2; i++, at += 4)
				buf.writeFloatLE(uv?.[i] ?? 0, at);
		}

		return buf;
	}

	/**
	 * The second UV set of a mesh section as a function of the first: uv2 = m * uv1 + t (least squares).
	 * A game model has one UV set, so a layer drawn with the second set is placed by this.
	 * Returns { m: [a, b, c, d], t: [x, y], error } (error: the largest miss, in UV units) or null.
	 */
	section_uv2_fit(skin, section_index) {
		const m2 = this.src.m2;
		const sub = skin.subMeshes[section_index];
		if (!m2.uv2 || !sub)
			return null;

		const seen = new Set();
		for (let i = 0; i < sub.triangleCount; i++)
			seen.add(skin.indices[skin.triangles[sub.triangleStart + i]]);

		const ids = [...seen];
		const n = ids.length;
		if (n < 3)
			return null;

		// normal equations of [u v 1] -> u2 and -> v2
		let suu = 0, suv = 0, svv = 0, su = 0, sv = 0;
		const r = [[0, 0, 0], [0, 0, 0]];
		for (const id of ids) {
			const u = m2.uv[id * 2], v = m2.uv[id * 2 + 1];
			suu += u * u; suv += u * v; svv += v * v; su += u; sv += v;
			for (let k = 0; k < 2; k++) {
				const w = m2.uv2[id * 2 + k];
				r[k][0] += u * w; r[k][1] += v * w; r[k][2] += w;
			}
		}

		const A = [[suu, suv, su], [suv, svv, sv], [su, sv, n]];
		const det = (m) => m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
		const d = det(A);
		if (Math.abs(d) < 1e-9)
			return null;

		const solve = (rhs) => [0, 1, 2].map(c => det(A.map((row, i) => row.map((x, j) => (j === c ? rhs[i] : x)))) / d);
		const x = solve(r[0]), y = solve(r[1]);
		let error = 0;
		for (const id of ids) {
			const u = m2.uv[id * 2], v = m2.uv[id * 2 + 1];
			error = Math.max(error, Math.abs(x[0] * u + x[1] * v + x[2] - m2.uv2[id * 2]), Math.abs(y[0] * u + y[1] * v + y[2] - m2.uv2[id * 2 + 1]));
		}

		return { m: [x[0], x[1], y[0], y[1]], t: [x[2], y[2]], error };
	}

	/**
	 * An image dimmed by an animated alpha track, as frames of one loop: { maps, fps } or null when the track
	 * does not change. Five brightness levels; frames repeat their files.
	 */
	async bake_alpha_flicker(file_data_id, track) {
		const m2 = this.src.m2;
		const k = track?.timestamps?.findIndex(t => t && t.length > 1) ?? -1;
		if (k < 0)
			return null;

		const times = track.timestamps[k], values = track.values[k].map(v => Math.max(0, Math.min(1, v / 32767)));
		if (Math.max(...values) - Math.min(...values) < 0.05)
			return null;

		let loop = times[times.length - 1];
		if (track.globalSeq !== 0xFFFF && m2.globalLoops?.[track.globalSeq] > 0)
			loop = m2.globalLoops[track.globalSeq];
		else if (m2.animations?.[k]?.duration > 0)
			loop = m2.animations[k].duration;
		if (!(loop > 0))
			return null;

		const sample = (ms) => {
			if (ms <= times[0])
				return values[0];
			for (let i = 1; i < times.length; i++) {
				if (ms <= times[i]) {
					if (track.interpolation === 0)
						return values[i - 1];
					const f = (ms - times[i - 1]) / Math.max(1, times[i] - times[i - 1]);
					return values[i - 1] + (values[i] - values[i - 1]) * f;
				}
			}
			return values[values.length - 1];
		};

		const base = await this.load_pixels(file_data_id);
		if (!base)
			return null;

		// up to 32 frames (an animated stage holds 32), about 30 a second
		const frames = Math.max(2, Math.min(32, Math.round(loop / 1000 * 30)));
		const LEVELS = 5;
		const level_maps = new Map();
		const maps = [];
		for (let fI = 0; fI < frames; fI++) {
			const level = Math.round(sample(loop * fI / frames) * (LEVELS - 1));
			if (!level_maps.has(level)) {
				const out = new Uint8Array(base.px.length);
				const g = level / (LEVELS - 1);
				for (let i = 0; i < base.px.length; i += 4) {
					out[i] = base.px[i] * g; out[i + 1] = base.px[i + 1] * g; out[i + 2] = base.px[i + 2] * g; out[i + 3] = base.px[i + 3];
				}

				const file_name = listfile.getByID(file_data_id);
				level_maps.set(level, await this.write_pixels((file_name ? path.basename(file_name, '.blp') : 'tex_' + file_data_id).slice(0, 14) + '_a' + level, base.w, base.h, out));
			}

			maps.push(level_maps.get(level));
		}

		return { maps, fps: frames / (loop / 1000) };
	}

	/**
	 * An animated brightness (a texture weight, or a colour's alpha) over one loop, as a curve for a layer that
	 * multiplies a stage ("layerModulate", NicJK): a 256 x 1 grey image of the loop that the layer slides along
	 * at the loop's speed, every vertex on the same point of it, so the filtering blends between samples and the
	 * pulse is smooth (an animMap holds 32 frames: a few a second on a loop of several seconds).
	 * @returns {Promise<{ map, speed, mean }|null>} speed in images a second; null when the track does not change
	 */
	async bake_pulse_curve(track) {
		const m2 = this.src.m2;
		const k = track?.timestamps?.findIndex(t => t && t.length > 1) ?? -1;
		if (k < 0)
			return null;

		const times = Array.from(track.timestamps[k]), values = track.values[k].map(v => Math.max(0, Math.min(1, v / 32767)));
		if (Math.max(...values) - Math.min(...values) < 0.05)
			return null;

		let loop = times[times.length - 1];
		if (track.globalSeq !== 0xFFFF && m2.globalLoops?.[track.globalSeq] > 0)
			loop = m2.globalLoops[track.globalSeq];
		else if (m2.animations?.[k]?.duration > 0)
			loop = m2.animations[k].duration;
		if (!(loop > 0))
			return null;

		const sample = (ms) => {
			if (ms <= times[0])
				return values[0];
			for (let i = 1; i < times.length; i++) {
				if (ms <= times[i]) {
					if (track.interpolation === 0)
						return values[i - 1];
					const f = (ms - times[i - 1]) / Math.max(1, times[i] - times[i - 1]);
					return values[i - 1] + (values[i] - values[i - 1]) * f;
				}
			}
			return values[values.length - 1];
		};

		const WIDTH = 256;
		const out = new Uint8Array(WIDTH * 4);
		let mean = 0;
		for (let x = 0; x < WIDTH; x++) {
			// (texel x is sampled at (x + 0.5) / WIDTH of the loop)
			const v = sample(loop * (x + 0.5) / WIDTH);
			mean += v / WIDTH;
			const g = Math.round(255 * v);
			out[x * 4] = g; out[x * 4 + 1] = g; out[x * 4 + 2] = g; out[x * 4 + 3] = 255;
		}

		// one file per curve: same curves share it
		const key = Buffer.from(out).toString('base64');
		this.curve_files ??= new Map();
		if (!this.curve_files.has(key))
			this.curve_files.set(key, await this.write_pixels('pulse_' + this.curve_files.size, WIDTH, 1, out));

		return { map: this.curve_files.get(key), speed: 1000 / loop, mean: Math.max(0.01, mean) };
	}

	async bake_multiplied_layer(base_id, over_id, rel, mode = { rgb: 1, alpha: 'mul' }, fit = null) {
		const base = await this.load_pixels(base_id), over = await this.load_pixels(over_id);
		if (!base || !over)
			return null;

		const speed = Math.max(Math.abs(rel[0]), Math.abs(rel[1]));
		const moving = speed > 1e-4;
		// one full pass of the faster axis, kept between half a second and twenty seconds
		const period = moving ? Math.max(0.5, Math.min(20, 1 / speed)) : 1;
		// about twelve frames a second, within what an animated shader stage holds
		const frames = moving ? Math.max(8, Math.min(32, Math.ceil(period * 12))) : 1;

		// at most 256 pixels a side: eight frames of every layer add up
		const step = Math.max(1, Math.ceil(Math.max(base.w, base.h) / 256));
		const w = Math.floor(base.w / step), h = Math.floor(base.h / step);
		const maps = [];
		for (let f = 0; f < frames; f++) {
			const ou = rel[0] * period * f / frames, ov = rel[1] * period * f / frames;
			const out = new Uint8Array(w * h * 4);
			for (let y = 0; y < h; y++) {
				for (let x = 0; x < w; x++) {
					const bo = ((y * step) * base.w + x * step) * 4;
					let u = x / w, v = y / h;
					if (fit)
						[u, v] = [fit.m[0] * u + fit.m[1] * v + fit.t[0], fit.m[2] * u + fit.m[3] * v + fit.t[1]];

					u = (u + ou) % 1; v = (v + ov) % 1;
					if (u < 0) u += 1;
					if (v < 0) v += 1;
					const oo = (Math.min(over.h - 1, Math.floor(v * over.h)) * over.w + Math.min(over.w - 1, Math.floor(u * over.w))) * 4;
					const o = (y * w + x) * 4;
					const k = mode.rgb / 255;
					out[o] = Math.min(255, base.px[bo] * over.px[oo] * k);
					out[o + 1] = Math.min(255, base.px[bo + 1] * over.px[oo + 1] * k);
					out[o + 2] = Math.min(255, base.px[bo + 2] * over.px[oo + 2] * k);
					const a1 = base.px[bo + 3], a2 = over.px[oo + 3];
					out[o + 3] = Math.min(255, mode.alpha === 'mul2' ? a1 * a2 * 2 / 255 : mode.alpha === 'mul' ? a1 * a2 / 255 : mode.alpha === 'base' ? a1 : mode.alpha === 'over2' ? a2 * 2 : mode.alpha === 'over' ? a2 : 255);
				}
			}

			const file_name = listfile.getByID(base_id);
			maps.push(await this.write_pixels((file_name ? path.basename(file_name, '.blp') : 'tex_' + base_id).slice(0, 14) + '_m' + (this.bake_count = (this.bake_count ?? 0) + 1), w, h, out));
		}

		return { maps, fps: frames / period };
	}

	/**
	 * Average colour ([r, g, b], 0..1) of a texture, weighted by its alpha; null when it cannot be read.
	 */
	async texture_mean(file_data_id) {
		if (typeof file_data_id !== 'number' || !(file_data_id > 0))
			return null;

		this.texture_means ??= new Map();
		if (this.texture_means.has(file_data_id))
			return this.texture_means.get(file_data_id);

		let mean = null;
		try {
			const blp = new BLPFile(await core.view.casc.getFile(file_data_id));
			const px = blp.toUInt8Array(0, 0b1111);
			// per channel: the texture also gives the layer its colour (a red flame over a grey mask)
			const sum = [0, 0, 0];
			for (let i = 0; i < px.length; i += 4) {
				const a = px[i + 3] / 255;
				sum[0] += px[i] * a;
				sum[1] += px[i + 1] * a;
				sum[2] += px[i + 2] * a;
			}

			mean = sum.map(v => v / (px.length / 4) / 255);
		} catch (e) {
			mean = null;
		}

		this.texture_means.set(file_data_id, mean);
		return mean;
	}

	/**
	 * Cut a texture atlas into one PNG per cell; returns the game paths (row by row).
	 */
	async export_texture_cells(file_data_id, rows, cols) {
		const key = file_data_id + ':' + rows + 'x' + cols;
		if (this.texture_paths.has(key))
			return this.texture_paths.get(key);

		let paths = null;
		try {
			const file_name = listfile.getByID(file_data_id);
			const base = slug(file_name ? path.basename(file_name, '.blp') : 'tex_' + file_data_id, this.name_room() - 5);
			const blp = new BLPFile(await core.view.casc.getFile(file_data_id));
			const pixels = blp.toUInt8Array(0, 0b1111);
			const cw = Math.floor(blp.width / cols), ch = Math.floor(blp.height / rows);
			if (cw < 1 || ch < 1)
				throw new Error('atlas cells smaller than a pixel');

			paths = [];
			for (let r = 0; r < rows; r++) {
				for (let c = 0; c < cols; c++) {
					const png = new PNGWriter(cw, ch);
					const out = png.getPixelData();
					for (let y = 0; y < ch; y++) {
						const src = ((r * ch + y) * blp.width + c * cw) * 4;
						out.set(pixels.subarray(src, src + cw * 4), y * cw * 4);
					}

					const game_path = this.model_dir + '/' + base + '_c' + (r * cols + c);
					const full = path.join(this.root, game_path + '.png');
					await fsp.mkdir(path.dirname(full), { recursive: true });
					await png.getBuffer().writeToFile(full);
					this.files.push(game_path + '.png');
					paths.push(game_path);
				}
			}
		} catch (e) {
			this.issue('texture atlas ' + file_data_id + ' not cut into cells: ' + e.message);
			paths = null;
		}

		this.texture_paths.set(key, paths);
		return paths;
	}

	/**
	 * Constant scroll speed (uv per second) of a texture transform, or null.
	 */
	texture_scroll(transform_index) {
		const tt = this.src.m2.textureTransforms?.[transform_index];
		const track = tt?.translation;
		if (!track?.timestamps)
			return null;

		if (tt.rotation?.timestamps?.some(t => t?.length > 1) || tt.scaling?.timestamps?.some(t => t?.length > 1))
			this.issue('texture transform ' + transform_index + ': rotation / scaling animation not converted (scroll only)');

		for (let i = 0; i < track.timestamps.length; i++) {
			const times = track.timestamps[i];
			if (!times || times.length < 2)
				continue;

			const a = track.values[i][0], b = track.values[i][times.length - 1];
			const dt = (times[times.length - 1] - times[0]) / 1000;
			if (dt <= 0)
				continue;

			const u = (b[0] - a[0]) / dt, v = (b[1] - a[1]) / dt;
			if (Math.abs(u) > 1e-5 || Math.abs(v) > 1e-5)
				return [u, v];
		}

		return null;
	}

	/**
	 * Shader for the texture layers of one mesh section. Returns its name.
	 */
	async shader_for(skin, section_index) {
		const m2 = this.src.m2;
		const units = skin.textureUnits.filter(u => u.skinSectionIndex === section_index);
		if (units.length === 0) {
			this.issue('mesh section ' + section_index + ' has no texture unit: drawn with the default shader');
			return '[nomaterial]';
		}

		// average of a track's keys (first sequence that has any): the game shader holds one value
		const track_mean = (track, fallback) => {
			for (const values of track?.values ?? []) {
				if (!values || values.length === 0)
					continue;

				if (typeof values[0] === 'number')
					return values.reduce((a, b) => a + b, 0) / values.length;

				const out = [0, 0, 0];
				for (const v of values) {
					for (let k = 0; k < 3; k++)
						out[k] += v[k] / values.length;
				}

				return out;
			}

			return fallback;
		};

		const stages = [];
		let two_sided = false;
		for (const unit of units) {
			const material = m2.materials?.[unit.materialIndex] ?? { flags: 0, blendingMode: 0 };

			// the section's colour animation tints its textures; its alpha and the texture weight fade them
			const color_entry = unit.colorIndex !== 0xFFFF ? m2.colors?.[unit.colorIndex] : undefined;
			const tint = color_entry ? track_mean(color_entry.color, [1, 1, 1]) : [1, 1, 1];
			let opacity = color_entry ? Math.max(0, Math.min(1, track_mean(color_entry.alpha, 32767) / 32767)) : 1;
			if ((color_entry?.color?.values ?? []).some(v => v?.length > 1) || (color_entry?.alpha?.values ?? []).some(v => v?.length > 1))
				this.issue('mesh section ' + section_index + ': its colour is animated in WoW; the average is used');
			two_sided = two_sided || (material.flags & 0x4) !== 0;

			// several textures in one draw are combined by a WoW pixel shader; the game's
			// stages cannot do that, so the base texture is kept and a reflection layer is added on top
			const count = Math.max(1, unit.textureCount);

			for (let t = 0; t < count; t++) {
				const tex_index = m2.textureCombos[unit.textureComboIndex + t];
				const file_data_id = this.resolve_texture(tex_index);
				if (!(file_data_id > 0) && typeof file_data_id !== 'string') {
					this.issue((this.src.prefix || '') + 'mesh section ' + section_index + ': texture slot ' + tex_index + ' (type ' + m2.textureTypes[tex_index] + ') has no file');
					continue;
				}

				const map = await this.export_texture(file_data_id);
				if (map === null)
					continue;

				const transform = m2.textureTransformsLookup?.[unit.textureTransformComboIndex + t];
				const scroll = transform !== undefined && transform !== 0xFFFF && transform >= 0 ? this.texture_scroll(transform) : null;
				const uv_set = m2.textureCoordCombos?.[unit.textureCoordComboIndex + t];
				if (uv_set === 1)
					this.issue('mesh section ' + section_index + ': a layer uses the second UV set; the game has one UV set, the first is used');

				const env = uv_set === 0xFFFF || uv_set === -1;
				if (t > 0 && !env) {
					// WoW multiplies the layer before it by this texture (usually a scrolling noise that
					// makes a glow flicker). The game cannot multiply two textures inside one added layer,
					// so the layer is dimmed by the texture's average brightness instead.
					const last = stages[stages.length - 1];
					const rel = scroll ? [scroll[0] - (last?.scroll?.[0] ?? 0), scroll[1] - (last?.scroll?.[1] ?? 0)] : [-(last?.scroll?.[0] ?? 0), -(last?.scroll?.[1] ?? 0)];
					// how the model viewer's pixel shader of this draw combines the two textures
					const ps = ShaderMapper.getPixelShader(count, unit.shaderID);
					const modes = {
						Combiners_Mod_Mod2x: { rgb: 2, alpha: 'mul2' }, Combiners_Mod_Mod: { rgb: 1, alpha: 'mul' }, Combiners_Mod_Mod2xNA: { rgb: 2, alpha: 'base' },
						Combiners_Opaque_Mod2x: { rgb: 2, alpha: 'over2' }, Combiners_Opaque_Mod: { rgb: 1, alpha: 'over' }, Combiners_Opaque_Mod2xNA: { rgb: 2, alpha: 'one' },
						Combiners_Opaque_Opaque: { rgb: 1, alpha: 'one' }
					};
					const mode = modes[ps];
					// WoW gives this texture the mesh's second UV set when the draw's vertex shader says so
					let fit = null;
					if (ShaderMapper.getVertexShader(count, unit.shaderID) === 'Diffuse_T1_T2' && t === 1) {
						fit = this.section_uv2_fit(skin, section_index);
						if (fit === null)
							this.issue('mesh section ' + section_index + ': texture ' + path.posix.basename(map) + ' uses the second UV set, which could not be related to the first; the first is used');
						else if (fit.error > 0.02)
							this.issue('mesh section ' + section_index + ': texture ' + path.posix.basename(map) + ' uses the second UV set; placed from the first with an error of up to ' + fit.error.toFixed(3) + ' of the texture');
						if (fit && Math.abs(fit.m[0] - 1) + Math.abs(fit.m[1]) + Math.abs(fit.m[2]) + Math.abs(fit.m[3] - 1) + Math.abs(fit.t[0]) + Math.abs(fit.t[1]) < 1e-4)
							fit = null; // the two sets are the same
					}

					const baked = mode && last && last.blend >= 2 && typeof last.id === 'number' && !last.frames ? await this.bake_multiplied_layer(last.id, file_data_id, rel, mode, fit) : null;

					// the same two textures as a live pair for a renderer with "layerModulate" (the .mtr file):
					// each keeps its own scroll, nothing is baked
					if (mode && last && !last.layer && last.blend >= 2 && (ps === 'Combiners_Mod_Mod2x' || ps === 'Combiners_Mod_Mod'))
					{
						// (its second UV set comes with the model, in the .uv2 file)
						last.layer = { map, scroll, x2: ps === 'Combiners_Mod_Mod2x', fit: null };
						if (ShaderMapper.getVertexShader(count, unit.shaderID) === 'Diffuse_T1_T2')
							this.needs_uv2 = true;
					}

					if (baked) {
						// the product of the two textures, as a loop of frames
						last.frames = baked.maps;
						last.fps = baked.fps;
						if (baked.maps.length > 1)
							this.issue('mesh section ' + section_index + ': texture ' + path.posix.basename(map) + ' is multiplied in by a WoW pixel shader (shader id ' + unit.shaderID + '); baked as a loop of ' + baked.maps.length + ' frames (' + (baked.maps.length / baked.fps).toFixed(1) + ' s)');
					} else if (last && last.blend >= 3 && (await this.texture_mean(file_data_id)) !== null) {
						const mean = await this.texture_mean(file_data_id);
						last.dim = (last.dim ?? [1, 1, 1]).map((v, k) => v * mean[k]);
						this.issue('mesh section ' + section_index + ': texture ' + path.posix.basename(map) + ' is multiplied in by a WoW pixel shader (shader id ' + unit.shaderID + '); the layer is tinted by its average colour instead, its movement is lost');
					} else {
						this.issue('mesh section ' + section_index + ': texture ' + path.posix.basename(map) + ' is mixed in by a WoW pixel shader (shader id ' + unit.shaderID + '); not converted');
					}

					continue;
				}

				// only the first stage of a surface may be opaque
				let blend = material.blendingMode;
				if (stages.length > 0 && blend < 2)
					blend = 2;

				if (t > 0) {
					// reflection: a faint added layer
					stages.push({ map, blend: 4, unlit: true, scroll, env: true, alpha: 0.35 });
					continue;
				}

				const weight_index = m2.transparencyLookup?.[unit.textureWeightComboIndex + t];
				const weight_track = weight_index !== undefined && weight_index !== 0xFFFF ? m2.textureWeights?.[weight_index] : undefined;
				const weight = weight_track ? Math.max(0, Math.min(1, track_mean(weight_track, 32767) / 32767)) : 1;

				const stage = { map, id: file_data_id, blend, unlit: (material.flags & 0x1) !== 0, scroll, env, tint, opacity: opacity * weight };
				stages.push(stage);

				// an added layer whose texture weight pulses on its own loop: the original game gets the average,
				// a renderer with "layerModulate" (the .mtr file) multiplies the stage by the pulse itself
				if (t === 0 && blend >= 3 && weight_track) {
					const pulse = await this.bake_pulse_curve(weight_track);
					if (pulse) {
						stage.pulse = pulse;
						this.issue('mesh section ' + section_index + ': its texture weight pulses in WoW (' + (1 / pulse.speed).toFixed(2) + ' s); the .mtr plays it, the .shader uses the average');
					}
				}

				// an added layer whose colour alpha is animated (a flicker): the image dimmed by it, as a loop of frames
				if (t === 0 && blend >= 3 && !scroll && typeof file_data_id === 'number' && color_entry) {
					const flicker = await this.bake_alpha_flicker(file_data_id, color_entry.alpha);
					if (flicker) {
						stage.frames = flicker.maps;
						stage.fps = flicker.fps;
						stage.opacity = weight;
						// the .mtr: the image itself, multiplied by the smooth curve of the alpha
						stage.flicker = await this.bake_pulse_curve(color_entry.alpha);
						this.issue('mesh section ' + section_index + ': its alpha flickers in WoW; baked as a loop of ' + flicker.maps.length + ' frames (' + (flicker.maps.length / flicker.fps).toFixed(2) + ' s) for the .shader, a smooth curve for the .mtr');
					}
				}
			}
		}

		if (stages.length === 0)
			return '[nomaterial]';

		const key = JSON.stringify([stages, two_sided]);
		let name = this.shader_keys.get(key);
		if (name === undefined) {
			const base = path.posix.basename(stages[0].map).slice(0, this.name_room() - 4);
			name = this.model_dir + '/' + base + '_s' + this.shader_keys.size;
			this.shader_keys.set(key, name);
			this.shaders.push({ name, stages, two_sided });
		}

		return name;
	}

	shader_text(native = false) {
		const out = ['// ' + this.name + ' - made by wow.export from a World of Warcraft model', ''];
		if (native)
			out.push('// read in place of the .shader file by renderers that know material files; "layerModulate" needs NicJK', '');

		const blend_func = ['', '', 'GL_SRC_ALPHA GL_ONE_MINUS_SRC_ALPHA', 'GL_ONE GL_ONE', 'GL_SRC_ALPHA GL_ONE', 'GL_DST_COLOR GL_ZERO', 'GL_DST_COLOR GL_SRC_COLOR', 'GL_ONE GL_ONE_MINUS_SRC_ALPHA'];
		for (const sh of this.shaders) {
			out.push(sh.name, '{');
			if (sh.two_sided)
				out.push('\tcull disable');

			for (const st of sh.stages) {
				if (native && st.layer) {
					// WoW's two-texture pixel shader: colour x texture x texture (x 2), alpha likewise, one blend
					const rgb = (st.tint ?? [1, 1, 1]).map(c => Math.max(0, Math.min(1, c)));
					const opacity = Math.max(0, Math.min(1, st.opacity ?? 1));
					out.push('\t{', '\t\tmap ' + st.map, '\t\tblendFunc ' + blend_func[st.blend]);
					if (!st.unlit && st.blend === 2)
						out.push('\t\trgbGen lightingDiffuse');
					else
						out.push(rgb.every(c => c > 0.99) ? '\t\trgbGen identity' : '\t\trgbGen const ( ' + rgb.map(c => c.toFixed(3)).join(' ') + ' )');

					if (opacity < 0.995)
						out.push('\t\talphaGen const ' + opacity.toFixed(3));

					if (st.scroll)
						out.push('\t\ttcMod scroll ' + st.scroll[0].toFixed(4) + ' ' + st.scroll[1].toFixed(4));

					out.push('\t}', '\t{', '\t\tmap ' + st.layer.map, '\t\tblendFunc ' + blend_func[st.blend], '\t\trgbGen identity', '\t\tlayerModulate' + (st.layer.x2 ? ' 2x' : ''));
					// (the mesh's second UV set, from its first)
					if (st.layer.fit)
						out.push('\t\ttcMod transform ' + [st.layer.fit.m[0], st.layer.fit.m[2], st.layer.fit.m[1], st.layer.fit.m[3], st.layer.fit.t[0], st.layer.fit.t[1]].map(v => v.toFixed(5)).join(' '));

					if (st.layer.scroll)
						out.push('\t\ttcMod scroll ' + st.layer.scroll[0].toFixed(4) + ' ' + st.layer.scroll[1].toFixed(4));

					out.push('\t}');
					continue;
				}

				// (the .mtr draws a flickering image whole and multiplies it by the flicker's curve, below)
				if (native && st.flicker)
					out.push('\t{', '\t\tmap ' + st.map);
				else if (st.frames?.length > 1)
					out.push('\t{', '\t\tanimMap ' + st.fps.toFixed(3) + ' ' + st.frames.join(' '));
				else
					out.push('\t{', '\t\tmap ' + (st.frames?.[0] ?? st.map));
				switch (st.blend) {
					case 1: out.push('\t\talphaFunc GE128', '\t\tdepthWrite'); break;
					case 2: out.push('\t\tblendFunc GL_SRC_ALPHA GL_ONE_MINUS_SRC_ALPHA'); break;
					case 3: out.push('\t\tblendFunc GL_ONE GL_ONE'); break;
					case 4: out.push('\t\tblendFunc GL_SRC_ALPHA GL_ONE'); break;
					case 5: out.push('\t\tblendFunc GL_DST_COLOR GL_ZERO'); break;
					case 6: out.push('\t\tblendFunc GL_DST_COLOR GL_SRC_COLOR'); break;
					case 7: out.push('\t\tblendFunc GL_ONE GL_ONE_MINUS_SRC_ALPHA'); break;
				}

				// light added to the scene is not lit itself
				// one constant colour for layers of light: tint x (fade, for added light) x dimming
				const added = st.blend >= 3;
				// (with the pulse played as a layer, its average is not in the fade)
				const fade = added ? Math.min(1, (st.opacity ?? 1) / (native && st.pulse ? st.pulse.mean : 1)) : 1;
				const dim = st.dim ?? [1, 1, 1];
				const rgb = (st.tint ?? [1, 1, 1]).map((c, i) => Math.max(0, Math.min(1, c * fade * dim[i])));
				const plain = rgb.every(c => c > 0.99);
				if ((added || st.unlit) && !plain)
					out.push('\t\trgbGen const ( ' + rgb.map(c => c.toFixed(3)).join(' ') + ' )');
				else if (st.unlit || added)
					out.push('\t\trgbGen identity');
				else
					out.push('\t\trgbGen ' + (this.kind === 'static' ? 'vertex' : 'lightingDiffuse'));

				if (st.alpha !== undefined)
					out.push('\t\talphaGen const ' + st.alpha);

				if (st.env)
					out.push('\t\ttcGen environment');

				if (st.scroll)
					out.push('\t\ttcMod scroll ' + st.scroll[0].toFixed(4) + ' ' + st.scroll[1].toFixed(4));

				// (bloom is optional: it swells thin glowing lines into blobs, away from how WoW draws them)
				if (core.view.config.jaEffectsBloom === true && st.blend >= 3 && st.blend !== 5 && st.blend !== 6 && st.alpha === undefined)
					out.push('\t\tglow');

				out.push('\t}');

				// the texture weight's pulse and the colour's flicker multiply the stage, each on its own loop: a layer
				// on one point of its curve, sliding along it (smooth, as WoW plays them)
				const blend_line = { 3: 'GL_ONE GL_ONE', 4: 'GL_SRC_ALPHA GL_ONE', 7: 'GL_ONE GL_ONE_MINUS_SRC_ALPHA' }[st.blend] ?? blend_func[st.blend];
				for (const curve of native ? [st.pulse, st.flicker] : []) {
					if (curve)
						out.push('\t{', '\t\tmap ' + curve.map, '\t\tblendFunc ' + blend_line, '\t\trgbGen identity', '\t\ttcGen vector ( 0 0 0 ) ( 0 0 0 )',
							'\t\ttcMod scroll ' + curve.speed.toFixed(5) + ' 0', '\t\tlayerModulate', '\t}');
				}
			}

			out.push('}', '');
		}

		return out.join('\n');
	}

	/**
	 * Collect the visible mesh sections in game space.
	 */
	async gather_meshes(skin) {
		const src = this.src;
		const m2 = src.m2;
		const axes = this.axes, scale = this.scale;
		const count = m2.vertices.length / 3;
		const off = src.offset ?? [0, 0, 0]; // where an attached model sits, in the loader's space
		const bone_indices = src.boneIndices ?? m2.boneIndices;

		const positions = new Float32Array(count * 3);
		const normals = new Float32Array(count * 3);
		for (let i = 0; i < count; i++) {
			const p = mul_axes(axes, m2.vertices[i * 3] + off[0], m2.vertices[i * 3 + 1] + off[1], m2.vertices[i * 3 + 2] + off[2]);
			const n = mul_axes(axes, m2.normals[i * 3], m2.normals[i * 3 + 1], m2.normals[i * 3 + 2]);
			const len = Math.hypot(n[0], n[1], n[2]) || 1;
			for (let k = 0; k < 3; k++) {
				positions[i * 3 + k] = p[k] * scale;
				normals[i * 3 + k] = n[k] / len;
			}
		}

		// a rigid export is written in the pose of its first animation frame
		if (this.pose && src === this.main_src) {
			const pose = this.pose;
			const posed = new Float32Array(count * 3), posed_n = new Float32Array(count * 3);
			for (let i = 0; i < count; i++) {
				let total = 0;
				for (let k = 0; k < 4; k++) {
					const w = m2.boneWeights[i * 4 + k] / 255;
					const b = bone_indices[i * 4 + k];
					if (w <= 0 || b * 12 + 12 > pose.length)
						continue;

					const m = pose.subarray(b * 12, b * 12 + 12);
					const x = positions[i * 3], y = positions[i * 3 + 1], z = positions[i * 3 + 2];
					const nx = normals[i * 3], ny = normals[i * 3 + 1], nz = normals[i * 3 + 2];
					for (let r = 0; r < 3; r++) {
						posed[i * 3 + r] += w * (m[r * 4] * x + m[r * 4 + 1] * y + m[r * 4 + 2] * z + m[r * 4 + 3]);
						posed_n[i * 3 + r] += w * (m[r * 4] * nx + m[r * 4 + 1] * ny + m[r * 4 + 2] * nz);
					}

					total += w;
				}

				if (total > 0) {
					const len = Math.hypot(posed_n[i * 3], posed_n[i * 3 + 1], posed_n[i * 3 + 2]) || 1;
					for (let r = 0; r < 3; r++) {
						positions[i * 3 + r] = posed[i * 3 + r] / total;
						normals[i * 3 + r] = posed_n[i * 3 + r] / len;
					}
				}
			}
		}

		// the game draws the side of a triangle that turns clockwise; find out how the model is wound
		let agreement = 0;
		const tri_count = skin.triangles.length / 3;
		for (let t = 0; t < tri_count; t++) {
			const a = skin.indices[skin.triangles[t * 3]], b = skin.indices[skin.triangles[t * 3 + 1]], c = skin.indices[skin.triangles[t * 3 + 2]];
			const ux = positions[b * 3] - positions[a * 3], uy = positions[b * 3 + 1] - positions[a * 3 + 1], uz = positions[b * 3 + 2] - positions[a * 3 + 2];
			const vx = positions[c * 3] - positions[a * 3], vy = positions[c * 3 + 1] - positions[a * 3 + 1], vz = positions[c * 3 + 2] - positions[a * 3 + 2];
			const nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
			agreement += Math.sign(nx * normals[a * 3] + ny * normals[a * 3 + 1] + nz * normals[a * 3 + 2]);
		}

		const flip = agreement > 0;
		this.winding = { agreement, triangles: tri_count, flipped: flip };

		const meshes = [];
		const used_names = new Set();
		for (let mI = 0; mI < skin.subMeshes.length; mI++) {
			const helmet_off = !!src.helmetHidden?.has(mI);
			if (src.geosetMask && !src.geosetMask[mI]?.checked && !helmet_off)
				continue;

			if (src.visible && !src.visible(mI))
				continue;

			const sub = skin.subMeshes[mI];
			if (sub.triangleCount === 0)
				continue;

			// section-local vertices
			const remap = new Map();
			const indices = new Uint32Array(sub.triangleCount);
			for (let i = 0; i < sub.triangleCount; i++) {
				const v = skin.indices[skin.triangles[sub.triangleStart + i]];
				let r = remap.get(v);
				if (r === undefined) {
					r = remap.size;
					remap.set(v, r);
				}

				indices[i] = r;
			}

			if (flip) {
				for (let i = 0; i + 2 < indices.length; i += 3) {
					const tmp = indices[i + 1];
					indices[i + 1] = indices[i + 2];
					indices[i + 2] = tmp;
				}
			}

			const n = remap.size;
			const mesh = {
				positions: new Float32Array(n * 3),
				normals: new Float32Array(n * 3),
				uvs: new Float32Array(n * 2),
				boneIndices: new Uint16Array(n * 4),
				boneWeights: new Float32Array(n * 4),
				indices
			};

			for (const [src, dst] of remap) {
				for (let k = 0; k < 3; k++) {
					mesh.positions[dst * 3 + k] = positions[src * 3 + k];
					mesh.normals[dst * 3 + k] = normals[src * 3 + k];
				}

				mesh.uvs[dst * 2] = m2.uv[src * 2];
				mesh.uvs[dst * 2 + 1] = m2.uv[src * 2 + 1];
				if (m2.uv2) {
					mesh.uvs2 ??= new Float32Array(mesh.uvs.length);
					mesh.uvs2[dst * 2] = m2.uv2[src * 2];
					mesh.uvs2[dst * 2 + 1] = m2.uv2[src * 2 + 1];
				}
				if (this.src.rigidBone !== undefined) {
					// an attached model moves with one bone of the character
					mesh.boneIndices[dst * 4] = this.src.rigidBone + this.bone_offset;
					mesh.boneWeights[dst * 4] = 1;
					continue;
				}

				for (let k = 0; k < 4; k++) {
					// +1: bone 0 of the exported skeleton is the added root
					mesh.boneIndices[dst * 4 + k] = bone_indices[src * 4 + k] + this.bone_offset;
					mesh.boneWeights[dst * 4 + k] = m2.boneWeights[src * 4 + k] / 255;
				}
			}

			const shader = await this.shader_for(skin, mI);
			let base = slug((this.src.prefix || '') + GeosetMapper.getGeosetName(mI, sub.submeshID), 40);
			for (let k = 0, stem = base.slice(0, 36); used_names.has(base); k++)
				base = stem + '_' + mI + (k ? '_' + k : '');

			used_names.add(base);
			meshes.push({ name: base, shader, mesh, section: mI, helmetOff: helmet_off || undefined });
		}

		return meshes;
	}

	/**
	 * Bones and animations live in the M2 itself or in separate skeleton files
	 * (a child skeleton holds the animations that differ from its parent's).
	 */
	async resolve_skeleton() {
		const m2 = this.m2;
		this.skel = m2;
		this.child_skel = null;

		if (m2.skeletonFileID) {
			const skel = new SKELLoader(await core.view.casc.getFile(m2.skeletonFileID));
			await skel.load();
			this.skel = skel;

			if (skel.parent_skel_file_id > 0) {
				const parent = new SKELLoader(await core.view.casc.getFile(skel.parent_skel_file_id));
				await parent.load();
				this.skel = parent;
				this.child_skel = skel;
			}
		}
	}

	/**
	 * Skeleton in game space: an added root bone followed by the model's bones.
	 */
	build_bones() {
		const m2 = this.skel;
		const bones = [{ name: 'model_root', parent: -1, basePose: [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0] }];
		const names = new Set(['model_root']);

		for (let i = 0; i < m2.bones.length; i++) {
			const b = m2.bones[i];
			let name = BoneMapper.get_bone_name(b.boneID, i, b.boneNameCRC);
			if (names.has(name))
				name = name + '_' + i;

			names.add(name);
			const p = mul_axes(this.axes, b.pivot[0], b.pivot[1], b.pivot[2]);
			bones.push({
				name,
				parent: b.parentBone >= 0 && b.parentBone < m2.bones.length ? b.parentBone + 1 : 0,
				basePose: [1, 0, 0, p[0] * this.scale, 0, 1, 0, p[1] * this.scale, 0, 0, 1, p[2] * this.scale]
			});
		}

		return bones;
	}

	/**
	 * The matrix (3x4, game space) that takes the parent's frame to a bone's frame at a time.
	 */
	bone_local(bone_index, anim_index, time_ms, out, o, source) {
		const b = this.skel.bones[bone_index];
		const a = (source ?? this.skel).bones[bone_index] ?? b; // where the keys are
		const gl = (source ?? this.skel).globalLoops ?? this.m2.globalLoops ?? [];
		const wrap = this.seq_wrap ?? 0;
		const t = sample_track(a.translation, anim_index, time_ms, gl, false, wrap);
		const q = sample_track(a.rotation, anim_index, time_ms, gl, true, wrap);
		const s = sample_track(a.scale, anim_index, time_ms, gl, false, wrap);

		if (s && (Math.abs(s[0] - 1) > 0.02 || Math.abs(s[1] - 1) > 0.02 || Math.abs(s[2] - 1) > 0.02))
			this.scaled_bones.add(bone_index);

		if (b.flags & 0x78)
			this.billboard_bones.add(bone_index);

		// T(pivot) T(t) R(q) T(-pivot), in the loader's space
		const r = q ? quat_to_mat3(q) : [1, 0, 0, 0, 1, 0, 0, 0, 1];
		const p = b.pivot;
		const tx = p[0] + (t ? t[0] : 0) - (r[0] * p[0] + r[1] * p[1] + r[2] * p[2]);
		const ty = p[1] + (t ? t[1] : 0) - (r[3] * p[0] + r[4] * p[1] + r[5] * p[2]);
		const tz = p[2] + (t ? t[2] : 0) - (r[6] * p[0] + r[7] * p[1] + r[8] * p[2]);

		// into game space: C R C^T and scale * C t
		const c = this.axes;
		const cr = new Array(9);
		for (let i = 0; i < 3; i++) {
			for (let j = 0; j < 3; j++)
				cr[i * 3 + j] = c[i * 3] * r[j] + c[i * 3 + 1] * r[3 + j] + c[i * 3 + 2] * r[6 + j];
		}

		for (let i = 0; i < 3; i++) {
			for (let j = 0; j < 3; j++)
				out[o + i * 4 + j] = cr[i * 3] * c[j * 3] + cr[i * 3 + 1] * c[j * 3 + 1] + cr[i * 3 + 2] * c[j * 3 + 2];
		}

		const ct = mul_axes(c, tx, ty, tz);
		out[o + 3] = ct[0] * this.scale;
		out[o + 7] = ct[1] * this.scale;
		out[o + 11] = ct[2] * this.scale;
	}

	/**
	 * Where every bone stands at the start of the model's first animation, as 3x4 matrices in game
	 * space that move rest-pose points there. A rigid export (a weapon) is written in this pose: it
	 * is what a viewer shows, and emitters point where their bones point in it.
	 */
	build_pose() {
		const bones = this.skel.bones ?? [];
		const anims = this.skel.animations ?? [];
		if (bones.length === 0 || anims.length === 0)
			return null;

		let anim = anims.findIndex(a => a.id === 0 && a.variationIndex === 0);
		if (anim === -1)
			anim = 0;

		const local = new Float32Array(bones.length * 12);
		for (let b = 0; b < bones.length; b++)
			this.bone_local(b, anim, 0, local, b * 12);

		const world = new Float32Array(bones.length * 12);
		const done = new Uint8Array(bones.length);
		const solve = (b) => {
			if (done[b])
				return;

			const parent = bones[b].parentBone;
			const l = local.subarray(b * 12, b * 12 + 12);
			if (parent >= 0 && parent < bones.length && parent !== b) {
				solve(parent);
				const p = world.subarray(parent * 12, parent * 12 + 12);
				for (let r = 0; r < 3; r++) {
					for (let c = 0; c < 3; c++)
						world[b * 12 + r * 4 + c] = p[r * 4] * l[c] + p[r * 4 + 1] * l[4 + c] + p[r * 4 + 2] * l[8 + c];

					world[b * 12 + r * 4 + 3] = p[r * 4] * l[3] + p[r * 4 + 1] * l[7] + p[r * 4 + 2] * l[11] + p[r * 4 + 3];
				}
			} else {
				world.set(l, b * 12);
			}

			done[b] = 1;
		};

		for (let b = 0; b < bones.length; b++)
			solve(b);

		// nothing moves: no pose needed
		let moved = false;
		for (let b = 0; b < bones.length && !moved; b++) {
			const m = world.subarray(b * 12, b * 12 + 12);
			moved = Math.abs(m[0] - 1) > 1e-4 || Math.abs(m[5] - 1) > 1e-4 || Math.abs(m[10] - 1) > 1e-4 || Math.abs(m[3]) > 1e-3 || Math.abs(m[7]) > 1e-3 || Math.abs(m[11]) > 1e-3;
		}

		return moved ? world : null;
	}

	/**
	 * A mesh section whose vertices all hang on one billboard bone (bone flag 0x8): its centre (the bone's pivot,
	 * game units), its corners as offsets on the screen (left, up; game units) with uvs, its triangles and the
	 * bone's scale track. Null for any other section.
	 */
	billboard_of(m) {
		const m2 = this.src.m2;
		const mesh = m.mesh;
		const n = mesh.positions.length / 3;
		if (n === 0 || !mesh.boneIndices)
			return null;

		// every vertex on one billboard bone (each quad of the section may have its own)
		const bone_of = new Int32Array(n);
		for (let i = 0; i < n; i++) {
			let best = -1, best_w = 0;
			for (let k = 0; k < 4; k++) {
				const w = mesh.boneWeights[i * 4 + k];
				if (w > best_w) {
					best_w = w;
					best = mesh.boneIndices[i * 4 + k] - this.bone_offset;
				}
			}

			if (best < 0 || best_w < 0.99 || (m2.bones[best]?.flags & 0x8) === 0)
				return null;

			bone_of[i] = best;
		}

		const axes = this.axes, scale = this.scale;
		const inv = (g) => [axes[0] * g[0] + axes[3] * g[1] + axes[6] * g[2], axes[1] * g[0] + axes[4] * g[1] + axes[7] * g[2], axes[2] * g[0] + axes[5] * g[1] + axes[8] * g[2]];
		const first_track = (t) => {
			const k = t?.timestamps?.findIndex(a => a && a.length > 0) ?? -1;
			return k < 0 ? null : { gs: t.globalSeq === 0xFFFF ? -1 : t.globalSeq, interp: t.interpolation ?? 1, times: Array.from(t.timestamps[k]), values: t.values[k] };
		};

		const out = [];
		for (const bone of [...new Set(bone_of)]) {
			const b = m2.bones[bone];
			// the pivot in game units, and the corners back in the loader's space around it
			const c = mul_axes(axes, b.pivot[0], b.pivot[1], b.pivot[2]).map(v => v * scale);
			c[2] += this.weapon_shift ?? 0;
			const remap = new Map(), verts = [];
			for (let i = 0; i < n; i++) {
				if (bone_of[i] !== bone)
					continue;

				const d = inv([mesh.positions[i * 3] - c[0], mesh.positions[i * 3 + 1] - c[1], mesh.positions[i * 3 + 2] + (this.weapon_shift ?? 0) - c[2]]);
				remap.set(i, verts.length);
				// WoW: the bone's local y is screen up, its local z screen left (in the loader's space)
				verts.push([d[2], d[1], mesh.uvs[i * 2], mesh.uvs[i * 2 + 1]]);
			}

			const indices = [];
			for (let t = 0; t + 2 < mesh.indices.length; t += 3) {
				const a = remap.get(mesh.indices[t]), bb = remap.get(mesh.indices[t + 1]), cc = remap.get(mesh.indices[t + 2]);
				if (a !== undefined && bb !== undefined && cc !== undefined)
					indices.push(a, bb, cc);
			}

			// its uniform scale, and its spin in the plane of the screen (rotation about its local x, in degrees, unwrapped)
			const st = first_track(b.scale);
			const scale_track = st ? { ...st, values: st.values.map(v => +v[0]) } : null;
			const rt = first_track(b.rotation);
			let spin_track = null;
			if (rt) {
				let last = null;
				const angles = rt.values.map(q => {
					let a = 2 * Math.atan2(q[0], q[3]) * 180 / Math.PI;
					if (last !== null) {
						while (a - last > 180) a -= 360;
						while (a - last < -180) a += 360;
					}
					return (last = a);
				});
				if (angles.some(a => Math.abs(a - angles[0]) > 0.01))
					spin_track = { ...rt, values: angles };
			}

			out.push({ shader: m.shader, center: c, verts, indices, scale: scale_track, spin: spin_track, bone, section: m.section });
		}

		return out;
	}

	/**
	 * Place and axes of an emitter in the game model: { pos: [3] game units, axes: [x, y, z] }.
	 * @param {number[]} position emitter position, WoW axes (yards)
	 * @param {number} bone
	 */
	emitter_frame(position, bone) {
		const to_game = (v) => mul_axes(this.axes, v[0], v[2], -v[1]);
		let pos = to_game(position).map(v => v * this.scale);
		let axes = [to_game([1, 0, 0]), to_game([0, 1, 0]), to_game([0, 0, 1])];
		const pose = this.src === this.main_src ? this.pose : null;
		if (pose && bone >= 0 && bone * 12 + 12 <= pose.length) {
			const m = pose.subarray(bone * 12, bone * 12 + 12);
			const rot = (v) => [m[0] * v[0] + m[1] * v[1] + m[2] * v[2], m[4] * v[0] + m[5] * v[1] + m[6] * v[2], m[8] * v[0] + m[9] * v[1] + m[10] * v[2]];
			const r = rot(pos);
			pos = [r[0] + m[3], r[1] + m[7], r[2] + m[11]];
			axes = axes.map(rot);
		}

		if (this.kind === 'weapon' && this.src === this.main_src)
			pos[2] += this.weapon_shift;

		return { pos, axes };
	}

	/**
	 * Where a ribbon emitter is through the weapon's loop: { loop, step (ms), samples: [x, y, z, ux, uy, uz][] }
	 * in game model units, its up axis (WoW +z of its bone) as a direction. One sample when it does not move.
	 * @param {number[]} position emitter position, WoW axes (yards)
	 * @param {number} bone
	 */
	ribbon_path(position, bone) {
		const still = () => {
			const fr = this.emitter_frame(position, bone);
			return { loop: 0, step: 0, samples: [[...fr.pos, ...fr.axes[2]]] };
		};

		const clock = this.ribbon_clock;
		const bones = this.skel?.bones ?? [];
		if (!clock || this.src !== this.main_src || !(bone >= 0 && bone < bones.length))
			return still();

		// the chain from the bone up to the root
		const chain = [];
		for (let b = bone, guard = 0; b >= 0 && b < bones.length && guard < 256; b = bones[b].parentBone, guard++)
			chain.unshift(b);

		const to_game = (v) => mul_axes(this.axes, v[0], v[2], -v[1]);
		const p0 = to_game(position).map(v => v * this.scale);
		const up0 = to_game([0, 0, 1]);
		// (10 ms steps, at most 2000 samples: a model whose loop is a very long global sequence, an instance portal's,
		// takes longer steps instead of sampling for ever)
		const STEP = Math.max(10, Math.ceil(clock.total_ms / 2000));
		const count = Math.max(1, Math.min(2000, Math.round(clock.total_ms / STEP)));
		const local = new Float32Array(12);
		const samples = [];
		this.seq_wrap = clock.seq_ms;
		for (let i = 0; i < count; i++) {
			let w = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0];
			for (const b of chain) {
				this.bone_local(b, clock.anim, i * STEP, local, 0);
				const n = new Array(12);
				for (let r = 0; r < 3; r++) {
					for (let c = 0; c < 3; c++)
						n[r * 4 + c] = w[r * 4] * local[c] + w[r * 4 + 1] * local[4 + c] + w[r * 4 + 2] * local[8 + c];
					n[r * 4 + 3] = w[r * 4] * local[3] + w[r * 4 + 1] * local[7] + w[r * 4 + 2] * local[11] + w[r * 4 + 3];
				}
				w = n;
			}

			const pos = [0, 1, 2].map(r => w[r * 4] * p0[0] + w[r * 4 + 1] * p0[1] + w[r * 4 + 2] * p0[2] + w[r * 4 + 3]);
			const up = [0, 1, 2].map(r => w[r * 4] * up0[0] + w[r * 4 + 1] * up0[1] + w[r * 4 + 2] * up0[2]);
			const l = Math.hypot(...up) || 1;
			pos[2] += this.weapon_shift ?? 0;
			samples.push([...pos, ...up.map(v => v / l)]);
		}
		this.seq_wrap = 0;

		const moves = samples.some(s => Math.abs(s[0] - samples[0][0]) + Math.abs(s[1] - samples[0][1]) + Math.abs(s[2] - samples[0][2]) > 0.01);
		return moves ? { loop: count * STEP, step: STEP, samples } : { loop: 0, step: 0, samples: [samples[0]] };
	}

	/**
	 * Sample the chosen sequences into frames. Returns { frames, numFrames, entries }.
	 */
	async build_animations(num_bones) {
		const m2 = this.skel;
		const anims = m2.animations ?? [];

		// first variation of every animation id
		const by_id = new Map();
		anims.forEach((a, i) => {
			if (a.variationIndex === 0 && !by_id.has(a.id))
				by_id.set(a.id, i);
		});

		// alias sequences point at the real one
		const resolve = (i) => {
			let guard = 0;
			while ((anims[i].flags & 0x40) && anims[i].aliasNext !== i && guard++ < 8)
				i = anims[i].aliasNext;

			return i;
		};

		const sequences = []; // { index, start, count, names: [], loop }
		const seq_of_index = new Map();
		const add_sequence = (anim_index) => {
			anim_index = resolve(anim_index);
			let seq = seq_of_index.get(anim_index);
			if (seq === undefined) {
				const duration = anims[anim_index].duration;
				seq = { index: anim_index, id: anims[anim_index].id, count: Math.max(1, Math.round(duration / FRAME_MS)), names: [], duration };
				seq_of_index.set(anim_index, seq);
				sequences.push(seq);
			}

			return seq;
		};

		const skipped = [];
		for (const [id_text, names] of Object.entries(ANIMATION_MAP)) {
			const id = Number(id_text);
			let source = by_id.get(id);
			if (source === undefined && by_id.has(ANIMATION_FALLBACK[id])) {
				source = by_id.get(ANIMATION_FALLBACK[id]);
				this.issue('animation ' + id + ' missing: ' + names[0] + ' plays animation ' + ANIMATION_FALLBACK[id] + ' instead');
			}

			if (source === undefined) {
				skipped.push(names[0]);
				continue;
			}

			const seq = add_sequence(source);
			seq.names.push(...names.map(n => ({ name: n, loop: !NO_LOOP.has(id) })));
		}

		if (skipped.length > 0)
			this.issue('no source animation for: ' + skipped.join(', '));

		const not_exported = [...by_id.keys()].filter(id => !(id in ANIMATION_MAP));
		if (not_exported.length > 0)
			this.issue(not_exported.length + ' animation ids have no Jedi Academy counterpart and were not exported: ' + not_exported.slice(0, 40).join(', ') + (not_exported.length > 40 ? ', ...' : ''));

		// frame 0 is the rest pose (the game shows it when an animation is missing)
		let total = 1;
		for (const seq of sequences) {
			seq.start = total;
			total += seq.count;
		}

		const frames = new Float32Array(total * num_bones * 12);
		const identity = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0];
		// the added root never moves; it only lowers the model, because the game puts a
		// character's origin 24 units above the floor while a WoW model stands on its origin
		const root = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, -24];
		for (let f = 0; f < total; f++)
			frames.set(root, f * num_bones * 12);

		for (let b = 1; b < num_bones; b++)
			frames.set(identity, b * 12);

		for (const seq of sequences) {
			// keys: the child skeleton's own version of the animation when it has one
			let source = m2, source_index = seq.index;
			const child = this.child_skel;
			if (child) {
				const ci = (child.animations ?? []).findIndex(a => a.id === anims[seq.index].id && a.variationIndex === anims[seq.index].variationIndex);
				const has_file = ci >= 0 && (child.animFileIDs ?? []).some(e => e.animID === anims[seq.index].id && e.subAnimID === anims[seq.index].variationIndex && e.fileDataID > 0);
				if (has_file) {
					source = child;
					source_index = ci;
				}
			}

			try {
				await source.loadAnimsForIndex?.(source_index);
			} catch (e) {
				this.issue('animation ' + seq.id + ': its .anim file could not be loaded (' + e.message + ')');
			}

			for (let f = 0; f < seq.count; f++) {
				const time = seq.count > 1 ? f * seq.duration / seq.count : 0;
				const base = (seq.start + f) * num_bones * 12;
				for (let b = 0; b < m2.bones.length; b++)
					this.bone_local(b, source_index, time, frames, base + (b + 1) * 12, source);
			}
		}

		return { frames, numFrames: total, sequences };
	}

	animation_cfg(sequences) {
		const out = ['// ' + this.name + ' - made by wow.export', '// name\t\tfirst frame\tframes\tloop frames\tfps', ''];
		for (const seq of sequences) {
			for (const n of seq.names)
				out.push(n.name + '\t' + seq.start + '\t' + seq.count + '\t' + (n.loop ? 0 : -1) + '\t' + Math.round(1000 / FRAME_MS));
		}

		return out.join('\n') + '\n';
	}

	/**
	 * A character on the game's own player skeleton (models/players/_humanoid): it plays the game's animations
	 * and can be picked as a player model. The skeleton and the tags of the game's player models are read from
	 * the game folder (opts.gameBase = GameData/base).
	 */
	/**
	 * Every bone's skinning matrix (12 floats, rest -> posed, export space) at a time of a WoW animation, or null.
	 * @param {number} anim_id WoW animation id (its first variation)
	 */
	async skin_world_at(anim_id, time = 0) {
		const skel = this.skel;
		const anims = skel.animations ?? [];
		const index = anims.findIndex(a => a.id === anim_id && a.variationIndex === 0);
		if (index < 0)
			return null;

		let source = skel, source_index = index;
		const child = this.child_skel;
		if (child) {
			const ci = (child.animations ?? []).findIndex(a => a.id === anim_id && a.variationIndex === 0);
			if (ci >= 0 && (child.animFileIDs ?? []).some(e => e.animID === anim_id && e.subAnimID === 0 && e.fileDataID > 0)) {
				source = child;
				source_index = ci;
			}
		}

		try {
			await source.loadAnimsForIndex?.(source_index);
		} catch {
			// (the rest pose stands in)
		}

		const bones = skel.bones;
		const local = new Float32Array(bones.length * 12);
		for (let b = 0; b < bones.length; b++)
			this.bone_local(b, source_index, time, local, b * 12, source);

		const world = new Array(bones.length);
		const solve = (b, depth = 0) => {
			if (world[b])
				return world[b];

			const l = local.subarray(b * 12, b * 12 + 12);
			const p = bones[b].parentBone;
			if (p < 0 || p >= bones.length || p === b || depth > 256)
				return (world[b] = Array.from(l));

			const pw = solve(p, depth + 1);
			const m = new Array(12);
			for (let r = 0; r < 3; r++) {
				for (let c = 0; c < 3; c++)
					m[r * 4 + c] = pw[r * 4] * l[c] + pw[r * 4 + 1] * l[4 + c] + pw[r * 4 + 2] * l[8 + c];
				m[r * 4 + 3] = pw[r * 4] * l[3] + pw[r * 4 + 1] * l[7] + pw[r * 4 + 2] * l[11] + pw[r * 4 + 3];
			}
			return (world[b] = m);
		};

		for (let b = 0; b < bones.length; b++)
			solve(b);

		return world;
	}

	async export_humanoid(meshes, result, opts) {
		const base = opts.gameBase;
		if (!base)
			throw new Error('Set the Jedi Academy GameData/base folder (jaGameBase) to put a character on the game\'s skeleton');

		const gla_buf = await Rig.read_game_file(base, 'models/players/_humanoid/_humanoid.gla');
		const kyle_buf = await Rig.read_game_file(base, 'models/players/kyle/model.glm');
		const cfg_buf = await Rig.read_game_file(base, 'models/players/_humanoid/animation.cfg');
		if (!gla_buf || !kyle_buf || !cfg_buf)
			throw new Error('The game\'s player skeleton, its animation.cfg or Kyle\'s model was not found in ' + base);

		const ja = Rig.read_gla_skeleton(gla_buf);
		const tags = Rig.read_glm_tags(kyle_buf);

		// the game's bind pose faces -y with +x on the left; the export's own axes face +x with +y on the left
		const to_ja = (g) => [g[1], -g[0], g[2]];
		const wow_bones = this.skel.bones.map((b, i) => ({
			name: BoneMapper.get_bone_name(b.boneID, i, b.boneNameCRC).replace(/^bone_/, ''),
			parent: b.parentBone,
			joint: to_ja(mul_axes(this.axes, b.pivot[0], b.pivot[1], b.pivot[2]).map(v => v * this.scale))
		}));

		// the lowest points of Kyle's mesh and of his at rest (where the soles are)
		let wow_sole = Infinity;
		for (const m of meshes) {
			for (let i = 2; i < m.mesh.positions.length; i += 3)
				wow_sole = Math.min(wow_sole, m.mesh.positions[i]);
		}
		const soles = { game: Rig.read_glm_min_z(kyle_buf), wow: Number.isFinite(wow_sole) ? wow_sole : 0 };

		// each foot's direction at rest, from the ankle to the tip of the toe (the vertex furthest forward of those that
		// ride on the foot alone): on Kyle (the game's foot bone) and on him (his WoW foot and the bones below it)
		const feet = {};
		{
			const kyle_verts = Rig.read_glm_rigid_verts(kyle_buf);
			const below = (b, top) => { for (let k = 0; b >= 0 && k < 64; b = wow_bones[b].parent, k++) if (b === top) return true; return false; };
			for (const [W, J] of [['L', 'l'], ['R', 'r']]) {
				const jt = ja.bones.findIndex(b => b.name === J + 'talus'), foot = wow_bones.findIndex(b => b.name === 'Foot' + W);
				if (jt < 0 || foot < 0)
					continue;
				const kj = [ja.bones[jt].base[3], ja.bones[jt].base[7], ja.bones[jt].base[11]];
				let ktip = null;
				for (const v of kyle_verts)
					if (v.bone === jt && (!ktip || v.p[1] < ktip[1]))
						ktip = v.p;
				let wtip = null;
				for (const m of meshes) {
					const src = m.mesh, n = src.positions.length / 3;
					for (let v = 0; v < n; v++) {
						let only_foot = true, any = false;
						for (let k = 0; k < 4; k++) {
							const w = src.boneWeights[v * 4 + k], b = src.boneIndices[v * 4 + k] - this.bone_offset;
							if (!(w > 0))
								continue;
							any = true;
							if (b < 0 || b >= wow_bones.length || !below(b, foot))
								only_foot = false;
						}
						if (!any || !only_foot)
							continue;
						const q = to_ja([src.positions[v * 3], src.positions[v * 3 + 1], src.positions[v * 3 + 2]]);
						if (!wtip || q[1] < wtip[1])
							wtip = q;
					}
				}
				if (ktip && wtip) {
					const wj = wow_bones[wow_bones[foot].parent >= 0 ? wow_bones[foot].parent : foot].joint;
					feet[W] = { game: [ktip[0] - kj[0], ktip[1] - kj[1], ktip[2] - kj[2]], wow: [wtip[0] - wj[0], wtip[1] - wj[1], wtip[2] - wj[2]] };
				}
			}
			result.feetDirections = feet;
		}

		// the game's stand (first frame of BOTH_STAND1): each leg bone's turn from the bind pose, so his legs can be
		// fitted to show as in WoW in the idle
		const stand_turns = {}, stand_world = {};
		{
			const m = /^\s*BOTH_STAND1\s+(\d+)/m.exec(cfg_buf.toString('latin1'));
			const frames = Rig.read_gla_frames(gla_buf);
			const f_stand = m ? Number(m[1]) : -1;
			if (f_stand >= 0 && f_stand < frames.numFrames) {
				const rel = frames.frame(f_stand), w = new Array(ja.bones.length), done = new Array(ja.bones.length).fill(false);
				const solve = (j) => {
					if (done[j])
						return w[j];
					const p = ja.bones[j].parent, r = Array.from(rel.subarray(j * 12, j * 12 + 12));
					if (p < 0) {
						w[j] = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0];
					} else {
						const a = solve(p), o = new Array(12);
						for (let row = 0; row < 3; row++) {
							for (let c = 0; c < 3; c++)
								o[row * 4 + c] = a[row * 4] * r[c] + a[row * 4 + 1] * r[4 + c] + a[row * 4 + 2] * r[8 + c];
							o[row * 4 + 3] = a[row * 4] * r[3] + a[row * 4 + 1] * r[7] + a[row * 4 + 2] * r[11] + a[row * 4 + 3];
						}
						w[j] = o;
					}
					done[j] = true;
					return w[j];
				};
				for (let j = 0; j < ja.bones.length; j++) {
					const o = solve(j);
					stand_world[ja.bones[j].name] = o;
				}
				for (const name of ['lfemurYZ', 'ltibia', 'ltalus', 'rfemurYZ', 'rtibia', 'rtalus']) {
					const j = ja.bones.findIndex(b => b.name === name);
					if (j >= 0) {
						const o = solve(j);
						stand_turns[name] = [o[0], o[1], o[2], o[4], o[5], o[6], o[8], o[9], o[10]];
						stand_world[name] = o;
					}
				}
			}
		}

		let fit = Rig.build_fit(wow_bones, ja, { soles, feet, stand: stand_turns });
		// his soles on the floor in the game's stand: the vertices of his feet (riding on the foot alone) as fitted,
		// posed by the stand; the ankles are raised by what the lowest of them is under the floor (the lowest point
		// of Kyle's feet in the same stand) and the fit made again
		{
			const below = (b, top) => { for (let k = 0; b >= 0 && k < 64; b = wow_bones[b].parent, k++) if (b === top) return true; return false; };
			let low = Infinity;
			for (const [W, J] of [['L', 'l'], ['R', 'r']]) {
				const foot = wow_bones.findIndex(b => b.name === 'Foot' + W), w = stand_world[J + 'talus'];
				if (foot < 0 || !w)
					continue;
				for (const m of meshes) {
					const src = m.mesh, n = src.positions.length / 3;
					for (let v = 0; v < n; v++) {
						let only = true, any = -1;
						for (let k = 0; k < 4; k++) {
							const wt = src.boneWeights[v * 4 + k], b = src.boneIndices[v * 4 + k] - this.bone_offset;
							if (!(wt > 0))
								continue;
							if (b < 0 || b >= wow_bones.length || !below(b, foot))
								only = false;
							else
								any = b;
						}
						if (!only || any < 0)
							continue;
						const p = fit.transform(any, to_ja([src.positions[v * 3], src.positions[v * 3 + 1], src.positions[v * 3 + 2]]));
						low = Math.min(low, w[8] * p[0] + w[9] * p[1] + w[10] * p[2] + w[11]);
					}
				}
			}
			// (the floor: where Kyle's own soles are in the same stand - his feet stand on it in the game)
			let floor = 0;
			{
				let k_low = Infinity;
				for (const v of Rig.read_glm_rigid_verts(kyle_buf)) {
					const name = ja.bones[v.bone]?.name, w = stand_world[name];
					if (w && /^[lr]talus$/.test(name))
						k_low = Math.min(k_low, w[8] * v.p[0] + w[9] * v.p[1] + w[10] * v.p[2] + w[11]);
				}
				if (Number.isFinite(k_low))
					floor = k_low;
			}
			if (Number.isFinite(low) && Math.abs(floor - low) > 0.05) {
				fit = Rig.build_fit(wow_bones, ja, { soles, feet, stand: stand_turns, lift: floor - low });
				result.standLift = { floor: +floor.toFixed(2), his: +low.toFixed(2), lift: +(floor - low).toFixed(2) };
			}
		}
		for (const t of fit.issues)
			this.issue(t);

		// He keeps his WoW shape and proportions (only his size changes): the game's bones are moved to his joints, in
		// skeleton files of his own (one playing the game's animations, one his WoW animations)
		const own = fit.own;
		const shin_of = { l: ja.bones.findIndex(b => b.name === 'ltibia'), r: ja.bones.findIndex(b => b.name === 'rtibia') };
		// Two versions: "surfaces" keep his WoW shape (on a skeleton of his own, for his WoW animations); "vsurfaces"
		// are fitted onto the game's own skeleton piece by piece (the vanilla humanoid's joints: a model like Kyle and
		// every custom model, playing the game's own _humanoid.gla). A vertex of the fitted one is placed by each WoW
		// bone that moves it, blended by its weights, so it stays whole across the joints.
		const surfaces = [], vsurfaces = [];
		// Rigid shoulder armour on the fitted version: turned so that in the game's stand (its idle) it sits against
		// the chest as in WoW's own idle (the first frame of Stand) - left on the game's shoulder bone as fitted, the
		// game's idle lifted and tilted the pauldrons up towards the helmet.
		// (WoW's skinning matrices turn rest to posed; their rest frames are the model's axes, so a bone's posed turn
		// is its matrix's; the export's axes become the game's by to_ja: T = [[0,1,0],[-1,0,0],[0,0,1]])
		const wow_stand = await this.skin_world_at(0);
		const pad_turn = new Map(); // WoW bone -> 3x3
		const chest_w = wow_bones.findIndex(b => b.name === 'Chest');
		const thor = stand_world['thoracic'];
		const rot3 = (m) => [m[0], m[1], m[2], m[4], m[5], m[6], m[8], m[9], m[10]];
		const tr3 = (m) => [m[0], m[3], m[6], m[1], m[4], m[7], m[2], m[5], m[8]];
		const mm3 = (a, b) => [0, 1, 2].flatMap(r => [0, 1, 2].map(c => a[r * 3] * b[c] + a[r * 3 + 1] * b[3 + c] + a[r * 3 + 2] * b[6 + c]));
		const TJ = [0, 1, 0, -1, 0, 0, 0, 0, 1];
		const pad_turn_of = (b) => {
			if (pad_turn.has(b))
				return pad_turn.get(b);
			let R = null;
			const jb = fit.ja_bone(b), Qj = stand_world[ja.bones[jb]?.name];
			if (wow_stand && chest_w >= 0 && thor && Qj) {
				const rel_w = mm3(tr3(rot3(wow_stand[chest_w])), rot3(wow_stand[b]));
				const rel = mm3(mm3(TJ, rel_w), tr3(TJ));
				R = mm3(mm3(tr3(rot3(Qj)), rot3(thor)), rel);
			}
			pad_turn.set(b, R);
			return R;
		};
		// a pauldron point (export space) placed on the fitted version: where WoW's idle has it against the chest, set
		// on the fitted torso, and carried to the game's shoulder bone so that the game's stand puts it back there
		const app12 = (m, v, w = 1) => [0, 1, 2].map(r => m[r * 4] * v[0] + m[r * 4 + 1] * v[1] + m[r * 4 + 2] * v[2] + w * m[r * 4 + 3]);
		const inv12 = (m) => {
			const R = tr3(rot3(m)), t = [m[3], m[7], m[11]];
			const it = [0, 1, 2].map(r => -(R[r * 3] * t[0] + R[r * 3 + 1] * t[1] + R[r * 3 + 2] * t[2]));
			return [R[0], R[1], R[2], it[0], R[3], R[4], R[5], it[1], R[6], R[7], R[8], it[2]];
		};
		const pad_place = (b, v) => {
			const jb = fit.ja_bone(b), Qj = stand_world[ja.bones[jb]?.name];
			if (!wow_stand || chest_w < 0 || !thor || !Qj)
				return null;
			const at_rest = app12(inv12(wow_stand[chest_w]), app12(wow_stand[b], v));
			const on_torso = fit.transform(chest_w, to_ja(at_rest));
			return app12(inv12(Qj), app12(thor, on_torso));
		};
		for (const m of meshes) {
			const pad = /^shoulder/i.test(m.name);
			const src = m.mesh;
			const n = src.positions.length / 3;
			const out = {
				positions: new Float32Array(n * 3), normals: new Float32Array(n * 3), uvs: src.uvs, uvs2: src.uvs2, indices: src.indices,
				boneIndices: new Uint16Array(n * 4), boneWeights: new Float32Array(n * 4)
			};
			const vout = { ...out, positions: new Float32Array(n * 3), normals: new Float32Array(n * 3) };
			const is_boot = /^(feet|boots)/i.test(m.name);

			for (let v = 0; v < n; v++) {
				const q = to_ja([src.positions[v * 3], src.positions[v * 3 + 1], src.positions[v * 3 + 2]]);
				const p = own.T(q);
				const nr = to_ja([src.normals[v * 3], src.normals[v * 3 + 1], src.normals[v * 3 + 2]]);
				out.positions.set(p, v * 3);
				out.normals.set(nr, v * 3);

				const vp = [0, 0, 0], vn = [0, 0, 0];
				let vw = 0;
				for (let k = 0; k < 4; k++) {
					const w = src.boneWeights[v * 4 + k];
					const b = src.boneIndices[v * 4 + k] - this.bone_offset;
					if (!(w > 0) || b < 0 || b >= wow_bones.length)
						continue;
					const Rp = pad ? pad_turn_of(b) : null;
					const tp = (Rp && pad_place(b, [src.positions[v * 3], src.positions[v * 3 + 1], src.positions[v * 3 + 2]])) || fit.transform(b, q);
					const tn = Rp ? [0, 1, 2].map(r => Rp[r * 3] * nr[0] + Rp[r * 3 + 1] * nr[1] + Rp[r * 3 + 2] * nr[2]) : fit.rotate(b, nr);
					for (let c = 0; c < 3; c++) {
						vp[c] += w * tp[c];
						vn[c] += w * tn[c];
					}
					vw += w;
				}
				if (vw > 0) {
					const ln = Math.hypot(...vn) || 1;
					vout.positions.set(vp.map(c => c / vw), v * 3);
					vout.normals.set(vn.map(c => c / ln), v * 3);
				} else {
					vout.positions.set(fit.transform(0, q), v * 3);
					vout.normals.set(nr, v * 3);
				}

				const per_bone = new Map();
				for (let k = 0; k < 4; k++) {
					const w = src.boneWeights[v * 4 + k];
					const b = src.boneIndices[v * 4 + k] - this.bone_offset;
					if (!(w > 0) || b < 0 || b >= wow_bones.length)
						continue;

					let jb = fit.ja_bone(b);
					// a boot's top (its shinguard at the knee) is on WoW's lower thigh-twist bone; the game twists its thigh
					// bones up to 20 degrees against each other in the saber stances, which turned the shinguard with the
					// thigh: a boot rides on the shin
					if (is_boot && /^[lr]femur/.test(ja.bones[jb]?.name ?? ''))
						jb = shin_of[ja.bones[jb].name[0]] ?? jb;
					per_bone.set(jb, (per_bone.get(jb) ?? 0) + w);
				}

				if (per_bone.size === 0)
					per_bone.set(1, 1); // pelvis

				const top = [...per_bone].sort((a, b) => b[1] - a[1]).slice(0, 4);
				const sum = top.reduce((s, e) => s + e[1], 0);
				top.forEach(([b, w], k) => {
					out.boneIndices[v * 4 + k] = b;
					out.boneWeights[v * 4 + k] = w / sum;
				});
			}

			const parts = JA.split_mesh(out);
			parts.forEach((p, i) => surfaces.push({ ...p, name: (parts.length > 1 ? m.name.slice(0, 56) + '_' + i : m.name), shader: m.shader, helmet: m.helmet, helmetOff: m.helmetOff }));
			const vparts = JA.split_mesh(vout);
			vparts.forEach((p, i) => vsurfaces.push({ ...p, name: (vparts.length > 1 ? m.name.slice(0, 56) + '_' + i : m.name), shader: m.shader, helmet: m.helmet, helmetOff: m.helmetOff }));
		}

		const rigid_tag = (name, at, x_axis, y_axis, jb) => ({ ...JA.bolt_triangle(at, x_axis, y_axis), name, boneIndices: new Uint16Array([jb, 0, 0, 0, jb, 0, 0, 0, jb, 0, 0, 0]), boneWeights: new Float32Array([1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]) });
		const attachment_at = (att) => own.T(to_ja(mul_axes(this.axes, att.position[0], att.position[2], -att.position[1]).map(v => v * this.scale)));

		// The hands' saber tags where WoW holds its weapons: the weapon's own axes on the hand (a saber of a WoW weapon is
		// that weapon's model: its +z is WoW's +x, its +x WoW's up, its +y WoW's side), so it lies in his hand as in WoW
		// in every pose. A model bolted to a tag takes the tag's frame as its own: the columns are the triangle's x and y (the engine's G2_ProcessSurfaceBolt; bolted effects turn it another way).
		// (WoW's weapon bones rest at the model's origin and reach the hand only in an animation: the grip is taken from
		// the first frame of Stand, as where the weapon bone sits on the hand, carried back to the hand's rest place)
		const hand_tags = new Map();
		const stand = await this.skin_world_at(0);
		for (const [tag, id, hand_name] of [['*r_hand', 1, 'HandR'], ['*l_hand', 2, 'HandL']]) {
			const att = this.skel.getAttachmentById?.(id) ?? this.m2.getAttachmentById?.(id);
			const hand = wow_bones.findIndex(b => b.name === hand_name);
			if (!att || att.bone >= wow_bones.length || hand < 0 || !stand)
				continue;

			const W = stand[att.bone], H = stand[hand];
			const apply = (m, v, w = 1) => [0, 1, 2].map(r => m[r * 4] * v[0] + m[r * 4 + 1] * v[1] + m[r * 4 + 2] * v[2] + w * m[r * 4 + 3]);
			const unapply = (m, v, w = 1) => {
				const d = [v[0] - w * m[3], v[1] - w * m[7], v[2] - w * m[11]];
				return [0, 1, 2].map(c => m[c] * d[0] + m[4 + c] * d[1] + m[8 + c] * d[2]);
			};
			const rest = (v, w) => unapply(H, apply(W, v, w), w);
			const p = rest(mul_axes(this.axes, att.position[0], att.position[2], -att.position[1]).map(v => v * this.scale), 1);
			const [saber_x, saber_y] = grip_tag_axes(to_ja(rest(mul_axes(this.axes, 0, 1, 0), 0)), to_ja(rest(mul_axes(this.axes, 0, 0, 1), 0)));
			hand_tags.set(tag, rigid_tag(tag, own.T(to_ja(p)), saber_x, saber_y, fit.ja_bone(hand)));
		}

		// Where WoW wears the weapons sheathed (on the back for two-handers): the saber tags "*holster_r" (the first
		// saber) and "*holster_l" (the second) that NicJK hangs an unlit saber on. The attachment is the one of the
		// item's sheathe type; like the grips, it is placed from the first frame of Stand and rides the game bone it
		// is on, seen from the WoW bone that drives that bone.
		for (const [tag, hand_att] of [['*holster_r', 1], ['*holster_l', 2]]) {
			const eq = this.equipment.find(e => e.attachmentId === hand_att);
			if (!eq || !stand)
				continue;

			const sheathe = eq.itemId ? (await db2.Item.getRow(eq.itemId))?.SheatheType ?? 0 : 0;
			const id = (SHEATH_ATTACHMENTS[sheathe] ?? SHEATH_ATTACHMENTS[1])[hand_att - 1];
			const att = this.skel.getAttachmentById?.(id) ?? this.m2.getAttachmentById?.(id);
			if (!att || att.bone >= wow_bones.length)
				continue;

			const jb = fit.ja_bone(att.bone);
			const W = stand[att.bone], H = stand[fit.source?.[jb] ?? att.bone] ?? W;
			const apply = (m, v, w = 1) => [0, 1, 2].map(r => m[r * 4] * v[0] + m[r * 4 + 1] * v[1] + m[r * 4 + 2] * v[2] + w * m[r * 4 + 3]);
			const unapply = (m, v, w = 1) => {
				const d = [v[0] - w * m[3], v[1] - w * m[7], v[2] - w * m[11]];
				return [0, 1, 2].map(c => m[c] * d[0] + m[4 + c] * d[1] + m[8 + c] * d[2]);
			};
			const rest = (v, w) => unapply(H, apply(W, v, w), w);
			const p = rest(mul_axes(this.axes, att.position[0], att.position[2], -att.position[1]).map(v => v * this.scale), 1);
			const [saber_x, saber_y] = grip_tag_axes(to_ja(rest(mul_axes(this.axes, 0, 1, 0), 0)), to_ja(rest(mul_axes(this.axes, 0, 0, 1), 0)));
			surfaces.push(rigid_tag(tag, own.T(to_ja(p)), saber_x, saber_y, jb));
			{ // (on the fitted version: the same frame through the fit)
				const [vx, vy] = grip_tag_axes(fit.rotate(att.bone, to_ja(rest(mul_axes(this.axes, 0, 1, 0), 0))), fit.rotate(att.bone, to_ja(rest(mul_axes(this.axes, 0, 0, 1), 0))));
				vsurfaces.push(rigid_tag(tag, fit.transform(att.bone, to_ja(p)), vx, vy, jb));
			}
			result.holsters = [...(result.holsters ?? []), { tag, sheathe, attachment: id, gameBone: ja.bones[jb]?.name }];
		}

		// Every WoW sheath point, as wowhead's viewer and the game wear a sheathed weapon: the weapon model's origin
		// and axes at the attachment (bone frame moved to the attachment's place, no turn of its own). NicJK hangs
		// a WoW weapon that is off on the tag of its sheathe type: "*wsheath_<attachment>" on this model, and on a
		// stock humanoid on the game bone listed in result.stockSheaths (the same frame on the game's own skeleton,
		// as a 3x4 matrix in that bone's bind frame; the weapon's .sab "wowUnGrip" undoes its built-in grip).
		result.stockSheaths = {};
		for (const id of WOW_SHEATH_POINTS) {
			const att = this.skel.getAttachmentById?.(id) ?? this.m2.getAttachmentById?.(id);
			if (!att || att.bone >= wow_bones.length || !stand)
				continue;

			const jb = fit.ja_bone(att.bone);
			const W = stand[att.bone], H = stand[fit.source?.[jb] ?? att.bone] ?? W;
			const apply = (m, v, w = 1) => [0, 1, 2].map(r => m[r * 4] * v[0] + m[r * 4 + 1] * v[1] + m[r * 4 + 2] * v[2] + w * m[r * 4 + 3]);
			const unapply = (m, v, w = 1) => {
				const d = [v[0] - w * m[3], v[1] - w * m[7], v[2] - w * m[11]];
				return [0, 1, 2].map(c => m[c] * d[0] + m[4 + c] * d[1] + m[8 + c] * d[2]);
			};
			const rest = (v, w) => unapply(H, apply(W, v, w), w);
			const p = to_ja(rest(mul_axes(this.axes, att.position[0], att.position[2], -att.position[1]).map(v => v * this.scale), 1));
			const ax = to_ja(rest(mul_axes(this.axes, 0, 1, 0), 0)), ay = to_ja(rest(mul_axes(this.axes, 0, 0, 1), 0));

			// on this model
			const [saber_x, saber_y] = grip_tag_axes(ax, ay);
			surfaces.push(rigid_tag('*wsheath_' + id, own.T(p), saber_x, saber_y, jb));

			// on the game's own skeleton: the frame in the bone's bind frame (columns x, y, x cross y; then the place)
			const sp = fit.transform(att.bone, p), sx = fit.rotate(att.bone, ax);
			let sy = fit.rotate(att.bone, ay);
			const d = sx[0] * sy[0] + sx[1] * sy[1] + sx[2] * sy[2];
			sy = [sy[0] - d * sx[0], sy[1] - d * sx[1], sy[2] - d * sx[2]];
			const ly = Math.hypot(...sy) || 1;
			sy = sy.map(v => v / ly);
			const sz = [sx[1] * sy[2] - sx[2] * sy[1], sx[2] * sy[0] - sx[0] * sy[2], sx[0] * sy[1] - sx[1] * sy[0]];
			{ // (on the fitted version)
				const [vx, vy] = grip_tag_axes(sx, sy);
				vsurfaces.push(rigid_tag('*wsheath_' + id, sp, vx, vy, jb));
			}
			// (the skeleton's bind frames carry a scale, which the engine takes out of a bolt's matrix: each row of
			// its turn is normalized, so the frame here is too)
			const B = ja.bones[jb].base;
			const a = [];
			for (let r = 0; r < 3; r++) {
				const l = Math.hypot(B[r * 4], B[r * 4 + 1], B[r * 4 + 2]) || 1;
				a.push(B[r * 4] / l, B[r * 4 + 1] / l, B[r * 4 + 2] / l);
			}
			const det = a[0] * (a[4] * a[8] - a[5] * a[7]) - a[1] * (a[3] * a[8] - a[5] * a[6]) + a[2] * (a[3] * a[7] - a[4] * a[6]);
			const inv = [
				(a[4] * a[8] - a[5] * a[7]) / det, (a[2] * a[7] - a[1] * a[8]) / det, (a[1] * a[5] - a[2] * a[4]) / det,
				(a[5] * a[6] - a[3] * a[8]) / det, (a[0] * a[8] - a[2] * a[6]) / det, (a[2] * a[3] - a[0] * a[5]) / det,
				(a[3] * a[7] - a[4] * a[6]) / det, (a[1] * a[6] - a[0] * a[7]) / det, (a[0] * a[4] - a[1] * a[3]) / det
			];
			const local = (v, w) => {
				const q = [v[0] - w * B[3], v[1] - w * B[7], v[2] - w * B[11]];
				return [0, 1, 2].map(r => inv[r * 3] * q[0] + inv[r * 3 + 1] * q[1] + inv[r * 3 + 2] * q[2]);
			};
			const cx = local(sx, 0), cy = local(sy, 0), cz = local(sz, 0), cp = local(sp, 1);
			const r4 = (v) => Math.round(v * 1e4) / 1e4;
			result.stockSheaths[id] = {
				bone: ja.bones[jb].name,
				matrix: [cx[0], cy[0], cz[0], cp[0], cx[1], cy[1], cz[1], cp[1], cx[2], cy[2], cz[2], cp[2]].map(r4)
			};
		}

		// the game's other tags (feet, head, caps...), moved with their bone to his joints; the fitted version has the
		// game model's own tags as they are (on the game's joints: weapons in his hands exactly as on any stock model)
		for (const t of tags) {
			vsurfaces.push({
				name: t.name, flags: JA.G2SURFACEFLAG_ISBOLT, shader: '[nomaterial]',
				positions: new Float32Array(t.positions), normals: new Float32Array(t.normals), uvs: new Float32Array(6),
				indices: new Uint32Array([0, 1, 2]),
				boneIndices: new Uint16Array([t.bones[0], 0, 0, 0, t.bones[1], 0, 0, 0, t.bones[2], 0, 0, 0]),
				boneWeights: new Float32Array([1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0])
			});
		}
		for (const t of tags) {
			if (hand_tags.has(t.name)) {
				surfaces.push(hand_tags.get(t.name));
				continue;
			}

			const pos = new Float32Array(9);
			for (let k = 0; k < 3; k++) {
				const b = t.bones[k];
				for (let c = 0; c < 3; c++)
					pos[k * 3 + c] = t.positions[k * 3 + c] - own.ja_joints[b][c] + own.B[b][c];
			}

			surfaces.push({
				name: t.name, flags: JA.G2SURFACEFLAG_ISBOLT, shader: '[nomaterial]',
				positions: pos, normals: new Float32Array(t.normals), uvs: new Float32Array(6),
				indices: new Uint32Array([0, 1, 2]),
				boneIndices: new Uint16Array([t.bones[0], 0, 0, 0, t.bones[1], 0, 0, 0, t.bones[2], 0, 0, 0]),
				boneWeights: new Float32Array([1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0])
			});
		}

		// effects of worn pieces (embers on a helm or shoulders): a tag at the piece's attachment point, on the bone it follows
		const native_parts = [];
		const main_src = this.src;
		result.equipmentEffects = [];
		for (const { eq, src, attachment } of this.equipment_effects ?? []) {
			if (!attachment) {
				this.issue(eq.name + ': emitters on a skinned piece are not placed on the game skeleton yet; left out');
				continue;
			}

			this.src = src;
			const off = mul_axes(this.axes, attachment.position[0], attachment.position[2], -attachment.position[1]).map(v => v * this.scale);
			const eq_fx = await convert_effects(eq.m2, {
				particleColors: eq.renderer?.particle_colors ?? null,
				name: (this.name.slice(0, 12) + '_' + slug(eq.name, 14)),
				kind: this.kind,
				axes: this.axes,
				scale: this.scale,
				resolve_texture: (i) => this.resolve_texture(i),
				export_texture: (id) => this.export_texture(id),
				export_texture_cells: (id, rows, cols) => this.export_texture_cells(id, rows, cols),
				texture_mean: (id) => this.texture_mean(id),
				export_sprite_texture: (ids, o) => this.export_sprite_texture(ids, o),
				emitter_frame: (position, bone) => this.emitter_frame(position, bone),
				origin: off.map(v => -v),
				bolt: '*att_' + eq.attachmentId,
				bloom: core.view.config.jaEffectsBloom === true,
				issue: (t) => this.issue(eq.name + ': ' + t)
			});
			this.src = main_src;

			for (const f of eq_fx.files)
				await this.write_file(f.path, f.data);

			this.fx_shaders = (this.fx_shaders ?? []).concat(eq_fx.shaders);
			this.fx_shaders_native = (this.fx_shaders_native ?? []).concat(eq_fx.nativeShaders ?? []);
			if (!eq_fx.native)
				continue;

			eq_fx.native.game.piece = eq.name;
			eq_fx.native.game.origin = [0, 0, 0];
			eq_fx.native.game.scale = this.scale * fit.scale;
			native_parts.push(eq_fx.native);

			const tag = '*att_' + eq.attachmentId;
			if (!surfaces.some(s => s.name === tag))
				surfaces.push(rigid_tag(tag, own.T(to_ja(off)), to_ja([1, 0, 0]), to_ja([0, 1, 0]), fit.ja_bone(attachment.bone)));
			if (!vsurfaces.some(s => s.name === tag)) {
				// (a shoulder piece's effects turn with it: see the pauldrons above)
				const Rp = /shoulder/i.test(eq.name) ? pad_turn_of(attachment.bone) : null;
				const turn = (v) => Rp ? [0, 1, 2].map(r => Rp[r * 3] * v[0] + Rp[r * 3 + 1] * v[1] + Rp[r * 3 + 2] * v[2]) : fit.rotate(attachment.bone, v);
				const at = (Rp && pad_place(attachment.bone, off)) || fit.transform(attachment.bone, to_ja(off));
				vsurfaces.push(rigid_tag(tag, at, turn(to_ja([1, 0, 0])), turn(to_ja([0, 1, 0])), fit.ja_bone(attachment.bone)));
			}

			result.equipmentEffects.push({ piece: eq.name, bolt: tag, gameBone: ja.bones[fit.ja_bone(attachment.bone)]?.name, emitters: eq_fx.native.particles.length });
		}

		let shader_text = this.shader_text();
		if (this.fx_shaders?.length)
			shader_text += '\n' + this.fx_shaders.join('\n');
		await this.write_file('shaders/wow_' + this.name + '.shader', shader_text);
		if (this.shaders.some(sh => sh.stages.some(st => st.layer || st.pulse)) || this.fx_shaders_native?.length) {
			let native_text = this.shader_text(true);
			if (this.fx_shaders?.length)
				native_text += '\n' + this.fx_shaders.join('\n');
			if (this.fx_shaders_native?.length)
				native_text += '\n' + this.fx_shaders_native.join('\n');
			await this.write_file('shaders/wow_' + this.name + '.mtr', native_text);
		}

		const sabers = opts.sabers ?? [];
		const npc_for = (name) => [
			'wow_' + name,
			'{',
			'\tplayerModel\twow_' + name,
			'\tweapon\t\tWP_SABER',
			...(sabers[0] ? ['\tsaber\t\t' + sabers[0]] : []),
			...(sabers[1] ? ['\tsaber2\t\t' + sabers[1], '\tsaberStyle\t6'] : ['\tsaberStyle\t1', '\tsaberStyle\t2', '\tsaberStyle\t3']),
			'\trank\t\tcommander',
			'\thealth\t\t500',
			'\tFP_LEVITATION\t3', '\tFP_SPEED\t3', '\tFP_PUSH\t3', '\tFP_PULL\t3', '\tFP_SABERTHROW\t2',
			'\tFP_SABER_DEFENSE\t3', '\tFP_SABER_OFFENSE\t3',
			'\treactions\t4', '\taim\t\t4', '\tmove\t\t5', '\taggression\t4', '\tevasion\t\t3', '\tintelligence\t5',
			'\thfov\t\t160', '\tvfov\t\t160',
			'\tplayerTeam\tTEAM_FREE',
			'\tenemyTeam\tTEAM_FREE',
			'\tclass\t\tCLASS_REBORN',
			'\tsex\t\tmale',
			'\tyawSpeed\t120', '\twalkSpeed\t55', '\trunSpeed\t200',
			'}',
			''
		].join('\n');

		// one model on a skeleton file of its own: the GLA, its animation.cfg (and events), the mesh naming it, skin, effects, NPC
		const bones_out = ja.bones.map((b, j) => ({ name: b.name, flags: b.flags, parent: b.parent, basePose: own.base(j) }));
		const write_version = async (name, skel_dir, frames, num_frames, cfg_text, events, own_surfaces = surfaces) => {
			const surfaces = own_surfaces;
			// (no skeleton folder: the game's own humanoid)
			const gla_name = skel_dir ? skel_dir + '/_humanoid' : 'models/players/_humanoid/_humanoid';
			if (skel_dir) {
				const gla = JA.write_gla({ name: gla_name, scale: ja.scale, bones: bones_out, frames, numFrames: num_frames });
				if (gla.clipped > 0)
					this.issue(name + ': ' + gla.clipped + ' bone translations were outside the skeleton format\'s range and were clipped');
				await this.write_file(gla_name + '.gla', gla.data);
				await this.write_file(skel_dir + '/animation.cfg', cfg_text);
				if (events)
					await this.write_file(skel_dir + '/animevents.cfg', events);
			}

			const model_dir = 'models/players/wow_' + name;
			const model_path = model_dir + '/model.glm';
			await this.write_file(model_path, JA.write_glm({ name: model_path, animName: gla_name, numBones: ja.bones.length, surfaces }));
			// the second UV set of the full-detail surfaces, for the layers WoW draws with it (the shoulder emblems'
			// fire: read by the NicJK renderer; lower detail levels use the first set)
			if (this.needs_uv2)
				await this.write_file(model_dir + '/model.uv2', this.uv2_file(surfaces));
			// the default skin wears the helmet; "nohelmet" (when he wears one) shows what it hides instead
			const skin_text = (helmet) => surfaces.filter(s => !(s.flags & JA.G2SURFACEFLAG_ISBOLT))
				.map(s => s.name + ',' + ((helmet ? s.helmetOff : s.helmet) ? '*off' : s.shader)).join('\n') + '\n';
			await this.write_file(model_dir + '/model_default.skin', skin_text(true));
			const has_helmet = surfaces.some(s => s.helmet);
			if (has_helmet)
				await this.write_file(model_dir + '/model_nohelmet.skin', skin_text(false));
			if (native_parts.length > 0) {
				await this.write_file(model_dir + '/model.m2fx', m2fx_text(native_parts));
				// the helmet's own effects stay with the helmet (NicJK reads model_<skin>.m2fx for a skin)
				const bare = native_parts.filter(p => !/^head/i.test(p.game?.piece ?? ''));
				if (has_helmet && bare.length !== native_parts.length)
					await this.write_file(model_dir + '/model_nohelmet.m2fx', m2fx_text(bare));
			}
			await this.write_file('ext_data/npcs/wow_' + name + '.npc', npc_for(name));
			return { model: model_path, skeleton: gla_name + '.gla', frames: num_frames, npc: 'wow_' + name };
		};

		// 1. the vanilla version: fitted onto the game's own skeleton, playing the game's own _humanoid.gla (no skeleton
		// file of its own - every vanilla and custom player model is made this way)
		const ja_version = await write_version(this.name, null, null, 0, null, null, vsurfaces);

		// 2. his WoW animations
		result.wowMotion = await this.export_humanoid_motion(ja, own, cfg_buf, write_version);

		result.model = ja_version.model;
		result.skeleton = ja_version.skeleton;
		result.bones = ja.bones.length;
		result.surfaces = vsurfaces.length;
		result.tags = tags.length;
		result.npc = ja_version.npc;
		result.fitScale = fit.scale;
		result.loinTails = fit.loinTails;
	}

	/**
	 * His WoW animations on his skeleton file: every game animation of the game's animation.cfg played by the closest WoW
	 * one, in the time the game gives it.
	 */
	async export_humanoid_motion(ja, own, cfg_buf, write_version) {
		const skel = this.skel;
		const anims = skel.animations ?? [];
		const by_id = new Map();
		anims.forEach((a, i) => {
			if (a.variationIndex === 0 && !by_id.has(a.id))
				by_id.set(a.id, i);
		});

		const entries = Rig.choose_motions(cfg_buf.toString('latin1'), new Set(by_id.keys()));

		// one run of frames per WoW animation used; frame 0 is the bind pose
		const seqs = new Map();
		let total = 1;
		for (const e of entries) {
			if (e.wow < 0 || seqs.has(e.wow))
				continue;

			let index = by_id.get(e.wow);
			for (let guard = 0; (anims[index].flags & 0x40) && anims[index].aliasNext !== index && guard < 8; guard++)
				index = anims[index].aliasNext;

			const duration = anims[index].duration;
			const count = Math.max(1, Math.round(duration / FRAME_MS));
			seqs.set(e.wow, { index, duration, count, start: total });
			total += count;
		}

		const n_ja = ja.bones.length;
		const root_frame = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, -24];
		const frames = new Float32Array(total * n_ja * 12);
		frames.set(own.retarget_wow(() => ({ R: [1, 0, 0, 0, 1, 0, 0, 0, 1], t: [0, 0, 0] }), root_frame), 0);

		const bones = skel.bones;
		const local = new Float32Array(bones.length * 12);
		const world = new Array(bones.length);
		// the export's axes -> the game's bind axes (a quarter turn about z): R' = Y R Y^T, t' = Y t
		const yaw = (m) => ({
			R: [m[5], -m[4], m[6], -m[1], m[0], -m[2], m[9], -m[8], m[10]],
			t: [m[7], -m[3], m[11]]
		});

		for (const [id, seq] of seqs) {
			let source = skel, source_index = seq.index;
			const child = this.child_skel;
			if (child) {
				const ci = (child.animations ?? []).findIndex(a => a.id === anims[seq.index].id && a.variationIndex === anims[seq.index].variationIndex);
				if (ci >= 0 && (child.animFileIDs ?? []).some(e => e.animID === anims[seq.index].id && e.subAnimID === anims[seq.index].variationIndex && e.fileDataID > 0)) {
					source = child;
					source_index = ci;
				}
			}

			try {
				await source.loadAnimsForIndex?.(source_index);
			} catch (e) {
				this.issue('animation ' + id + ': its .anim file could not be loaded (' + e.message + ')');
			}

			for (let f = 0; f < seq.count; f++) {
				const time = seq.count > 1 ? f * seq.duration / seq.count : 0;
				for (let b = 0; b < bones.length; b++)
					this.bone_local(b, source_index, time, local, b * 12, source);

				world.fill(undefined);
				const solve = (b, depth = 0) => {
					if (world[b])
						return world[b];

					const l = local.subarray(b * 12, b * 12 + 12);
					const p = bones[b].parentBone;
					if (p < 0 || p >= bones.length || p === b || depth > 256)
						return (world[b] = Array.from(l));

					const pw = solve(p, depth + 1);
					const m = new Array(12);
					for (let r = 0; r < 3; r++) {
						for (let c = 0; c < 3; c++)
							m[r * 4 + c] = pw[r * 4] * l[c] + pw[r * 4 + 1] * l[4 + c] + pw[r * 4 + 2] * l[8 + c];
						m[r * 4 + 3] = pw[r * 4] * l[3] + pw[r * 4 + 1] * l[7] + pw[r * 4 + 2] * l[11] + pw[r * 4 + 3];
					}
					return (world[b] = m);
				};

				frames.set(own.retarget_wow((b) => yaw(solve(b)), root_frame), (seq.start + f) * n_ja * 12);
			}
		}

		// (NicJK: "nicjk-timing: own" - the animations below play at WoW's own speed, and gameplay waits for the moves too)
		// (NicJK: "nicjk-torso: legs" shows walking and running on the whole body, arms swinging with the weapons drawn, as
		// WoW plays them - the game itself holds the torso in its saber stance while the legs run)
		const lines = ['// ' + this.name + ' - made by wow.export: the game\'s animations played by the character\'s WoW animations', '// nicjk-torso: legs', '// nicjk-timing: own', '// name\t\tfirst frame\tframes\tloop frames\tfps', ''];
		const used = {};
		for (const e of entries) {
			const seq = seqs.get(e.wow);
			if (!seq || e.frames <= 0 || e.fps === 0)
				continue;

			const game_ms = e.frames * 1000 / Math.abs(e.fps);
			// a standing idle keeps WoW's own pace, and so does a pose the game only holds (a saber stance: one or two
			// frames it sets again and again) played by a WoW loop (Ready): squeezed into the game's tenth of a second
			// and restarted, it jerks. Everything else fits the game's length.
			// a corpse's pose (BOTH_DEADx, and the flops of one lying there) is the end of the fall: its last frame
			if (/^BOTH_(DEAD|DEADFLOP|DEATH_LYING)/.test(e.name) && (e.wow === 1 || e.wow === 6)) {
				lines.push(e.name.padEnd(28) + '\t' + (seq.start + seq.count - 1) + '\t1\t-1\t20.00');
				used[e.wow] = (used[e.wow] ?? 0) + 1;
				continue;
			}
			// (a death plays at WoW's own pace - NicJK shows deaths on a model's own skeleton at their own speed)
			const held = e.frames <= 2 && Rig.MOTION_LOOPED.has(e.wow);
			// every WoW animation plays at WoW's own speed, as wow.export shows it (the user's call, 2026-12-12); with
			// "nicjk-timing: own" gameplay waits for the one-shot moves too. (Before, moves were fitted to the game's length.)
			const own_pace = true;
			const fps = own_pace ? 1000 / FRAME_MS : seq.count * 1000 / Math.max(1, game_ms);
			lines.push(e.name.padEnd(28) + '\t' + seq.start + '\t' + seq.count + '\t' + (e.loop === -1 && !held ? -1 : 0) + '\t' + (Math.sign(e.fps) * fps).toFixed(2));
			used[e.wow] = (used[e.wow] ?? 0) + 1;
		}
		// NicJK's own stances (Tavion's and Desann's): the stock skeleton has none, NicJK's humanoid plays them as the
		// fast stance and as BOTH_STAND2 - the same here, so they show this character's ready loop, not the plain idle
		for (const [own, as] of [['BOTH_SABERTAVION_STANCE', 'BOTH_SABERFAST_STANCE'], ['BOTH_SABERDESANN_STANCE', 'BOTH_STAND2']]) {
			const line = lines.find(l => l.startsWith(as + ' ') || l.startsWith(as + '\t'));
			if (line && !lines.some(l => l.startsWith(own + ' ') || l.startsWith(own + '\t')))
				lines.push(own.padEnd(28) + line.slice(Math.max(28, as.length)));
		}

		const out = await write_version(this.name.slice(0, 18) + '_wow', 'models/players/_humanoid_wow_' + this.name.slice(0, 18), frames, total, lines.join('\n') + '\n', null);
		out.wowAnimations = Object.fromEntries(Object.entries(used).map(([k, v]) => [k, v + ' game animations']));
		return out;
	}

	/**
	 * Run the export.
	 * @param {string} root folder that becomes the pk3 content
	 * @param {object} opts { kind, scale, name, fileName }
	 */
	async export(root, opts = {}) {
		const m2 = this.m2;
		await m2.load();
		const skin = await m2.getSkin(0);

		await this.resolve_skeleton();
		const skel = this.skel;

		this.root = root;
		this.fileName = opts.fileName ?? null;
		this.name = slug(opts.name ?? path.basename(opts.fileName ?? 'model', '.m2'), 22);
		this.kind = opts.kind && opts.kind !== 'auto' ? opts.kind : JAExporter.detect_kind(opts.fileName, m2);
		this.scale = opts.scale ?? 30;
		this.axes = this.kind === 'weapon' ? AXES_WEAPON : AXES_DEFAULT;

		// opts.weaponStyle 'staff': a double-bladed saber (held in the middle, a blade at each end);
		// otherwise a single saber held where WoW holds the weapon
		this.weapon_staff = this.kind === 'weapon' && opts.weaponStyle === 'staff';
		this.weapon_shift = 0; // game units added to z: a staff's middle goes to the hand
		this.texture_paths = new Map();
		this.shader_keys = new Map();
		this.shaders = [];
		this.scaled_bones = new Set();
		this.billboard_bones = new Set();

		if (this.kind === 'skeletal' && skel.bones.length + 1 > MAX_BONES_NICJK) {
			this.issue('the skeleton has ' + skel.bones.length + ' bones, more than the ' + MAX_BONES_NICJK + ' the engine takes: exported as a static model');
			this.kind = 'static';
		}

		this.model_dir = this.kind === 'weapon' ? 'models/weapons2/wow_' + this.name
			: this.kind === 'skeletal' ? 'models/players/wow_' + this.name
				: 'models/map_objects/wow/' + this.name;

		// a weapon whose bones move keeps its skeleton and a looped animation (an engine has to play it;
		// the original game shows its first frame)
		this.weapon_skeletal = this.kind === 'weapon' && skel.bones.length + 1 <= MAX_BONES_STOCK
			&& skel.bones.some(b => b.translation?.timestamps?.some(t => t?.length > 1) || b.rotation?.timestamps?.some(t => t?.length > 1));

		// bone index stored per vertex: skeletal models gain a root bone in front
		this.bone_offset = this.kind === 'skeletal' || this.weapon_skeletal ? 1 : 0;

		this.main_src = this.src;
		this.pose = this.kind === 'weapon' && !this.weapon_skeletal ? this.build_pose() : null;
		if (this.pose)
			this.issue('the weapon is written in the pose of its first animation frame (a hilt is rigid; its animation is not played)');

		const meshes = await this.gather_meshes(skin);
		if (meshes.length === 0)
			throw new Error('The model has no visible mesh sections');

		// equipment worn by a character: skinned pieces share its bones, attached pieces ride on one bone
		const main_src = this.src;
		this.equipment_effects = [];
		this.equipment_report = [];
		// on the game's skeleton the weapons are sabers of their own, not part of the body
		this.humanoid_rig = this.kind === 'skeletal' && opts.rig === 'humanoid';
		// a weapon in each hand: WoW plays him with its dual-wield animations (Ready1H, main and off-hand attacks)
		this.dual_wield = [1, 2].every(id => this.equipment.some(eq => eq.attachmentId === id));
		for (const eq of this.equipment) {
			if (this.humanoid_rig && (eq.attachmentId === 1 || eq.attachmentId === 2)) {
				this.equipment_report.push({ piece: eq.name, model: eq.m2?.name, sections: 0, bolt: 'left out: held as a saber' });
				continue;
			}

			try {
				await eq.m2.load();
				const eq_skin = await eq.m2.getSkin(0);
				const src = {
					m2: eq.m2,
					variantTextures: eq.textures ?? [],
					dataTextures: null,
					geosetMask: null,
					prefix: slug(eq.name, 14) + '_',
					visible: eq.renderer?.draw_calls ? (mI) => eq.renderer.draw_calls[mI]?.visible !== false : null
				};

				let attachment = null;
				if (eq.collection) {
					src.boneIndices = eq.boneIndices ?? eq.m2.boneIndices;
				} else {
					attachment = skel.getAttachmentById?.(eq.attachmentId) ?? m2.getAttachmentById?.(eq.attachmentId) ?? null;
					if (!attachment) {
						this.issue(eq.name + ': the character has no attachment point ' + eq.attachmentId + '; the piece was left out');
						continue;
					}

					src.rigidBone = attachment.bone;
					src.offset = [attachment.position[0], attachment.position[2], -attachment.position[1]];
				}

				this.src = src;
				const eq_meshes = await this.gather_meshes(eq_skin);
				for (const m of eq_meshes) {
					let n = m.name;
					for (let k = meshes.length, stem = n.slice(0, 36); meshes.some(x => x.name === n); k++)
						n = stem + '_' + k;

					m.name = n;
					if (/^head/i.test(eq.name))
						m.helmet = true;
					meshes.push(m);
				}

				this.equipment_report.push({ piece: eq.name, model: eq.m2.name, sections: eq_meshes.length, bolt: attachment ? '*att_' + eq.attachmentId : 'skinned' });
				if (eq.m2.effects && (eq.m2.effects.particles.length > 0 || eq.m2.effects.ribbons.length > 0))
					this.equipment_effects.push({ eq, src, attachment });
			} catch (e) {
				this.issue(eq.name + ' not exported: ' + e.message);
			} finally {
				this.src = main_src;
			}
		}

		const result = { kind: this.kind, name: this.name };

		if (this.humanoid_rig) {
			await this.export_humanoid(meshes, result, opts);
			result.files = this.files;
			result.issues = this.issues;
			result.equipment = this.equipment_report;
			await this.write_file('wow_' + this.name + '_report.json', JSON.stringify(result, null, '\t'));
			return result;
		}

		if (this.kind === 'static') {
			const surfaces = [];
			for (const m of meshes) {
				const parts = JA.split_mesh({ ...m.mesh, boneIndices: undefined, boneWeights: undefined });
				parts.forEach((p, i) => surfaces.push({ ...p, name: (parts.length > 1 ? m.name.slice(0, 56) + '_' + i : m.name), shader: m.shader }));
			}

			if (skel.bones.some(b => b.translation?.timestamps?.some(t => t?.length > 1) || b.rotation?.timestamps?.some(t => t?.length > 1)))
				this.issue('the model has bone animation; a static model keeps the rest pose only');

			const model_path = this.model_dir + '.md3';
			// (opts.effectsOnly: a map's model whose mesh the world file already holds - only its effects are wanted, and
			// a model too big for an MD3, Sargeras' sword smoke, is not refused)
			if (!opts.effectsOnly)
				await this.write_file(model_path, JA.write_md3({ name: model_path, surfaces, tags: [] }));
			result.model = model_path;
			result.surfaces = surfaces.length;
		} else if (this.kind === 'weapon') {
			const surfaces = [];
			let min_z = Infinity, max_z = -Infinity;

			// Sections that hang only on billboard bones (WoW turns them to face the camera, like Thunderfury's
			// orb) are not part of the model: the NicJK emitter module draws them facing the camera.
			this.weapon_billboards = [];
			for (let mi = meshes.length - 1; mi >= 0; mi--) {
				const bb = this.billboard_of(meshes[mi]);
				if (bb) {
					this.weapon_billboards.push(...bb);
					meshes.splice(mi, 1);
				}
			}

			if (this.weapon_billboards.length > 0)
				this.issue(this.weapon_billboards.length + ' section(s) face the camera in WoW (billboard bones); the NicJK emitter module draws them, the original game does not show them');

			if (this.weapon_staff) {
				// the middle of the shaft goes to the hand
				let lo = Infinity, hi = -Infinity;
				for (const m of meshes) {
					for (let i = 2; i < m.mesh.positions.length; i += 3) {
						lo = Math.min(lo, m.mesh.positions[i]);
						hi = Math.max(hi, m.mesh.positions[i]);
					}
				}

				this.weapon_shift = Number.isFinite(lo) ? -(lo + hi) / 2 : 0;
				if (!this.weapon_skeletal) {
					for (const m of meshes) {
						for (let i = 2; i < m.mesh.positions.length; i += 3)
							m.mesh.positions[i] += this.weapon_shift;
					}
				}
			}

			for (const m of meshes) {
				const parts = this.weapon_skeletal ? JA.split_mesh(m.mesh) : JA.split_mesh({ ...m.mesh, boneIndices: undefined, boneWeights: undefined });
				parts.forEach((p, i) => surfaces.push({ ...p, name: 'w_' + (parts.length > 1 ? m.name.slice(0, 52) + '_' + i : m.name), shader: m.shader, bone: 0 }));
				for (let i = 2; i < m.mesh.positions.length; i += 3) {
					min_z = Math.min(min_z, m.mesh.positions[i] + (this.weapon_skeletal ? this.weapon_shift : 0));
					max_z = Math.max(max_z, m.mesh.positions[i] + (this.weapon_skeletal ? this.weapon_shift : 0));
				}
			}

			// blade: from a fifth of the way up to the tip, along +z (a blade tag's x axis points backwards along the blade)
			let blade_start = Math.max(0, max_z * 0.2);
			let blade_length = Math.max(1, max_z - blade_start);
			let blade2 = null;
			if (this.weapon_staff) {
				// a blade from the outer third of each half to its end, the second one the other way
				const half = Math.max(1, Math.min(max_z, -min_z));
				blade_start = half * 0.35;
				blade_length = Math.max(1, half - blade_start);
				blade2 = { start: blade_start, length: blade_length };
			}

			surfaces.push({ ...JA.bolt_triangle([0, 0, blade_start], [0, 0, -1], [0, 1, 0]), name: '*blade1', bone: 0 });
			if (blade2)
				surfaces.push({ ...JA.bolt_triangle([0, 0, -blade2.start], [0, 0, 1], [0, -1, 0]), name: '*blade2', bone: 0 });

			// held as WoW holds it (see WEAPON_GRIP); a skeletal weapon is turned by its root bone
			if (!this.weapon_skeletal) {
				for (const s of surfaces) {
					for (const key of ['positions', 'normals']) {
						const a = s[key];
						for (let i = 0; i + 2 < a.length; i += 3)
							a.set(grip_vec([a[i], a[i + 1], a[i + 2]]), i);
					}
				}
			}

			const model_path = this.model_dir + '/saber_w.glm';
			if (this.weapon_skeletal) {
				// its own skeleton with one loop: the first animation, long enough for the model's global loops
				const bones = this.build_bones();
				const anims = skel.animations ?? [];
				let anim = anims.findIndex(a => a.id === 0 && a.variationIndex === 0);
				if (anim === -1)
					anim = 0;

				const seq_ms = Math.max(50, anims[anim]?.duration ?? 1000);
				const loops = Array.from(skel.globalLoops ?? m2.globalLoops ?? []).filter(l => l > 0);
				const total_ms = Math.min(8000, Math.max(seq_ms, ...loops));
				const num_frames = Math.max(2, Math.round(total_ms / FRAME_MS));
				const frames = new Float32Array(num_frames * bones.length * 12);
				this.seq_wrap = seq_ms;
				for (let f = 0; f < num_frames; f++) {
					const at = f * bones.length * 12;
					const G = WEAPON_GRIP, t = grip_vec([0, 0, this.weapon_shift]);
					frames.set([G[0][0], G[0][1], G[0][2], t[0], G[1][0], G[1][1], G[1][2], t[1], G[2][0], G[2][1], G[2][2], t[2]], at);
					for (let b = 0; b < skel.bones.length; b++)
						this.bone_local(b, anim, f * FRAME_MS, frames, at + (b + 1) * 12);
				}

				this.seq_wrap = 0;
				// (ribbon emitters follow their bones through the same loop)
				this.ribbon_clock = { anim, seq_ms, total_ms: num_frames * FRAME_MS };
				const gla_name = this.model_dir + '/saber_w';
				const gla = JA.write_gla({ name: gla_name, bones, frames, numFrames: num_frames });
				await this.write_file(gla_name + '.gla', gla.data);
				await this.write_file(model_path, JA.write_glm({ name: model_path, animName: gla_name, numBones: bones.length, surfaces: (this.glm_surfaces = surfaces), lodRatios: WEAPON_LODS }));
				result.weaponAnimation = { frames: num_frames, fps: Math.round(1000 / FRAME_MS), seconds: num_frames * FRAME_MS / 1000 };
				this.weapon_anim = result.weaponAnimation;
				this.issue('the weapon keeps its skeleton and a ' + (num_frames * FRAME_MS / 1000).toFixed(1) + ' s loop of its first animation; the NicJK emitter module plays it, the original game shows its first frame');
				if (gla.clipped > 0)
					this.issue(gla.clipped + ' bone translations were outside the 512 unit range of the skeleton format and were clipped');
			} else {
				await this.write_file(model_path, JA.write_glm({ name: model_path, animName: '*default', numBones: 1, surfaces: (this.glm_surfaces = surfaces), lodRatios: WEAPON_LODS }));
			}

			const sab_name = 'wow_' + this.name;
			result.model = model_path;
			result.surfaces = surfaces.length;
			result.saber = { name: sab_name, bladeStart: blade_start, bladeLength: blade_length, min_z, max_z, staff: this.weapon_staff, shift: this.weapon_shift };
			this.saber = result.saber;
		} else {
			const bones = this.build_bones();
			if (bones.length > MAX_BONES_STOCK)
				this.issue('the skeleton has ' + bones.length + ' bones: more than the ' + MAX_BONES_STOCK + ' of the original game, NicJK is needed');

			const surfaces = [];
			for (const m of meshes) {
				const parts = JA.split_mesh(m.mesh);
				parts.forEach((p, i) => surfaces.push({ ...p, name: (parts.length > 1 ? m.name.slice(0, 56) + '_' + i : m.name), shader: m.shader }));
			}

			// attachment points become bolts on their bone
			for (const att of skel.attachments ?? m2.attachments ?? []) {
				if (att.bone >= skel.bones.length)
					continue;

				const p = mul_axes(this.axes, att.position[0], att.position[2], -att.position[1]);
				surfaces.push({ ...JA.bolt_triangle([p[0] * this.scale, p[1] * this.scale, p[2] * this.scale], [1, 0, 0], [0, 1, 0]), name: '*att_' + att.id, bone: att.bone + 1 });
			}

			const anim = await this.build_animations(bones.length);
			const gla_name = this.model_dir + '/model';
			const gla = JA.write_gla({ name: gla_name, bones, frames: anim.frames, numFrames: anim.numFrames });
			if (gla.clipped > 0)
				this.issue(gla.clipped + ' bone translations were outside the 512 unit range of the skeleton format and were clipped');

			if (this.scaled_bones.size > 0)
				this.issue(this.scaled_bones.size + ' bones are scaled by their animation; the skeleton format has no bone scale, so they keep their size');

			if (this.billboard_bones.size > 0)
				this.issue(this.billboard_bones.size + ' bones always face the camera in WoW; in the game they keep their animated direction');

			const model_path = this.model_dir + '/model.glm';
			await this.write_file(model_path, JA.write_glm({ name: model_path, animName: gla_name, numBones: bones.length, surfaces: (this.glm_surfaces = surfaces) }));
			await this.write_file(gla_name + '.gla', gla.data);
			await this.write_file(this.model_dir + '/animation.cfg', this.animation_cfg(anim.sequences));
			await this.write_file(this.model_dir + '/model_default.skin', surfaces.filter(s => !(s.flags & JA.G2SURFACEFLAG_ISBOLT)).map(s => s.name + ',' + s.shader).join('\n') + '\n');

			const height = meshes.reduce((h, m) => { for (let i = 2; i < m.mesh.positions.length; i += 3) h = Math.max(h, m.mesh.positions[i]); return h; }, 0);
			const npc = [
				'wow_' + this.name,
				'{',
				'\tplayerModel\twow_' + this.name,
				'\theight\t\t' + Math.max(16, Math.round(height)),
				'\tcrouchheight\t' + Math.max(12, Math.round(height * 0.6)),
				'\twidth\t\t' + Math.max(8, Math.round(height * 0.25)),
				'\tclass\t\tCLASS_PRISONER',
				'\tplayerTeam\tNPCTEAM_NEUTRAL',
				'\tenemyTeam\tNPCTEAM_NEUTRAL',
				'\thealth\t\t100',
				'\twalkSpeed\t55',
				'\trunSpeed\t200',
				'}',
				''
			].join('\n');
			await this.write_file('ext_data/npcs/wow_' + this.name + '.npc', npc);

			result.model = model_path;
			result.skeleton = gla_name + '.gla';
			result.bones = bones.length;
			result.frames = anim.numFrames;
			result.surfaces = surfaces.length;
			result.animations = anim.sequences.map(s => ({ wowAnimation: s.id, firstFrame: s.start, frames: s.count, names: s.names.map(n => n.name) }));
			result.npc = 'wow_' + this.name;
		}

		// particle and ribbon emitters
		const fx = convert_effects(m2, {
			name: this.name,
			kind: this.kind,
			axes: this.axes,
			scale: this.scale,
			resolve_texture: (i) => this.resolve_texture(i),
			export_texture: (id) => this.export_texture(id),
			export_texture_cells: (id, rows, cols) => this.export_texture_cells(id, rows, cols),
			texture_mean: (id) => this.texture_mean(id),
			export_sprite_texture: (ids, o) => this.export_sprite_texture(ids, o),
			emitter_frame: (position, bone) => this.emitter_frame(position, bone),
			ribbon_path: (position, bone) => this.ribbon_path(position, bone),
			origin: this.kind === 'weapon' ? [0, 0, this.saber.bladeStart] : [0, 0, 0],
			bolt: this.kind === 'weapon' ? '*blade1' : null,
			particleColors: this.particleColors,
			bloom: core.view.config.jaEffectsBloom === true,
			issue: (t) => this.issue(t)
		});

		const effects = await fx;
		for (const f of effects.files)
			await this.write_file(f.path, f.data);

		// both versions are exported: the .efx for the original game, and next to the model
		// the full WoW emitter data (.m2fx) for an engine that plays it exactly
		const native_parts = [];
		if (effects.native)
			native_parts.push(effects.native);

		// camera-facing sections of a weapon ride on its effect part (one is made if the weapon has no emitters)
		if (this.weapon_billboards?.length) {
			if (native_parts.length === 0) {
				native_parts.push({
					particles: [], ribbons: [], exactShaders: [], frames: [],
					globalSequences: Array.from(m2.globalLoops ?? []),
					game: { scale: this.scale, axes: this.axes, origin: [0, 0, this.saber.bladeStart], bolt: '*blade1', kind: this.kind, vanillaEffect: null }
				});
			}

			native_parts[0].billboards = this.weapon_billboards;
		}

		this.native_parts = native_parts;

		for (const sh of effects.shaders)
			this.fx_shaders = (this.fx_shaders ?? []).concat(sh);

		this.fx_shaders_native = (this.fx_shaders_native ?? []).concat(effects.nativeShaders ?? []);

		result.effects = effects.summary;

		// effects of worn equipment: one effect file per piece, to be played at its bolt
		result.equipment = this.equipment_report;
		result.equipmentEffects = [];
		for (const { eq, src, attachment } of this.equipment_effects ?? []) {
			this.src = src;
			const off = attachment ? mul_axes(this.axes, attachment.position[0], attachment.position[2], -attachment.position[1]).map(v => v * this.scale) : [0, 0, 0];
			const eq_fx = await convert_effects(eq.m2, {
				particleColors: eq.renderer?.particle_colors ?? null,
				name: (this.name.slice(0, 12) + '_' + slug(eq.name, 14)),
				kind: this.kind,
				axes: this.axes,
				scale: this.scale,
				resolve_texture: (i) => this.resolve_texture(i),
				export_texture: (id) => this.export_texture(id),
				export_texture_cells: (id, rows, cols) => this.export_texture_cells(id, rows, cols),
				texture_mean: (id) => this.texture_mean(id),
				export_sprite_texture: (ids, o) => this.export_sprite_texture(ids, o),
				emitter_frame: (position, bone) => this.emitter_frame(position, bone),
				origin: off.map(v => -v),
				bolt: attachment ? '*att_' + eq.attachmentId : null,
				bloom: core.view.config.jaEffectsBloom === true,
				issue: (t) => this.issue(eq.name + ': ' + t)
			});

			if (eq_fx.native) {
				eq_fx.native.game.piece = eq.name;
				// (the runtime places a part at its bolt; emitter positions stay in the piece's own space)
				if (attachment)
					eq_fx.native.game.origin = [0, 0, 0];
				eq_fx.native.game.bone = attachment ? attachment.bone + 1 : null;
				eq_fx.native.game.offset = off;
				this.native_parts.push(eq_fx.native);
			}

			this.src = main_src;
			for (const f of eq_fx.files)
				await this.write_file(f.path, f.data);

			this.fx_shaders = (this.fx_shaders ?? []).concat(eq_fx.shaders);
			this.fx_shaders_native = (this.fx_shaders_native ?? []).concat(eq_fx.nativeShaders ?? []);
			if (eq_fx.summary.effect) {
				result.equipmentEffects.push({ piece: eq.name, effect: eq_fx.summary.effect, bolt: attachment ? '*att_' + eq.attachmentId : null, playEveryMs: eq_fx.summary.playEveryMs, converted: eq_fx.summary.converted, skipped: eq_fx.summary.skipped.length });
				this.issue(eq.name + ': its effect ' + eq_fx.summary.effect + ' is written, but the original game cannot attach a looping effect to a model part; it is not shown until an engine extension plays it');
			}
		}

		if (this.kind === 'weapon') {
			const s = this.saber;
			// how WoW wears it, so the game can holster it in WoW's place (read by NicJK; the stock game warns and skips these)
			const worn = await weapon_item_info(this.fileDataID, this.fileName);
			result.worn = worn;
			const sab = [
				s.name,
				'{',
				// the name shown in the game: the WoW item's (a model file may be named after another weapon:
				// sword_2h_ashbringer02 in blue is Thunderfury)
				'\tname\t\t"' + (worn.item ? worn.item.replace(/"/g, "'") : this.name) + '"',
				'\tsaberType\t' + (s.staff ? 'SABER_STAFF' : 'SABER_SINGLE'),
				'\tsaberModel\t"' + result.model + '"',
				...(s.staff ? ['\tnumBlades\t2'] : []),
				'\tsaberLength\t' + Math.round(s.bladeLength),
				'\tsaberRadius\t1.5',
				'\tnoBlade\t\t1',
				...(s.staff ? ['\tnoBlade2\t1'] : []),
				'\tnoDlight\t1',
				'\tnoWallMarks\t1',
				'\tnoClashFlare\t1',
				'\ttrailStyle\t2',
				// a sword, not a lightsaber: no hum or ignition, not thrown, and the sounds of the game's own sword (the
				// Sith sword plays sword/swing1-4, stab1-4 and fall1-6; a saber file holds three of each, the spin the fourth)
				'\tsoundOn\t\t"sound/weapons/sword/draw1.mp3"',
				'\tspinSound\t"sound/weapons/sword/swing4.mp3"',
				'\tsoundLoop\t"' + SILENT_SOUND + '"',
				'\tsoundOff\t"sound/weapons/sword/catch.mp3"',
				...[1, 2, 3].map(n => '\tswingSound' + n + '\t"sound/weapons/sword/swing' + n + '.mp3"'),
				...[1, 2, 3].map(n => '\thitSound' + n + '\t"sound/weapons/sword/stab' + n + '.mp3"'),
				...[1, 2, 3].map(n => '\tblockSound' + n + '\t"sound/weapons/sword/fall' + n + '.mp3"'),
				...[1, 2, 3].map(n => '\tbounceSound' + n + '\t"sound/weapons/sword/fall' + (n + 3) + '.mp3"'),
				'\tthrowable\t0',
				'\tholsterPlace\t' + (SHEATHE_BACK.has(worn.sheathe) ? 'HOLSTER_BACK' : 'HOLSTER_HIPS'),
				'\twowHands\t' + worn.hands,
				'\twowSheathe\t' + worn.sheathe,
				// what turns the hilt's root back to the WoW model's own axes and origin (3x4, rows), for a hilt hung
				// at a WoW sheath frame by a root override: the grip and staff shift are in the mesh of a rigid weapon,
				// in the replaced root bone of a skeletal one
				'\twowUnGrip\t"' + (this.weapon_skeletal ? [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]
					: [0, 1, 2].flatMap(r => [WEAPON_GRIP[0][r], WEAPON_GRIP[1][r], WEAPON_GRIP[2][r], r === 2 ? -(s.shift ?? 0) : 0])).map(v => +v.toFixed(5)).join(' ') + '"',
				...(s.staff ? ['\tsaberStyle\tstaff', '\tsingleBladeStyle\tmedium', '\ttwoHanded\t1'] : ['\tsaberStyle\tmedium'])
			];

			if (effects.bladeEffect)
				sab.push('\tbladeEffect\t"' + effects.bladeEffect + '"');

			sab.push('}', '');
			await this.write_file('ext_data/sabers/' + s.name + '.sab', sab.join('\n'));
			await this.write_file(SILENT_SOUND, silent_wav());
		}

		// the second UV set of every surface, for layers WoW draws with it (read by the NicJK renderer)
		if (this.needs_uv2 && this.glm_surfaces && /\.glm$/.test(result.model ?? '')) {
			const uv2_path = result.model.replace(/\.glm$/, '.uv2');
			await this.write_file(uv2_path, this.uv2_file(this.glm_surfaces));
			result.secondUVs = uv2_path;
		}

		if (this.native_parts.length > 0 || this.weapon_anim) {
			const m2fx = result.model.replace(/\.(glm|md3)$/, '.m2fx');
			await this.write_file(m2fx, m2fx_text(this.native_parts, this.weapon_anim));
			result.nativeEffects = { file: m2fx, parts: this.native_parts.length, emitters: this.native_parts.reduce((n, p) => n + p.particles.length + p.ribbons.length, 0) };
		}

		let shader_text = this.shader_text();
		if (this.fx_shaders?.length)
			shader_text += '\n' + this.fx_shaders.join('\n');

		await this.write_file('shaders/wow_' + this.name + '.shader', shader_text);

		// the exact version of layered materials, for NicJK
		if (this.shaders.some(sh => sh.stages.some(st => st.layer || st.pulse)) || this.fx_shaders_native?.length) {
			let native_text = this.shader_text(true);
			if (this.fx_shaders?.length)
				native_text += '\n' + this.fx_shaders.join('\n');

			if (this.fx_shaders_native?.length)
				native_text += '\n' + this.fx_shaders_native.join('\n');

			await this.write_file('shaders/wow_' + this.name + '.mtr', native_text);
			result.nativeMaterials = 'shaders/wow_' + this.name + '.mtr';
		}

		result.winding = this.winding;
		result.scale = this.scale;
		result.files = this.files;
		result.issues = this.issues;
		await this.write_file('wow_' + this.name + '_report.json', JSON.stringify(result, null, '\t'));
		return result;
	}
}

module.exports = JAExporter;
