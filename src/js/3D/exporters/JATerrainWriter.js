/*!
	wow.export (https://github.com/Kruithne/wow.export)
	License: MIT
 */

// WoW's own terrain texturing for NicJK's tworld renderer (r_tworldWoWTerrain): instead of one baked texture per
// 533-yard tile, the ground is drawn the way WoW and the map viewer draw it (src/shaders/mpv_terrain_full.fragment):
// per map chunk up to eight tiling ground textures, each repeated chunk_uv * (8 / layer scale), weighted by the
// chunk's alpha maps (layer 0 = 1 - the others), blended by WoW's height blend (the alpha of each texture's _h height
// texture, times its height scale plus its height offset; MTXP), times the vertex colour (MCCV) x 2.
//
// Written next to the map (all read by the renderer only when r_tworldWoWTerrain is on; an older renderer ignores
// them and keeps drawing the baked tile textures, which stay the materials' own textures and the far distance):
//
//   <texture dir>/terrain/atlas.dds   every ground texture of the map at its own resolution, DXT5 (BC3): rgb the
//                                     diffuse texture, a its height (the _h texture's alpha; the diffuse alpha where
//                                     there is none). Each texture sits in a cell with a border of max(64, size / 4)
//                                     texels filled with its own wrapped-around content, at every mip level (WoW's
//                                     own mips from the BLP), so a filtered lookup near an edge sees the texture
//                                     repeat and never its neighbour. Cells start on multiples of 128 texels; six mip
//                                     levels.
//   <texture dir>/terrain/a_<x>_<y>   per tile: the alpha maps, 64 x 64 texels per chunk, chunk i at column i % 16 and
//                                     row i / 16 (as wow.export's own alpha map export lays them out); RGBA = layers
//                                     1-4, a second 1024 x 1024 half on the right for layers 5-7 (2048 wide).
//   <texture dir>/terrain/t_<x>_<y>   per tile: 128 x 32 table. Rows 0-15 (chunk row x), texel y * 8 + layer: r = the
//                                     layer's ground material (255 = no layer). Rows 16-31: per ground material m the
//                                     texels 2m and 2m + 1 (16-bit values low byte first):
//                                       [ cell x / 128, cell y / 128, log2 texture size, log2 layer scale ]
//                                       [ height scale * 1024 + 32768, height offset * 1024 + 32768 ]
//   maps/<name>.twterrain             binary, little-endian:
//                                       'TWTR', u32 version (1), u32 meshes of the world file, u32 vertexes of the
//                                       world file, u32 materials, u32 terrain meshes, char atlas[64]
//                                       materials: { u32 material index, char table[64], char alpha[64] }
//                                       meshes:    { u32 mesh index, u32 vertexes, then per vertex: f32 u, f32 v (the
//                                                  chunk's place: 2 * chunk column + the chunk's own u, 2 * chunk row +
//                                                  its own v), u8 r, g, b (MCCV), u8 1 }
//
// Image paths have no extension (the game finds the .dds / .png).

const fsp = require('fs').promises;
const path = require('path');
const PNGWriter = require('../../png-writer');
const { read_obj } = require('./JAMapBuilder');

const TILE_SIZE = (51200 / 3) / 32;
const CHUNK_SIZE = TILE_SIZE / 16;
const UNIT_SIZE = CHUNK_SIZE / 8;
const UNIT_SIZE_HALF = UNIT_SIZE / 2;
const ATLAS_LEVELS = 6;

/** Row, column and short-row flag of the 145 vertexes of a map chunk (9 / 8 alternating rows). */
const CHUNK_VERTEX = (() => {
	const out = [];
	for (let row = 0; row < 17; row++) {
		const short = row % 2 === 1;
		for (let col = 0; col < (short ? 8 : 9); col++)
			out.push({ row, col, short });
	}
	return out;
})();

const gutter_of = (size) => Math.max(64, size / 4);

// ---------------------------------------------------------------------------------------------------------------------
// DXT5 (BC3) encoder: colour endpoints along the block's principal axis (exact for blocks that were DXT before),
// alpha endpoints at its minimum and maximum (eight-value mode).

function encode_bc3(rgba, w, h) {
	const out = new Uint8Array((w / 4) * (h / 4) * 16);
	const px = new Float32Array(48), al = new Uint8Array(16);
	let o = 0;
	for (let by = 0; by < h; by += 4) {
		for (let bx = 0; bx < w; bx += 4) {
			let k = 0;
			for (let y = 0; y < 4; y++) {
				let s = ((by + y) * w + bx) * 4;
				for (let x = 0; x < 4; x++, k++, s += 4) {
					px[k * 3] = rgba[s]; px[k * 3 + 1] = rgba[s + 1]; px[k * 3 + 2] = rgba[s + 2];
					al[k] = rgba[s + 3];
				}
			}
			encode_alpha(al, out, o);
			encode_color(px, out, o + 8);
			o += 16;
		}
	}
	return out;
}

function encode_alpha(al, out, o) {
	let lo = 255, hi = 0;
	for (let i = 0; i < 16; i++) {
		if (al[i] < lo) lo = al[i];
		if (al[i] > hi) hi = al[i];
	}
	out[o] = hi; out[o + 1] = lo;
	// palette (a0 > a1): a0, a1, (6 a0 + a1) / 7 .. (a0 + 6 a1) / 7
	const pal = [hi, lo];
	for (let k = 1; k < 7; k++)
		pal.push(Math.floor(((7 - k) * hi + k * lo) / 7));
	// 3-bit indexes, pixel 0 lowest: pixels 0-7 in the first three bytes, 8-15 in the next three
	const bits = [0, 0];
	if (hi !== lo) {
		for (let i = 0; i < 16; i++) {
			let best = 0, bd = 1e9;
			for (let c = 0; c < 8; c++) {
				const d = Math.abs(pal[c] - al[i]);
				if (d < bd) { bd = d; best = c; }
			}
			bits[i >> 3] |= best << (3 * (i & 7));
		}
	}
	for (let b = 0; b < 3; b++) {
		out[o + 2 + b] = (bits[0] >> (8 * b)) & 255;
		out[o + 5 + b] = (bits[1] >> (8 * b)) & 255;
	}
}

const to565 = (r, g, b) => ((Math.round(r * 31 / 255) & 31) << 11) | ((Math.round(g * 63 / 255) & 63) << 5) | (Math.round(b * 31 / 255) & 31);
const from565 = (c) => [((c >> 11) & 31) * 255 / 31, ((c >> 5) & 63) * 255 / 63, (c & 31) * 255 / 31];

function encode_color(px, out, o) {
	// mean and covariance
	let mr = 0, mg = 0, mb = 0;
	for (let i = 0; i < 16; i++) { mr += px[i * 3]; mg += px[i * 3 + 1]; mb += px[i * 3 + 2]; }
	mr /= 16; mg /= 16; mb /= 16;
	let rr = 0, rg = 0, rb = 0, gg = 0, gb = 0, bb = 0;
	for (let i = 0; i < 16; i++) {
		const r = px[i * 3] - mr, g = px[i * 3 + 1] - mg, b = px[i * 3 + 2] - mb;
		rr += r * r; rg += r * g; rb += r * b; gg += g * g; gb += g * b; bb += b * b;
	}
	// principal axis by power iteration
	let ax = [1, 1, 1];
	for (let it = 0; it < 6; it++) {
		const n = [rr * ax[0] + rg * ax[1] + rb * ax[2], rg * ax[0] + gg * ax[1] + gb * ax[2], rb * ax[0] + gb * ax[1] + bb * ax[2]];
		const l = Math.hypot(n[0], n[1], n[2]);
		if (l < 1e-6)
			break;
		ax = [n[0] / l, n[1] / l, n[2] / l];
	}
	let lo = Infinity, hi = -Infinity, il = 0, ih = 0;
	for (let i = 0; i < 16; i++) {
		const p = px[i * 3] * ax[0] + px[i * 3 + 1] * ax[1] + px[i * 3 + 2] * ax[2];
		if (p < lo) { lo = p; il = i; }
		if (p > hi) { hi = p; ih = i; }
	}
	let c0 = to565(px[ih * 3], px[ih * 3 + 1], px[ih * 3 + 2]);
	let c1 = to565(px[il * 3], px[il * 3 + 1], px[il * 3 + 2]);
	if (c0 < c1)
		[c0, c1] = [c1, c0];
	let idx = 0;
	if (c0 !== c1) {
		const e0 = from565(c0), e1 = from565(c1);
		const pal = [e0, e1, e0.map((v, k) => (2 * v + e1[k]) / 3), e0.map((v, k) => (v + 2 * e1[k]) / 3)];
		for (let i = 0; i < 16; i++) {
			let best = 0, bd = Infinity;
			for (let c = 0; c < 4; c++) {
				const dr = pal[c][0] - px[i * 3], dg = pal[c][1] - px[i * 3 + 1], db = pal[c][2] - px[i * 3 + 2];
				const d = dr * dr + dg * dg + db * db;
				if (d < bd) { bd = d; best = c; }
			}
			idx |= best << (2 * i);
		}
	}
	out[o] = c0 & 255; out[o + 1] = c0 >> 8; out[o + 2] = c1 & 255; out[o + 3] = c1 >> 8;
	out[o + 4] = idx & 255; out[o + 5] = (idx >>> 8) & 255; out[o + 6] = (idx >>> 16) & 255; out[o + 7] = (idx >>> 24) & 255;
}

/** A DDS file (classic header, DXT5) from its mip levels' BC3 data. */
function dds_dxt5(width, height, levels) {
	const hdr = Buffer.alloc(128);
	hdr.write('DDS ', 0, 'latin1');
	hdr.writeUInt32LE(124, 4);
	hdr.writeUInt32LE(0x1 | 0x2 | 0x4 | 0x1000 | 0x20000 | 0x80000, 8);
	hdr.writeUInt32LE(height, 12);
	hdr.writeUInt32LE(width, 16);
	hdr.writeUInt32LE(levels[0].length, 20);
	hdr.writeUInt32LE(levels.length, 28);
	hdr.writeUInt32LE(32, 76);
	hdr.writeUInt32LE(0x4, 80);
	hdr.write('DXT5', 84, 'latin1');
	hdr.writeUInt32LE(0x1000 | 0x400000 | 0x8, 108);
	return Buffer.concat([hdr, ...levels.map(l => Buffer.from(l.buffer, l.byteOffset, l.length))]);
}

// ---------------------------------------------------------------------------------------------------------------------

/** RGBA square image of size s x s from rgba (w x h), nearest texel. */
function resample(rgba, w, h, s) {
	if (w === s && h === s)
		return rgba;
	const out = new Uint8Array(s * s * 4);
	for (let y = 0; y < s; y++)
		for (let x = 0; x < s; x++) {
			const sx = Math.min(w - 1, Math.floor((x + 0.5) * w / s)), sy = Math.min(h - 1, Math.floor((y + 0.5) * h / s));
			out.set(rgba.subarray((sy * w + sx) * 4, (sy * w + sx) * 4 + 4), (y * s + x) * 4);
		}
	return out;
}

/** Half size by a 2 x 2 box. */
function half(rgba, s) {
	const t = s >> 1, out = new Uint8Array(t * t * 4);
	for (let y = 0; y < t; y++)
		for (let x = 0; x < t; x++)
			for (let c = 0; c < 4; c++) {
				const a = ((2 * y) * s + 2 * x) * 4 + c, b = a + s * 4;
				out[(y * t + x) * 4 + c] = (rgba[a] + rgba[a + 4] + rgba[b] + rgba[b + 4] + 2) >> 2;
			}
	return out;
}

/** The mip levels (0 .. ATLAS_LEVELS - 1) of one BLP as RGBA, size s >> level, or null where it has none. */
function blp_levels(blp, s) {
	const out = [];
	let prev = null;
	for (let l = 0; l < ATLAS_LEVELS; l++) {
		const ls = Math.max(1, s >> l);
		let img = null;
		if (l < (blp.mapCount ?? 1)) {
			try {
				const data = blp.toUInt8Array(l);
				img = resample(data, blp.scaledWidth, blp.scaledHeight, ls);
			} catch (e) {
				img = null;
			}
		}
		if (!img && prev && ls * 2 === Math.max(1, s >> (l - 1)))
			img = half(prev, ls * 2);
		if (!img)
			img = new Uint8Array(ls * ls * 4).fill(128);
		out.push(img);
		prev = img;
	}
	return out;
}

/**
 * Write the map's WoW terrain files for a JATWorldBuilder after build() made its meshes (b.meshes with kind
 * 'terrain', their OBJ position per vertex in vidx) and materials. Returns a short report, or null when the game
 * data is not open.
 */
async function write_terrain(b) {
	const core = require('../../core');
	if (!core.view?.casc)
		return null;
	const ADTLoader = require('../loaders/ADTLoader');
	const WDTLoader = require('../loaders/WDTLoader');
	const BLPFile = require('../../casc/blp');
	const casc = core.view.casc;
	const map_dir = path.basename(b.dir).toLowerCase();
	const prefix = 'world/maps/' + map_dir + '/' + map_dir;
	const wdt = new WDTLoader(await casc.getFileByName(prefix + '.wdt'));
	wdt.load();
	const has_height = (wdt.flags & 0x80) === 0x80;

	const tdir = b.texture_dir + '/terrain';
	const textures = new Map();		// "diffuse:height" -> { did, hid, index }
	const ground = new Map();		// "texture:scale:hs:ho" -> { tex, scale_log2, hs, ho, index }
	const tiles = [];
	const report = { tiles: 0, textures: 0, materials: 0, alphaBytes: 0, issues: [] };

	const nmesh = b.meshes.length;
	let world_verts = 0;
	const first_vert = [];
	for (const m of b.meshes) {
		first_vert.push(world_verts);
		world_verts += m.verts.length / 8;
	}

	for (let mi = 0; mi < nmesh; mi++) {
		const mesh = b.meshes[mi];
		if (mesh.kind !== 'terrain' || !mesh.vidx)
			continue;
		const m = /adt_(\d+)_(\d+)\.obj$/i.exec(mesh.file);
		if (!m)
			continue;
		const tile_id = m[1] + '_' + m[2];
		let root, tex;
		try {
			root = new ADTLoader(await casc.getFileByName(prefix + '_' + tile_id + '.adt'));
			root.loadRoot();
			tex = new ADTLoader(await casc.getFileByName(prefix + '_' + tile_id + '_tex0.adt'));
			tex.loadTex(wdt);
		} catch (e) {
			report.issues.push(tile_id + ': ' + e.message);
			continue;
		}

		// the OBJ's positions are the ADT's vertexes in order, without those only holes used: match them
		const obj = await read_obj(mesh.file);
		const nobj = obj.positions.length / 3;
		const orig = new Int32Array(nobj).fill(-1);
		{
			let j = 0;
			const total = 256 * 145;
			for (let k = 0; k < nobj && j < total; k++) {
				const qx = obj.positions[k * 3], qy = obj.positions[k * 3 + 1], qz = obj.positions[k * 3 + 2];
				for (; j < total; j++) {
					const chunk = root.chunks[(j / 145) | 0], cv = CHUNK_VERTEX[j % 145];
					let vx = chunk.position[1] - cv.col * UNIT_SIZE;
					if (cv.short)
						vx -= UNIT_SIZE_HALF;
					const vy = chunk.vertices[j % 145] + chunk.position[2];
					const vz = chunk.position[0] - cv.row * UNIT_SIZE_HALF;
					if (Math.abs(vx - qx) < 1e-3 && Math.abs(vy - qy) < 1e-3 && Math.abs(vz - qz) < 1e-3)
						break;
				}
				if (j < total)
					orig[k] = j++;
			}
		}
		if (orig.some(v => v < 0)) {
			report.issues.push(tile_id + ': terrain vertexes not matched to the ADT');
			continue;
		}

		// the chunks' layers: ground material per layer
		const dids = tex.diffuseTextureFileDataIDs ?? [], hids = tex.heightTextureFileDataIDs ?? [], params = tex.texParams ?? [];
		const ground_of = (tid) => {
			const did = dids[tid] ?? 0;
			if (!(did > 0))
				return -1;
			const hid = has_height ? (hids[tid] ?? 0) : 0;
			const tkey = did + ':' + (hid > 0 ? hid : 0);
			let t = textures.get(tkey);
			if (!t)
				textures.set(tkey, t = { did, hid: hid > 0 ? hid : 0, index: textures.size });
			const p = params[tid];
			const scale_log2 = p ? (p.flags & 0xF0) >> 4 : 0;
			const hs = (has_height && p) ? p.height : 0, ho = (has_height && p) ? p.offset : 1;
			const gkey = t.index + ':' + scale_log2 + ':' + hs + ':' + ho;
			let g = ground.get(gkey);
			if (!g)
				ground.set(gkey, g = { tex: t, scale_log2, hs, ho, index: ground.size });
			return g.index;
		};
		const table = new Int16Array(256 * 8).fill(-1);
		let max_layers = 0;
		for (let c = 0; c < 256; c++) {
			const layers = tex.texChunks[c]?.layers ?? [];
			const n = Math.min(layers.length, 8);
			max_layers = Math.max(max_layers, n);
			for (let l = 0; l < n; l++) {
				let gi = ground_of(layers[l].textureId);
				if (gi < 0)
					gi = l > 0 ? table[c * 8] : -1;		// (no texture: the map viewer samples its first slot)
				table[c * 8 + l] = gi;
			}
		}

		// the alpha maps: 64 x 64 per chunk, the last row and column repeated where the ADT stores 63 x 63
		const aw = max_layers > 5 ? 2048 : 1024;
		const alpha = new PNGWriter(aw, 1024);
		const ap = alpha.getPixelData();
		ap.fill(0);
		for (let c = 0; c < 256; c++) {
			const tc = tex.texChunks[c];
			const al = tc?.alphaLayers ?? [];
			const fix = !(root.chunks[c].flags & (1 << 15));
			const cx = (c % 16) * 64, cy = ((c / 16) | 0) * 64;
			for (let l = 1; l < Math.min(al.length, 8); l++) {
				const layer = al[l];
				if (!layer)
					continue;
				const ox = l > 4 ? 1024 : 0, ch = (l - 1) % 4;
				for (let t = 0; t < 64; t++)
					for (let s = 0; s < 64; s++) {
						let st = s, tt = t;
						if (fix) {
							st = Math.min(s, 62);
							tt = Math.min(t, 62);
						}
						ap[((cy + t) * aw + ox + cx + s) * 4 + ch] = layer[tt * 64 + st];
					}
			}
		}

		// per vertex: the chunk's place and its MCCV (stored blue, green, red, alpha), as the bake reads it
		const nv = mesh.verts.length / 8;
		const vdata = Buffer.alloc(nv * 12);
		for (let v = 0; v < nv; v++) {
			const j = orig[mesh.vidx[v]];
			const c = (j / 145) | 0, idx = j % 145, cv = CHUNK_VERTEX[idx];
			const x = (c / 16) | 0, y = c % 16;
			const col_frac = cv.short ? (cv.col + 0.5) / 8 : cv.col / 8;
			vdata.writeFloatLE(2 * y + col_frac, v * 12);
			vdata.writeFloatLE(2 * x + cv.row / 16, v * 12 + 4);
			const sh = root.chunks[c].vertexShading?.[idx];
			vdata[v * 12 + 8] = sh ? sh.b : 127;
			vdata[v * 12 + 9] = sh ? sh.g : 127;
			vdata[v * 12 + 10] = sh ? sh.r : 127;
			vdata[v * 12 + 11] = 1;
		}

		const mats = [...new Set(mesh.subs.map(s => s.material))];
		tiles.push({ mesh: mi, tile_id, table, alpha, aw, vdata, nv, mats });
	}
	if (tiles.length === 0)
		return report;
	if (ground.size > 255) {
		report.issues.push('more than 255 ground materials: WoW terrain not written');
		return report;
	}

	// the atlas: cells of size + 2 gutters, packed in shelves, origins on multiples of 128
	const cells = [];
	for (const t of textures.values()) {
		const blp = new BLPFile(await casc.getFile(t.did));
		const hblp = t.hid > 0 ? new BLPFile(await casc.getFile(t.hid)) : null;
		let s = 1;
		while (s < Math.max(blp.width, blp.height))
			s <<= 1;
		s = Math.min(Math.max(s, 64), 2048);
		const g = gutter_of(s);
		t.cell = { s, g, size: s + 2 * g, blp, hblp };
		cells.push(t);
	}
	const area = cells.reduce((a, t) => a + t.cell.size * t.cell.size, 0);
	const max_cell = Math.max(...cells.map(t => t.cell.size));
	let W = Math.max(max_cell, Math.round(Math.sqrt(area) / max_cell) * max_cell);
	W = Math.ceil(W / 128) * 128;
	cells.sort((a, b2) => b2.cell.size - a.cell.size);
	let sx = 0, sy = 0, shelf = 0;
	for (const t of cells) {
		if (sx + t.cell.size > W) {
			sy += shelf;
			sx = 0;
			shelf = 0;
		}
		t.cell.x = sx;
		t.cell.y = sy;
		sx += t.cell.size;
		shelf = Math.max(shelf, t.cell.size);
	}
	const H = Math.ceil((sy + shelf) / 128) * 128;
	if (W > 16384 || H > 16384) {
		report.issues.push('terrain atlas ' + W + ' x ' + H + ' is over 16384: WoW terrain not written');
		return report;
	}

	const levels = [];
	const per_tex = cells.map(t => ({ t, d: blp_levels(t.cell.blp, t.cell.s), h: t.cell.hblp ? blp_levels(t.cell.hblp, t.cell.s) : null }));
	for (let l = 0; l < ATLAS_LEVELS; l++) {
		const w = W >> l, h = H >> l;
		const img = new Uint8Array(w * h * 4);
		for (const { t, d, h: hl } of per_tex) {
			const s = t.cell.s >> l, g = t.cell.g >> l, ox = t.cell.x >> l, oy = t.cell.y >> l, size = s + 2 * g;
			if (s < 1)
				continue;
			const dl = d[l], hgt = hl ? hl[l] : null;
			for (let y = 0; y < size; y++) {
				const ty = ((y - g) % s + s) % s;
				for (let x = 0; x < size; x++) {
					const tx = ((x - g) % s + s) % s;
					const si = (ty * s + tx) * 4, di = ((oy + y) * w + ox + x) * 4;
					img[di] = dl[si]; img[di + 1] = dl[si + 1]; img[di + 2] = dl[si + 2];
					img[di + 3] = hgt ? hgt[si + 3] : dl[si + 3];
				}
			}
		}
		levels.push(encode_bc3(img, w, h));
	}
	const atlas_dds = dds_dxt5(W, H, levels);
	await b.write(tdir + '/atlas.dds', atlas_dds);
	report.atlas = { width: W, height: H, bytes: atlas_dds.length };

	// per tile: alpha maps and the table
	const gl = [...ground.values()];
	const mat_lines = [];
	for (const t of tiles) {
		const tbl = new PNGWriter(128, 32);
		const tp = tbl.getPixelData();
		tp.fill(0);
		for (let c = 0; c < 256; c++) {
			const x = (c / 16) | 0, y = c % 16;
			for (let l = 0; l < 8; l++) {
				const gi = t.table[c * 8 + l];
				tp[(x * 128 + y * 8 + l) * 4] = gi < 0 ? 255 : gi;
			}
		}
		const fix16 = (v) => Math.min(65535, Math.max(0, Math.round(v * 1024 + 32768)));
		for (const g of gl) {
			const i0 = g.index * 2, i1 = i0 + 1;
			const at = (i) => ((16 + (i >> 7)) * 128 + (i & 127)) * 4;
			const a = at(i0), c2 = at(i1);
			tp[a] = g.tex.cell.x / 128; tp[a + 1] = g.tex.cell.y / 128; tp[a + 2] = Math.log2(g.tex.cell.s); tp[a + 3] = g.scale_log2;
			const hs = fix16(g.hs), ho = fix16(g.ho);
			tp[c2] = hs & 255; tp[c2 + 1] = hs >> 8; tp[c2 + 2] = ho & 255; tp[c2 + 3] = ho >> 8;
		}
		const tname = tdir + '/t_' + t.tile_id, aname = tdir + '/a_' + t.tile_id;
		for (const [img, name] of [[tbl, tname], [t.alpha, aname]]) {
			const full = path.join(b.game, name + '.png');
			await fsp.mkdir(path.dirname(full), { recursive: true });
			await img.write(full);
			b.files.push(name + '.png');
		}
		report.alphaBytes += t.aw * 1024 * 4;
		for (const mat of t.mats)
			mat_lines.push({ mat, tname, aname });
		report.tiles++;
	}

	// maps/<name>.twterrain
	const name64 = (s) => { const n = Buffer.alloc(64); n.write(s.slice(0, 63), 0, 'latin1'); return n; };
	const parts = [];
	const head = Buffer.alloc(24);
	head.write('TWTR', 0, 'latin1');
	head.writeUInt32LE(1, 4); head.writeUInt32LE(nmesh, 8); head.writeUInt32LE(world_verts, 12);
	head.writeUInt32LE(mat_lines.length, 16); head.writeUInt32LE(tiles.length, 20);
	parts.push(head, name64(tdir + '/atlas'));
	for (const l of mat_lines) {
		const u = Buffer.alloc(4);
		u.writeUInt32LE(l.mat, 0);
		parts.push(u, name64(l.tname), name64(l.aname));
	}
	for (const t of tiles) {
		const u = Buffer.alloc(8);
		u.writeUInt32LE(t.mesh, 0); u.writeUInt32LE(t.nv, 4);
		parts.push(u, t.vdata);
	}
	await b.write('maps/' + b.name + '.twterrain', Buffer.concat(parts));
	report.textures = textures.size;
	report.materials = ground.size;
	return report;
}

module.exports = { write_terrain, encode_bc3, dds_dxt5, CHUNK_VERTEX };
