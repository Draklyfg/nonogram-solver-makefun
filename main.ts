// Nonogram solver. Cached line DP deduction + propagation everywhere.
// Small/medium: probing inside a backtracking search (proofs and branch
// merges are sound; only true branches recurse). Large: cavity belief
// propagation marginals ONLY order a propagation-backed DFS (never fix
// cells outright); probing search is the last fallback. Deterministic: no clock,
// no unseeded randomness. One work counter governs the whole set, with
// per-puzzle caps reserving a floor for puzzles not yet attempted.
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';

const IN = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR || '/output';

let W = 0;                  // deterministic work spent, whole set
const WMAX = 18000000;      // global work cap (calibrated: worst set < 30 s)

// ---------- line deduction: DP automaton over placements, cached ----------
const cache = new Map();
function deduce(clue, pat, n) {
  // pat: Int8Array(n) of -1 unknown / 0 empty / 1 filled.
  // Returns null on contradiction, else Int8Array of forced values.
  let key = clue.join(',') + '|';
  for (let i = 0; i < n; i++) key += pat[i] + 1;
  const hit = cache.get(key);
  if (hit !== undefined) { W += 2; return hit; }
  W += n + 8;
  const nb = clue.length;
  let res = null;
  if (nb === 0) {
    res = new Int8Array(n);
    for (let i = 0; i < n; i++) if (pat[i] === 1) { res = null; break; }
  } else {
    let L = 0;
    for (const c of clue) if (c > L) L = c;
    const S = (nb + 1) * (L + 1);
    const idx = (b, r) => b * (L + 1) + r;
    const t0 = new Int32Array(S).fill(-1), t1 = new Int32Array(S).fill(-1);
    for (let b = 0; b <= nb; b++) for (let r = 0; r <= L; r++) {
      if (r > 0 && (b >= nb || r > clue[b])) continue;
      const s = idx(b, r);
      if (r === 0) t0[s] = s;
      else if (r === clue[b]) t0[s] = idx(b + 1, 0);
      if (b < nb && r < clue[b]) t1[s] = idx(b, r + 1);
    }
    const F = new Uint8Array((n + 1) * S), B = new Uint8Array((n + 1) * S);
    F[idx(0, 0)] = 1;
    for (let i = 0; i < n; i++) {
      const fi = i * S, fj = (i + 1) * S, kv = pat[i];
      for (let s = 0; s < S; s++) if (F[fi + s]) {
        if (kv !== 1 && t0[s] >= 0) F[fj + t0[s]] = 1;
        if (kv !== 0 && t1[s] >= 0) F[fj + t1[s]] = 1;
      }
    }
    B[n * S + idx(nb, 0)] = 1; B[n * S + idx(nb - 1, clue[nb - 1])] = 1;
    for (let i = n - 1; i >= 0; i--) {
      const fi = i * S, fj = (i + 1) * S, kv = pat[i];
      for (let s = 0; s < S; s++) {
        if (kv !== 1 && t0[s] >= 0 && B[fj + t0[s]]) { B[fi + s] = 1; continue; }
        if (kv !== 0 && t1[s] >= 0 && B[fj + t1[s]]) B[fi + s] = 1;
      }
    }
    res = new Int8Array(n).fill(-1);
    for (let i = 0; i < n; i++) {
      const fi = i * S, fj = (i + 1) * S;
      let c0 = false, c1 = false;
      for (let s = 0; s < S; s++) if (F[fi + s]) {
        if (!c0 && t0[s] >= 0 && B[fj + t0[s]]) c0 = true;
        if (!c1 && t1[s] >= 0 && B[fj + t1[s]]) c1 = true;
        if (c0 && c1) break;
      }
      if (!c0 && !c1) { res = null; break; }
      res[i] = c0 && c1 ? -1 : c1 ? 1 : 0;
      if (pat[i] !== -1) {
        if (res[i] !== -1 && res[i] !== pat[i]) { res = null; break; }
        res[i] = pat[i];
      }
    }
  }
  if (cache.size > 600000) cache.clear();
  cache.set(key, res);
  return res;
}

// ---------- line posterior under per-cell priors (for BP) ----------
function linePost(clue, p, n) {
  const nb = clue.length;
  if (nb === 0) return new Float64Array(n);
  let L = 0;
  for (const c of clue) if (c > L) L = c;
  const S = (nb + 1) * (L + 1);
  const idx = (b, r) => b * (L + 1) + r;
  const t0 = new Int32Array(S).fill(-1), t1 = new Int32Array(S).fill(-1);
  for (let b = 0; b <= nb; b++) for (let r = 0; r <= L; r++) {
    if (r > 0 && (b >= nb || r > clue[b])) continue;
    const s = idx(b, r);
    if (r === 0) t0[s] = s;
    else if (r === clue[b]) t0[s] = idx(b + 1, 0);
    if (b < nb && r < clue[b]) t1[s] = idx(b, r + 1);
  }
  W += (n >> 1) + (S >> 3);
  const F = new Float64Array((n + 1) * S), B = new Float64Array((n + 1) * S);
  F[idx(0, 0)] = 1;
  for (let i = 0; i < n; i++) {
    const fi = i * S, fj = (i + 1) * S; let sum = 0;
    for (let s = 0; s < S; s++) if (F[fi + s]) {
      if (t0[s] >= 0) F[fj + t0[s]] += F[fi + s] * (1 - p[i]);
      if (t1[s] >= 0) F[fj + t1[s]] += F[fi + s] * p[i];
    }
    for (let s = 0; s < S; s++) sum += F[fj + s];
    if (sum > 0) for (let s = 0; s < S; s++) F[fj + s] /= sum;
  }
  B[n * S + idx(nb, 0)] = 1; B[n * S + idx(nb - 1, clue[nb - 1])] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const fi = i * S, fj = (i + 1) * S; let sum = 0;
    for (let s = 0; s < S; s++) {
      if (t0[s] >= 0) B[fi + s] += B[fj + t0[s]] * (1 - p[i]);
      if (t1[s] >= 0) B[fi + s] += B[fj + t1[s]] * p[i];
    }
    for (let s = 0; s < S; s++) sum += B[fi + s];
    if (sum > 0) for (let s = 0; s < S; s++) B[fi + s] /= sum;
  }
  const q = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    const fi = i * S, fj = (i + 1) * S; let w0 = 0, w1 = 0;
    for (let s = 0; s < S; s++) if (F[fi + s]) {
      if (t0[s] >= 0) w0 += F[fi + s] * B[fj + t0[s]];
      if (t1[s] >= 0) w1 += F[fi + s] * B[fj + t1[s]];
    }
    const a = w1 * p[i], b = w0 * (1 - p[i]);
    q[i] = (a + b) > 0 ? a / (a + b) : p[i];
  }
  return q;
}
const clampP = (p) => Math.min(1 - 1e-9, Math.max(1e-9, p));
const oddsOf = (p) => Math.log(clampP(p) / (1 - clampP(p)));
const sig = (x) => 1 / (1 + Math.exp(-x));
// Cavity BP: mr/mc are factor->cell log-odds messages; a line's prior for a
// cell comes only from the opposite side's message (known cells clamped).
// Returns total log-odds per cell. Marginals are an ordering signal only.
function runBP(P, g, cap, damp, iters) {
  const { w, h, rows, cols } = P, N = w * h;
  const mr = new Float64Array(N), mc = new Float64Array(N);
  const p = new Float64Array(Math.max(w, h));
  for (let it = 0; it < iters; it++) {
    if (W > cap) break;
    let delta = 0;
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) { const o = y * w + x; p[x] = g[o] !== -1 ? (g[o] ? 1 - 1e-9 : 1e-9) : sig(mc[o]); }
      const q = linePost(rows[y], p.subarray(0, w), w);
      for (let x = 0; x < w; x++) {
        const o = y * w + x;
        if (g[o] !== -1) continue;
        const t = oddsOf(q[x]) - mc[o], v = mr[o] + damp * (t - mr[o]);
        if (Math.abs(v - mr[o]) > delta) delta = Math.abs(v - mr[o]);
        mr[o] = v;
      }
    }
    for (let x = 0; x < w; x++) {
      for (let y = 0; y < h; y++) { const o = y * w + x; p[y] = g[o] !== -1 ? (g[o] ? 1 - 1e-9 : 1e-9) : sig(mr[o]); }
      const q = linePost(cols[x], p.subarray(0, h), h);
      for (let y = 0; y < h; y++) {
        const o = y * w + x;
        if (g[o] !== -1) continue;
        const t = oddsOf(q[y]) - mr[o], v = mc[o] + damp * (t - mc[o]);
        if (Math.abs(v - mc[o]) > delta) delta = Math.abs(v - mc[o]);
        mc[o] = v;
      }
    }
    if (delta < 0.005) break;
  }
  const bel = new Float64Array(N);
  for (let i = 0; i < N; i++) bel[i] = g[i] !== -1 ? (g[i] ? 25 : -25) : mr[i] + mc[i];
  return bel;
}

// ---------- puzzle ----------
function parse(text) {
  const lines = text.trimEnd().split('\n');
  const [w, h] = lines[0].split(' ').map(Number);
  const cl = (s) => { s = (s || '').trim(); return s === '' || s === '0' ? [] : s.split(' ').map(Number); };
  const rows = [], cols = [];
  for (let y = 0; y < h; y++) rows.push(cl(lines[1 + y]));
  for (let x = 0; x < w; x++) cols.push(cl(lines[1 + h + x]));
  return { w, h, rows, cols };
}

// Propagate deductions to fixpoint. Returns 0 ok, 1 contradiction, 2 cap hit.
// Every applied deduction is sound even when the cap stops it midway.
function propagate(P, g, cap) {
  const { w, h, rows, cols } = P;
  const dr = new Uint8Array(h).fill(1), dc = new Uint8Array(w).fill(1);
  const pat = new Int8Array(Math.max(w, h));
  let any = true;
  while (any) {
    any = false;
    for (let y = 0; y < h; y++) if (dr[y]) {
      dr[y] = 0;
      if (W > cap) return 2;
      for (let x = 0; x < w; x++) pat[x] = g[y * w + x];
      const r = deduce(rows[y], pat.subarray(0, w), w);
      if (r === null) return 1;
      for (let x = 0; x < w; x++) if (r[x] !== -1) {
        const o = y * w + x;
        if (g[o] === -1) { g[o] = r[x]; if (!dc[x]) { dc[x] = 1; any = true; } }
        else if (g[o] !== r[x]) return 1;
      }
    }
    for (let x = 0; x < w; x++) if (dc[x]) {
      dc[x] = 0;
      if (W > cap) return 2;
      for (let y = 0; y < h; y++) pat[y] = g[y * w + x];
      const r = deduce(cols[x], pat.subarray(0, h), h);
      if (r === null) return 1;
      for (let y = 0; y < h; y++) if (r[y] !== -1) {
        const o = y * w + x;
        if (g[o] === -1) { g[o] = r[y]; if (!dr[y]) { dr[y] = 1; any = true; } }
        else if (g[o] !== r[y]) return 1;
      }
    }
  }
  return 0;
}

function countKnown(g) { let c = 0; for (let i = 0; i < g.length; i++) if (g[i] !== -1) c++; return c; }
function solved(P, g) {
  for (let i = 0; i < g.length; i++) if (g[i] === -1) return false;
  const run = (get, n, clue) => {
    let b = 0; const out = [];
    for (let i = 0; i < n; i++) { if (get(i) === 1) b++; else { if (b) out.push(b); b = 0; } }
    if (b) out.push(b);
    return out.length === clue.length && out.every((v, i) => v === clue[i]);
  };
  for (let y = 0; y < P.h; y++) if (!run((x) => g[y * P.w + x], P.w, P.rows[y])) return false;
  for (let x = 0; x < P.w; x++) if (!run((y) => g[y * P.w + x], P.h, P.cols[x])) return false;
  return true;
}

// ---------- BP-ordered DFS ----------
let bpNodes = 0, bpNodeCap = 0;
function dfsBP(P, g, bel, cap) {
  if (bpNodes++ > bpNodeCap || W > cap) return null;
  if (propagate(P, g, cap) === 1) return null;
  if (W > cap) return null;
  let best = -1, bs = -1;
  for (let o = 0; o < g.length; o++) if (g[o] === -1) {
    const s = Math.abs(bel[o]);
    if (s > bs) { bs = s; best = o; }
  }
  if (best === -1) return solved(P, g) ? g : null;
  const first = bel[best] >= 0 ? 1 : 0;
  for (const v of [first, 1 - first]) {
    const g2 = Int8Array.from(g); g2[best] = v;
    const r = dfsBP(P, g2, bel, cap);
    if (r) return r;
    if (W > cap || bpNodes > bpNodeCap) return null;
  }
  return null;
}

// ---------- candidate scoring for probing ----------
function slackOf(clue, n) {
  let s = 0;
  for (const c of clue) s += c;
  return n - (s + Math.max(0, clue.length - 1));
}
function pickCells(P, g, k) {
  const { w, h, rows, cols } = P;
  const rk = new Int32Array(h), ck = new Int32Array(w);
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) if (g[y * w + x] !== -1) { rk[y]++; ck[x]++; }
  const cand = [];
  for (let o = 0; o < g.length; o++) if (g[o] === -1) {
    const x = o % w, y = (o / w) | 0;
    let nb = 0;
    if (x > 0 && g[o - 1] !== -1) nb++;
    if (x < w - 1 && g[o + 1] !== -1) nb++;
    if (y > 0 && g[o - w] !== -1) nb++;
    if (y < h - 1 && g[o + w] !== -1) nb++;
    const tight = (w - slackOf(rows[y], w)) + (h - slackOf(cols[x], h));
    cand.push([nb * 100000 + tight * 100 + rk[y] + ck[x], o]);
  }
  cand.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
  return cand.slice(0, k).map((c) => c[1]);
}

// ---------- probing search (fallback) ----------
// Per node: propagate, then probing rounds over top candidates. A
// contradicting probe value is disproved (opposite fixed); cells forced
// identically in both branches are implied (merged). A round with neither
// ends probing: branch on the candidate whose best branch gained most,
// reusing its probed grids. Dry nodes shrink the probing width (sprint).
function makeSearch(P, cap, opt) {
  let nodes = 0, dryNodes = 0;
  let bestPartial = null, bestKnown = -1;
  function search(g, depth) {
    if (nodes++ > opt.nodes || W > cap) return null;
    if (propagate(P, g, cap) === 1) return null;
    if (W > cap) return null;
    const kn = countKnown(g);
    if (kn > bestKnown) { bestKnown = kn; bestPartial = Int8Array.from(g); }
    if (kn === g.length) return solved(P, g) ? g : null;
    const k = depth === 0 ? opt.k0 : (dryNodes >= opt.dryMax ? opt.kSprint : opt.k);
    let branch = null, progressed = true, rounds = 0;
    while (progressed && rounds++ < opt.rounds) {
      progressed = false;
      branch = null;
      const base = countKnown(g);
      const cands = pickCells(P, g, k);
      if (!cands.length) return null;
      for (const o of cands) {
        if (W > cap) return null;
        const br = [null, null]; let contra = -1;
        for (const v of [1, 0]) {
          const g2 = Int8Array.from(g); g2[o] = v;
          const r = propagate(P, g2, Math.min(cap, W + opt.probeWork));
          if (r === 1) { contra = v; break; }
          br[v] = g2;
        }
        if (contra !== -1) {
          g[o] = 1 - contra;
          if (propagate(P, g, cap) === 1) return null;
          progressed = true;
          break;
        }
        if (br[0] && br[1]) {
          let m = 0;
          for (let i = 0; i < g.length; i++)
            if (g[i] === -1 && br[0][i] !== -1 && br[0][i] === br[1][i]) { g[i] = br[0][i]; m++; }
          if (m) {
            if (propagate(P, g, cap) === 1) return null;
            progressed = true;
            break;
          }
          const gain0 = countKnown(br[0]) - base, gain1 = countKnown(br[1]) - base;
          if (!branch || Math.max(gain0, gain1) > Math.max(branch[3], branch[4]))
            branch = [o, br[0], br[1], gain0, gain1];
        }
      }
      if (progressed) {
        const kn2 = countKnown(g);
        if (kn2 > bestKnown) { bestKnown = kn2; bestPartial = Int8Array.from(g); }
        if (kn2 === g.length) return solved(P, g) ? g : null;
      }
    }
    if (!branch) return null;
    if (!progressed) dryNodes++; else dryNodes = 0;
    const [o, b0, b1, gain0, gain1] = branch;
    const order = gain1 >= gain0 ? [b1, b0] : [b0, b1];
    for (const bg of order) {
      const r = search(bg, depth + 1);
      if (r) return r;
      if (W > cap || nodes > opt.nodes) return null;
    }
    return null;
  }
  return { search, getBest: () => bestPartial };
}

let puzzlesLeft = 10;
function solveOne(P) {
  const cells = P.w * P.h;
  const g0 = new Int8Array(cells).fill(-1);
  const reserve = (puzzlesLeft - 1) * 120000;      // floor for later puzzles
  const avail = Math.max(120000, WMAX - W - reserve);
  const cap = W + Math.min(avail, cells <= 700 ? 600000 : 4000000);
  let r = null;
  if (cells > 700) {
    const g = Int8Array.from(g0);
    if (propagate(P, g, cap) !== 1) {
      if (solved(P, g)) r = g;
      else {
        const bel = runBP(P, g, cap, 0.8, 80);
        bpNodes = 0; bpNodeCap = 26000;
        r = dfsBP(P, g, bel, cap);
      }
    }
  }
  if (!r) {
    const opt = cells <= 700
      ? { nodes: 4000, k0: 48, k: 24, kSprint: 8, rounds: 60, probeWork: 120000, dryMax: 6 }
      : { nodes: 80, k0: 36, k: 12, kSprint: 4, rounds: 40, probeWork: 60000, dryMax: 3 };
    const S = makeSearch(P, cap, opt);
    r = S.search(g0, 0);
    if (!r) r = S.getBest();
  }
  puzzlesLeft--;
  return r || g0;
}

// ---------- main ----------
mkdirSync(OUT, { recursive: true });
for (let k = 1; k <= 10; k++) {
  const id = 'i' + String(k).padStart(3, '0');
  let text;
  try { text = readFileSync(IN + '/' + id + '/puzzle.txt', 'utf8'); }
  catch { puzzlesLeft--; continue; }
  const P = parse(text);
  const g = solveOne(P);
  let out = '';
  for (let y = 0; y < P.h; y++) {
    for (let x = 0; x < P.w; x++) out += g[y * P.w + x] === 1 ? '#' : '.';
    out += '\n';
  }
  mkdirSync(OUT + '/' + id, { recursive: true });
  writeFileSync(OUT + '/' + id + '/solution.txt', out);
}
