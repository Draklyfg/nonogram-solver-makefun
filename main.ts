const fs=require('fs'),path=require('path');
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
function parse(t) {
  const L = t.trim().split('\n'), a = L[0].split(' ').map(Number);
  const c = l => l.trim() === '0' ? [] : l.trim().split(' ').map(Number);
  return { W: a[0], H: a[1], R: L.slice(1, 1 + a[1]).map(c), C: L.slice(1 + a[1], 1 + a[1] + a[0]).map(c) };
}
let F,B,EB,FB,DF,CE,KN,OT,MK,work=0,cap=0;
function lineSolve(kn, cl) {
  const n = kn.length, k = cl.length, W = n + 1, W2 = n + 2;
  work++;
  EB[0] = 0; FB[0] = 0;
  for (let i = 0; i < n; i++) { EB[i + 1] = EB[i] + (kn[i] === 0 ? 1 : 0); FB[i + 1] = FB[i] + (kn[i] === 1 ? 1 : 0); }
  const noE = (a, b) => EB[b] - EB[a] === 0, noF = (a, b) => FB[b] - FB[a] === 0;
  for (let i = 0; i <= n; i++) F[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = cl[j - 1], r = j * W, p = (j - 1) * W;
    for (let i = 0; i <= n; i++) {
      let ok = 0;
      if (i > 0 && F[r + i - 1] && kn[i - 1] !== 1) ok = 1;
      else {
        const s = i - len;
        if (s >= 0 && noE(s, i)) {
          if (j === 1) ok = F[s];
          else ok = s > 0 && kn[s - 1] !== 1 && F[p + s - 1] ? 1 : 0;
        }
      }
      F[r + i] = ok;
    }
  }
  if (!F[k * W + n]) return null;
  for (let i = 0; i <= n; i++) B[k * W2 + i] = noF(i, n) ? 1 : 0;
  for (let j = 0; j < k; j++) B[j * W2 + n] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = cl[j], r = j * W2, nx = (j + 1) * W2;
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      if (kn[i] !== 1 && B[r + i + 1]) ok = 1;
      else {
        const e = i + len;
        if (e <= n && noE(i, e)) {
          if (j === k - 1) ok = B[k * W2 + e];
          else ok = e < n && kn[e] !== 1 && B[nx + e + 1] ? 1 : 0;
        }
      }
      B[r + i] = ok;
    }
  }
  for (let c = 0; c < n; c++) {
    let e = 0;
    if (kn[c] !== 1) for (let j = 0; j <= k; j++) if (F[j * W + c] && B[j * W2 + c + 1]) { e = 1; break; }
    CE[c] = e;
  }
  for (let i = 0; i <= n; i++) DF[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = cl[j];
    for (let s = 0; s + len <= n; s++) {
      if (!noE(s, s + len)) continue;
      let left;
      if (j === 0) left = F[s];
      else left = s > 0 && kn[s - 1] !== 1 && F[j * W + s - 1] ? 1 : 0;
      if (!left) continue;
      const e = s + len;
      let right;
      if (j === k - 1) right = B[k * W2 + e];
      else right = e < n && kn[e] !== 1 && B[(j + 1) * W2 + e + 1] ? 1 : 0;
      if (right) { DF[s]++; DF[e]--; }
    }
  }
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += DF[i];
    const f = run > 0, e = CE[i];
    if (!f && !e) return null;
    OT[i] = f && e ? -1 : f ? 1 : 0;
  }
  return OT;
}
function propagate(g, W, H, R, C, seeds) {
  const q = [], inQ = new Uint8Array(H + W);
  for (const i of seeds) { q.push(i); inQ[i] = 1; }
  for (let h = 0; h < q.length; h++) {
    const id = q[h]; inQ[id] = 0;
    const isRow = id < H, idx = isRow ? id : id - H, n = isRow ? W : H, cl = isRow ? R[idx] : C[idx];
    for (let i = 0; i < n; i++) KN[i] = isRow ? g[idx * W + i] : g[i * W + idx];
    const r = lineSolve(KN.subarray(0, n), cl);
    if (!r) return 0;
    for (let i = 0; i < n; i++) if (r[i] !== -1 && KN[i] === -1) {
      const x = isRow ? i : idx, y = isRow ? idx : i;
      g[y * W + x] = r[i];
      const o = isRow ? H + x : y;
      if (!inQ[o]) { q.push(o); inQ[o] = 1; }
    }
  }
  return 1;
}
function solvedG(g) { for (let i = 0; i < g.length; i++) if (g[i] === -1) return 0; return 1; }
function probe(g, W, H, R, C) {
  const N = W * H;
  for (let moved = 1; moved;) {
    moved = 0;
    for (let c = 0; c < N; c++) {
      if (work > cap) return 2;
      if (g[c] !== -1) continue;
      const x = c % W, y = (c / W) | 0;
      const g2 = g.slice(); g2[c] = 1;
      const s1 = propagate(g2, W, H, R, C, [y, H + x]);
      if (s1 && solvedG(g2)) { g.set(g2); return 1; }
      const g3 = g.slice(); g3[c] = 0;
      const s2 = propagate(g3, W, H, R, C, [y, H + x]);
      if (s2 && solvedG(g3)) { g.set(g3); return 1; }
      if (!s1 && !s2) return -1;
      if (!s1) { g.set(g3); moved = 1; continue; }
      if (!s2) { g.set(g2); moved = 1; continue; }
      let ch = 0; const sd = []; MK.fill(0);
      for (let i = 0; i < N; i++) if (g[i] === -1 && g2[i] !== -1 && g2[i] === g3[i]) {
        g[i] = g2[i]; ch = 1;
        const yy = (i / W) | 0, xx = i % W;
        if (!MK[yy]) { MK[yy] = 1; sd.push(yy); }
        if (!MK[H + xx]) { MK[H + xx] = 1; sd.push(H + xx); }
      }
      if (ch) {
        if (!propagate(g, W, H, R, C, sd)) return -1;
        if (solvedG(g)) return 1;
        moved = 1;
      }
    }
  }
  return 0;
}
function pickCell(g, W, H) {
  let best = 1e9, bx = 0, by = 0;
  for (let y = 0; y < H; y++) { let c = 0, fx = -1; for (let x = 0; x < W; x++) if (g[y * W + x] === -1) { c++; if (fx < 0) fx = x; } if (c && c < best) { best = c; bx = fx; by = y; } }
  for (let x = 0; x < W; x++) { let c = 0, fy = -1; for (let y = 0; y < H; y++) if (g[y * W + x] === -1) { c++; if (fy < 0) fy = y; } if (c && c < best) { best = c; bx = x; by = fy; } }
  return best === 1e9 ? null : [bx, by];
}
function dfs(g, W, H, R, C, seeds) {
  if (!propagate(g, W, H, R, C, seeds)) return null;
  if (solvedG(g)) return g;
  if (work > cap) return undefined;
  const pr = probe(g, W, H, R, C);
  if (pr === 1) return g;
  if (pr === -1) return null;
  if (pr === 2 || work > cap) return undefined;
  const cell = pickCell(g, W, H);
  if (!cell) return g;
  const [bx, by] = cell;
  for (const v of [1, 0]) {
    const g2 = g.slice(); g2[by * W + bx] = v;
    const r = dfs(g2, W, H, R, C, [by, H + bx]);
    if (r) return r;
    if (r === undefined) return undefined;
  }
  return null;
}
let bF,bB,bPR;
function lineMarg(clue, r, n) {
  const k = clue.length;
  const m0 = new Float64Array(n), m1 = new Float64Array(n);
  if (k === 0) { m0.fill(1); return [m0, m1]; }
  bPR[0] = 1;
  for (let i = 0; i < n; i++) bPR[i + 1] = bPR[i] * r[i];
  const W1 = n + 1, W2 = n + 2;
  for (let i = 0; i <= n; i++) bF[i] = 1;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], row = j * W1, prow = (j - 1) * W1;
    bF[row] = 0;
    for (let i = 1; i <= n; i++) {
      let v = bF[row + i - 1];
      const s = i - len;
      if (s >= 0) { const left = s === 0 ? (j === 1 ? 1 : 0) : bF[prow + s - 1]; if (left > 0) v += left * (bPR[i] / bPR[s]); }
      bF[row + i] = v;
    }
  }
  for (let i = 0; i <= n + 1; i++) bB[k * W2 + i] = 1;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], row = j * W2, nrow = (j + 1) * W2;
    bB[row + n] = 0; bB[row + n + 1] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = bB[row + i + 1];
      const e = i + len;
      if (e <= n) { const right = e === n ? (j === k - 1 ? 1 : 0) : bB[nrow + e + 1]; if (right > 0) v += (bPR[e] / bPR[i]) * right; }
      bB[row + i] = v;
    }
  }
  const Z = bF[k * W1 + n];
  if (!(Z > 0) || !isFinite(Z)) return null;
  for (let i = 0; i < n; i++) {
    let s0 = 0;
    for (let j = 0; j <= k; j++) s0 += bF[j * W1 + i] * bB[j * W2 + i + 1];
    m0[i] = s0;
    let s1 = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const lo = Math.max(0, i - len + 1), hi = Math.min(i, n - len);
      for (let s = lo; s <= hi; s++) {
        const left = s === 0 ? (j === 0 ? 1 : 0) : bF[j * W1 + s - 1];
        if (!left) continue;
        const e = s + len;
        const right = e === n ? (j === k - 1 ? 1 : 0) : bB[(j + 1) * W2 + e + 1];
        if (!right) continue;
        s1 += left * (bPR[e] / bPR[s]) * right;
      }
    }
    m1[i] = s1;
    const t = m0[i] + m1[i];
    if (t > 0) { m0[i] /= t; m1[i] /= t; } else { m0[i] = 0.5; m1[i] = 0.5; }
  }
  return [m0, m1];
}
function runBP(p, fixed, iters, dampOpt) {
  const { W, H, R, C } = p;
  const N = W * H;
  const lr = new Float64Array(N), lc = new Float64Array(N);
  const maxN = Math.max(W, H);
  let maxK = 0;
  for (const cl of [...R, ...C]) if (cl.length > maxK) maxK = cl.length;
  bF = new Float64Array((maxK + 1) * (maxN + 1));
  bB = new Float64Array((maxK + 1) * (maxN + 2));
  bPR = new Float64Array(maxN + 1);
  const r = new Float64Array(maxN);
  const clamp = v => v > 15 ? 15 : v < -15 ? -15 : v;
  for (let i = 0; i < N; i++) if (fixed[i] !== -1) { const v = fixed[i] === 1 ? 15 : -15; lr[i] = v; lc[i] = v; }
  const damp = dampOpt === undefined ? 0.8 : dampOpt;
  for (let it = 0; it < iters; it++) {
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) r[x] = Math.exp(clamp(lc[y * W + x]));
      const m = lineMarg(R[y], r, W);
      if (!m) return null;
      for (let x = 0; x < W; x++) {
        const idx = y * W + x;
        if (fixed[idx] !== -1) continue;
        const mo = Math.log(Math.max(m[1][x], 1e-12)) - Math.log(Math.max(m[0][x], 1e-12));
        lr[idx] = damp * lr[idx] + (1 - damp) * clamp(mo - lc[idx]);
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) r[y] = Math.exp(clamp(lr[y * W + x]));
      const m = lineMarg(C[x], r, H);
      if (!m) return null;
      for (let y = 0; y < H; y++) {
        const idx = y * W + x;
        if (fixed[idx] !== -1) continue;
        const mo = Math.log(Math.max(m[1][y], 1e-12)) - Math.log(Math.max(m[0][y], 1e-12));
        lc[idx] = damp * lc[idx] + (1 - damp) * clamp(mo - lr[idx]);
      }
    }
  }
  const belief = new Float64Array(N);
  for (let i = 0; i < N; i++) belief[i] = 1 / (1 + Math.exp(-clamp(lr[i] + lc[i])));
  return belief;
}
// ---------- pipeline v3 ----------
const BP_COST = 12000; // pseudo-work charged per runBP(50 iters) call
function solveLargeTracked(p, bud) {
  const { W, H, R, C } = p;
  const N = W * H;
  const all = []; for (let i = 0; i < W + H; i++) all.push(i);
  const base = new Int8Array(N).fill(-1);
  if (!propagate(base, W, H, R, C, all)) return null;
  if (solvedG(base)) return base;
  let guesses = []; // [cell, value, conf]
  const applyGuesses = () => {
    const g = base.slice();
    for (const [c, v] of guesses) if (g[c] === -1) g[c] = v;
    return g;
  };
  for (let round = 0; round < 12; round++) {
    const cur = applyGuesses();
    const okPre = propagate(cur, W, H, R, C, all);
    if (!okPre) {
      const drop = Math.max(1, Math.floor(guesses.length * 0.15));
      guesses = guesses.slice(0, guesses.length - drop);
      continue;
    }
    if (solvedG(cur)) return cur;
    if (bud.left < 300000 + BP_COST + 10000) {  break; }
    bud.left -= BP_COST;
    const belief = runBP(p, cur, 50, 0.5);
    if (!belief) break;
    const cand = [];
    for (let i = 0; i < N; i++) if (cur[i] === -1) cand.push([Math.abs(belief[i] - 0.5), i, belief[i] > 0.5 ? 1 : 0]);
    cand.sort((a, b) => b[0] - a[0]);
    const add = Math.max(1, Math.floor(cand.length * 0.35));
    for (let t = 0; t < add && t < cand.length; t++) guesses.push([cand[t][1], cand[t][2], cand[t][0]]);
    guesses.sort((a, b) => b[2] - a[2]);
    const g = applyGuesses();
    const ok = propagate(g, W, H, R, C, all);
    if (!ok) {
      const drop = Math.max(1, Math.floor(guesses.length * 0.15));
      guesses = guesses.slice(0, guesses.length - drop);
      continue;
    }
    if (solvedG(g)) return g;
    work = 0; cap = Math.min(80000, bud.left - 300000);
    const r = dfs(g, W, H, R, C, all);
    bud.left -= work;
    if (r) return r;
    if (r === null) {
      const drop = Math.max(1, Math.floor(guesses.length * 0.15));
      guesses = guesses.slice(0, guesses.length - drop);
      continue;
    }
  }
  return null;
}
// solveLargeFallback v8b: consensus-band decimation drawing from shared budget `bud`.
function solveLargeFallback(p, bud) {
  const { W, H, R, C } = p;
  const N = W * H;
  const all = []; for (let i = 0; i < W + H; i++) all.push(i);
  const base = new Int8Array(N).fill(-1);
  if (!propagate(base, W, H, R, C, all)) return null;
  if (solvedG(base)) return base;
  const banned = new Set();
  const batches = [];
  let fixed = base;
  let result = null;
  let bans = 0;
  const rebuild = () => {
    const g = base.slice();
    for (const b of batches) for (const [c, v] of b) if (g[c] === -1) g[c] = v;
    return propagate(g, W, H, R, C, all) ? g : null;
  };
  function tryCommit(cells) {
    const g = fixed.slice();
    for (const [c, v] of cells) g[c] = v;
    if (!propagate(g, W, H, R, C, all)) return false;
    if (solvedG(g)) { result = g; return true; }
    work = 0; cap = Math.min(8000, bud.left);
    const r = dfs(g, W, H, R, C, all);
    bud.left -= work;
    if (r) { result = r; return true; }
    if (r === null) return false;
    batches.push(cells);
    fixed = g;
    return true;
  }
  function commitChunk(cells) {
    if (result || bud.left <= 0 || bans > 40) return;
    if (tryCommit(cells)) return;
    if (cells.length <= 4) {
      for (const [c, v] of cells) { banned.add(c * 2 + v); bans++; }
      return;
    }
    const half = Math.ceil(cells.length / 2);
    commitChunk(cells.slice(0, half));
    if (!result) commitChunk(cells.slice(half));
  }
  for (let round = 0; round < 6 && !result && bud.left > 3 * BP_COST; round++) {
    if (solvedG(fixed)) { result = fixed; break; }
    bud.left -= 3 * BP_COST;
    const b3 = runBP(p, fixed, 50, 0.3), b5 = runBP(p, fixed, 50, 0.5), b8 = runBP(p, fixed, 50, 0.8);
    if (!b3 || !b5 || !b8) break;
    let band = [];
    for (let i = 0; i < N; i++) {
      if (fixed[i] !== -1) continue;
      const v3 = b3[i] > 0.5 ? 1 : 0, v5 = b5[i] > 0.5 ? 1 : 0, v8 = b8[i] > 0.5 ? 1 : 0;
      if (v3 !== v5 || v5 !== v8) continue;
      const mc = Math.min(Math.abs(b3[i] - 0.5), Math.abs(b5[i] - 0.5), Math.abs(b8[i] - 0.5)) * 2;
      if (mc >= 0.98 && !banned.has(i * 2 + v3)) band.push([i, v3, mc]);
    }
    if (band.length < 15) {
      band = [];
      for (let i = 0; i < N; i++) {
        if (fixed[i] !== -1) continue;
        const cf = Math.abs(b8[i] - 0.5) * 2, v = b8[i] > 0.5 ? 1 : 0;
        if (cf >= 0.99 && !banned.has(i * 2 + v)) band.push([i, v, cf]);
      }
    }
    if (band.length < 15) break;
    band.sort((a, b) => b[2] - a[2]);
    const cells = band.map(e => [e[0], e[1]]);
    for (let s0 = 0; s0 < cells.length && !result && bud.left > 0; s0 += 200) commitChunk(cells.slice(s0, s0 + 200));
  }
  if (result) return result;
  for (let rb = 0; rb <= Math.min(2, batches.length) && bud.left > 0; rb++) {
    if (!fixed) break;
    if (solvedG(fixed)) return fixed;
    work = 0; cap = Math.min(100000, bud.left);
    const r = dfs(fixed.slice(), W, H, R, C, all);
    bud.left -= work;
    if (r) return r;
    if (r === undefined) break;
    if (!batches.length) break;
    const popped = batches.pop();
    for (const [c, v] of popped) banned.add(c * 2 + v);
    fixed = rebuild();
  }
  return null;
}
// ---------- driver ----------
function solvePuzzle(p){
 const{W,H}=p,g=new Int8Array(W*H).fill(-1);
 const maxN=Math.max(W,H);
 let maxK=0;
 for(const cl of[...p.R,...p.C])if(cl.length>maxK)maxK=cl.length;
 F=new Uint8Array((maxK+1)*(maxN+1));
 B=new Uint8Array((maxK+1)*(maxN+2));
 EB=new Int16Array(maxN+1);FB=new Int16Array(maxN+1);
 DF=new Int16Array(maxN+1);CE=new Uint8Array(maxN);
 KN=new Int8Array(maxN);OT=new Int8Array(maxN);MK=new Uint8Array(W+H);
 const all=[];for(let i=0;i<W+H;i++)all.push(i);
 if(W*H>700){
  const bud={left:580000};
  const r=solveLargeTracked(p,bud);
  if(r&&solvedG(r))return r;
  const rf=solveLargeFallback(p,bud);
  if(rf&&solvedG(rf))return rf;
  return rf||r||g;
 }
 work=0;cap=60000;
 const r=dfs(g,W,H,p.R,p.C,all);
 return r||g;
}
const ids=fs.readdirSync(I).sort();
const jobs=ids.map(id=>({id,p:parse(fs.readFileSync(path.join(I,id,'puzzle.txt'),'utf8'))}));
jobs.sort((a,b)=>a.p.W*a.p.H-b.p.W*b.p.H);
for(const{id,p}of jobs){
 const g=solvePuzzle(p);
 const lines=[];
 for(let y=0;y<p.H;y++){let s='';
  for(let x=0;x<p.W;x++)s+=g[y*p.W+x]===1?'#':'.';
  lines.push(s);}
 fs.mkdirSync(path.join(O,id),{recursive:true});
 fs.writeFileSync(path.join(O,id,'solution.txt'),lines.join('\n')+'\n');}
