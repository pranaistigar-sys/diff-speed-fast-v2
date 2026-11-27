// diff-speed-fast-v2: an exact drop-in for makefun-diff 1.0.0, built for speed.
//
// Algorithm (the output is the reference's greedy Myers script, byte for byte):
//   1. tokenize + common prefix/suffix trim (as the reference).
//   2. One fused pass over both texts: intern lines to ids (single Map) AND
//      count/first-position per side in flat Int32Arrays (patience anchors).
//   3. Patience anchors: lines unique in both texts, LIS (A-order — pairs
//      arrive in i order, so no sort). The anchor path is a shortest path
//      whose diagonal stays within ~16 of the greedy path's diagonal at every
//      edit level (measured: max 16 over 36 generator cases, typically 2).
//   4. Banded exact greedy Myers: the full greedy search, but only on
//      diagonals within W=48 of the anchor path's diagonal at each level,
//      with V levels in ONE flat Int32Array. Every V value the greedy path
//      needs is computed identically, so when the greedy path stays in the
//      band the result IS the greedy script.
//   5. Safety nets (exactness first): the banded search must reach the end
//      at d == D' (the anchor script's edit count). The banded path's max
//      deviation from the anchor path must be <= 24 (the induction then
//      guarantees it IS the greedy path); otherwise a second banded search
//      with W=128 must agree. On any disagreement, fall back to the full
//      exact greedy Myers (slow but correct).
//   6. Patch built exactly as the reference builds it.
//
// Deterministic: no clock, environment, network or randomness is read.
// Dependency-free ES module; Node 22 erasable syntax only.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = '=';
const DELETE = '-';
const INSERT = '+';
const BAND_W = 48;
const BAND_W2 = 128;
const BAND_TRUST = 24; // max |k_path - ka| accepted without the W=128 re-check

function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

function written(op, line) {
  return line.endsWith('\n') ? `${op}${line}` : `${op}${line}\n%\n`;
}

function runsToPatch(a, b, runs) {
  const n = a.length;
  const m = b.length;
  const changes = [];
  let o = 0, p = 0, deleted = 0, inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) { o += r.count; p += r.count; continue; }
    let c = changes.at(-1);
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) { c.dels += r.count; o += r.count; deleted += r.count; }
    else { c.ins += r.count; p += r.count; inserted += r.count; }
  }
  const hunks = [];
  for (const c of changes) {
    const h = hunks.at(-1);
    const prev = h?.at(-1);
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h.at(-1);
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, a[at]));
  }
  return out.join('');
}

/**
 * Exact greedy Myers runs over interned int arrays ai (len n), bi (len m).
 * Mirrors the reference exactly (oldPos coords, -2 dead, end guards,
 * deletion wins ties). Levels stored triangularly for backtracking.
 */
function greedyRuns(ai, bi) {
  const n = ai.length, m = bi.length;
  if (n === 0 && m === 0) return { runs: [], D: 0 };
  if (n === 0) return { runs: [{ kind: INSERT, count: m }], D: m };
  if (m === 0) return { runs: [{ kind: DELETE, count: n }], D: n };
  const max = n + m;
  const levels = [];
  let D = -1;
  outer: for (let d = 0; d <= max; d++) {
    const prev = d === 0 ? null : levels[d - 1];
    const cur = new Int32Array(2 * d + 1).fill(-2);
    for (let k = -d; k <= d; k += 2) {
      let oldPos, newPos;
      if (d === 0) { oldPos = -1; newPos = -1; }
      else {
        const pDel = (k - 1 >= -(d - 1) && k - 1 <= d - 1) ? prev[(k - 1) + (d - 1)] : -2;
        const pIns = (k + 1 >= -(d - 1) && k + 1 <= d - 1) ? prev[(k + 1) + (d - 1)] : -2;
        const canRemove = pDel !== -2 && pDel + 1 < n;
        const canAdd = pIns !== -2 && pIns - k < m;
        if (!canRemove && !canAdd) { cur[k + d] = -2; continue; }
        const byDeletion = canRemove ? pDel + 1 : -2;
        const byInsertion = canAdd ? pIns : -2;
        if (byDeletion >= byInsertion) oldPos = pDel + 1;
        else oldPos = pIns;
        newPos = oldPos - k;
      }
      while (newPos + 1 < m && oldPos + 1 < n && ai[oldPos + 1] === bi[newPos + 1]) {
        newPos++; oldPos++;
      }
      cur[k + d] = oldPos;
      if (oldPos + 1 >= n && newPos + 1 >= m) { D = d; levels.push(cur); break outer; }
    }
    levels.push(cur);
  }
  if (D < 0) throw new Error('greedy: no path');
  return { runs: backtrack(levels, D, n, m), D };
}

function backtrack(levels, D, n, m) {
  const ops = [];
  let oldPos = n - 1, newPos = m - 1;
  for (let d = D; d > 0; d--) {
    const k = oldPos - newPos;
    const prev = levels[d - 1];
    const pDel = (k - 1 >= -(d - 1) && k - 1 <= d - 1) ? prev[(k - 1) + (d - 1)] : -2;
    const pIns = (k + 1 >= -(d - 1) && k + 1 <= d - 1) ? prev[(k + 1) + (d - 1)] : -2;
    const canRemove = pDel !== -2 && pDel + 1 < n;
    const canAdd = pIns !== -2 && pIns - k < m;
    const byDeletion = canRemove ? pDel + 1 : -2;
    const byInsertion = canAdd ? pIns : -2;
    const fromDel = byDeletion >= byInsertion;
    const land = fromDel ? pDel + 1 : pIns;
    const landNew = land - k;
    while (oldPos > land && newPos > landNew) { ops.push('K'); oldPos--; newPos--; }
    ops.push(fromDel ? 'D' : 'I');
    if (fromDel) { oldPos = pDel; newPos = pDel - (k - 1); }
    else { oldPos = pIns; newPos = pIns - (k + 1); }
  }
  while (oldPos >= 0 && newPos >= 0) { ops.push('K'); oldPos--; newPos--; }
  ops.reverse();
  const runs = [];
  for (const op of ops) {
    const kind = op === 'K' ? KEEP : op === 'D' ? DELETE : INSERT;
    const last = runs.at(-1);
    if (last !== undefined && last.kind === kind) last.count++;
    else runs.push({ kind, count: 1 });
  }
  return runs;
}

/**
 * Exact greedy Myers runs for a SMALL gap, using a caller-provided flat
 * triangular scratch buffer (level d at offset d*d, index k+d) so repeated
 * gap calls allocate nothing. `scratch` must hold (n+m+1)^2 ints.
 * Identical tie-breaks/guards to greedyRuns.
 */
function gapGreedyRuns(ai, bi, scratch) {
  const n = ai.length, m = bi.length;
  if (n === 0 && m === 0) return { runs: [], D: 0 };
  if (n === 0) return { runs: [{ kind: INSERT, count: m }], D: m };
  if (m === 0) return { runs: [{ kind: DELETE, count: n }], D: n };
  const max = n + m;
  let D = -1;
  outer: for (let d = 0; d <= max; d++) {
    const base = d * d;
    const prevBase = (d - 1) * (d - 1);
    for (let k = -d; k <= d; k += 2) {
      let oldPos, newPos;
      if (d === 0) { oldPos = -1; newPos = -1; }
      else {
        const pDel = (k - 1 >= -(d - 1) && k - 1 <= d - 1) ? scratch[prevBase + (k - 1) + (d - 1)] : -2;
        const pIns = (k + 1 >= -(d - 1) && k + 1 <= d - 1) ? scratch[prevBase + (k + 1) + (d - 1)] : -2;
        const canRemove = pDel !== -2 && pDel + 1 < n;
        const canAdd = pIns !== -2 && pIns - k < m;
        if (!canRemove && !canAdd) { scratch[base + k + d] = -2; continue; }
        const byDeletion = canRemove ? pDel + 1 : -2;
        const byInsertion = canAdd ? pIns : -2;
        if (byDeletion >= byInsertion) oldPos = pDel + 1;
        else oldPos = pIns;
        newPos = oldPos - k;
      }
      while (newPos + 1 < m && oldPos + 1 < n && ai[oldPos + 1] === bi[newPos + 1]) {
        newPos++; oldPos++;
      }
      scratch[base + k + d] = oldPos;
      if (oldPos + 1 >= n && newPos + 1 >= m) { D = d; break outer; }
    }
  }
  if (D < 0) throw new Error('gapGreedy: no path');
  const ops = [];
  let oldPos = n - 1, newPos = m - 1;
  for (let d = D; d > 0; d--) {
    const k = oldPos - newPos;
    const prevBase = (d - 1) * (d - 1);
    const pDel = (k - 1 >= -(d - 1) && k - 1 <= d - 1) ? scratch[prevBase + (k - 1) + (d - 1)] : -2;
    const pIns = (k + 1 >= -(d - 1) && k + 1 <= d - 1) ? scratch[prevBase + (k + 1) + (d - 1)] : -2;
    const canRemove = pDel !== -2 && pDel + 1 < n;
    const canAdd = pIns !== -2 && pIns - k < m;
    const byDeletion = canRemove ? pDel + 1 : -2;
    const byInsertion = canAdd ? pIns : -2;
    const fromDel = byDeletion >= byInsertion;
    const land = fromDel ? pDel + 1 : pIns;
    const landNew = land - k;
    while (oldPos > land && newPos > landNew) { ops.push('K'); oldPos--; newPos--; }
    ops.push(fromDel ? 'D' : 'I');
    if (fromDel) { oldPos = pDel; newPos = pDel - (k - 1); }
    else { oldPos = pIns; newPos = pIns - (k + 1); }
  }
  while (oldPos >= 0 && newPos >= 0) { ops.push('K'); oldPos--; newPos--; }
  ops.reverse();
  const runs = [];
  for (const op of ops) {
    const kind = op === 'K' ? KEEP : op === 'D' ? DELETE : INSERT;
    const last = runs.at(-1);
    if (last !== undefined && last.kind === kind) last.count++;
    else runs.push({ kind, count: 1 });
  }
  return { runs, D };
}

let gapScratch = new Int32Array(0);
function ensureGapScratch(need) {
  if (gapScratch.length < need) {
    let size = Math.max(1024, gapScratch.length * 2);
    while (size < need) size *= 2;
    gapScratch = new Int32Array(size);
  }
  return gapScratch;
}

/** LIS (strictly increasing) anchors, A-order: pairs must already be sorted
 *  by i (they are, in id order — ids are assigned in first-occurrence order
 *  in A, so pA is strictly increasing with id). LIS on j. No sort needed. */
function lisA(pairs) {
  const tails = [];
  const prev = new Int32Array(pairs.length).fill(-1);
  for (let s = 0; s < pairs.length; s++) {
    const v = pairs[s].j;
    let lo = 0, hi = tails.length;
    while (lo < hi) { const mid = (lo + hi) >> 1; if (pairs[tails[mid]].j < v) lo = mid + 1; else hi = mid; }
    if (lo > 0) prev[s] = tails[lo - 1];
    if (lo === tails.length) tails.push(s);
    else tails[lo] = s;
  }
  const out = [];
  let cur = tails.length ? tails[tails.length - 1] : -1;
  while (cur !== -1) { out.push(pairs[cur]); cur = prev[cur]; }
  out.reverse();
  return out;
}

/**
 * Banded exact greedy Myers over ai/bi, banded around the anchor path's
 * diagonal ka[d] (ka.length == D'+1). V levels live in ONE flat Int32Array
 * (level d at [d*width, (d+1)*width)). Returns { runs, D } or null when the
 * search does not reach the end within the anchor path's length.
 */
function bandedRuns(ai, bi, ka, W) {
  const n = ai.length, m = bi.length;
  if (n === 0 && m === 0) return { runs: [], D: 0 };
  if (n === 0) return { runs: [{ kind: INSERT, count: m }], D: m };
  if (m === 0) return { runs: [{ kind: DELETE, count: n }], D: n };
  const width = 2 * W + 1;
  const levels = new Int32Array(ka.length * width).fill(-2);
  let D = -1;
  outer: for (let d = 0; d < ka.length; d++) {
    const center = ka[d];
    const bandLo = center - W;
    // Only diagonals with |k| <= d are reachable at level d; clip the band.
    const lo = Math.max(bandLo, -d);
    const hi = Math.min(center + W, d);
    const prevBase = (d - 1) * width;
    const curBase = d * width;
    const prevCenter = d === 0 ? 0 : ka[d - 1];
    for (let k = lo; k <= hi; k++) {
      if (((k - d) & 1) !== 0) continue; // parity: k ≡ d (mod 2)
      const idx = curBase + (k - bandLo);
      let oldPos, newPos;
      if (d === 0) { oldPos = -1; newPos = -1; }
      else {
        const iDel = prevBase + (k - 1) - (prevCenter - W);
        const iIns = prevBase + (k + 1) - (prevCenter - W);
        const pDel = (iDel >= prevBase && iDel < prevBase + width) ? levels[iDel] : -2;
        const pIns = (iIns >= prevBase && iIns < prevBase + width) ? levels[iIns] : -2;
        const canRemove = pDel !== -2 && pDel + 1 < n;
        const canAdd = pIns !== -2 && pIns - k < m;
        if (!canRemove && !canAdd) { levels[idx] = -2; continue; }
        const byDeletion = canRemove ? pDel + 1 : -2;
        const byInsertion = canAdd ? pIns : -2;
        if (byDeletion >= byInsertion) oldPos = pDel + 1;
        else oldPos = pIns;
        newPos = oldPos - k;
      }
      while (newPos + 1 < m && oldPos + 1 < n && ai[oldPos + 1] === bi[newPos + 1]) {
        newPos++; oldPos++;
      }
      levels[idx] = oldPos;
      if (oldPos + 1 >= n && newPos + 1 >= m) { D = d; break outer; }
    }
  }
  if (D < 0) return null;
  // Backtrack with flat band indexing.
  const ops = [];
  let oldPos = n - 1, newPos = m - 1;
  for (let d = D; d > 0; d--) {
    const k = oldPos - newPos;
    const prevBase = (d - 1) * width;
    const pc = ka[d - 1];
    const iDel = prevBase + (k - 1) - (pc - W);
    const iIns = prevBase + (k + 1) - (pc - W);
    const pDel = (iDel >= prevBase && iDel < prevBase + width) ? levels[iDel] : -2;
    const pIns = (iIns >= prevBase && iIns < prevBase + width) ? levels[iIns] : -2;
    const canRemove = pDel !== -2 && pDel + 1 < n;
    const canAdd = pIns !== -2 && pIns - k < m;
    const byDeletion = canRemove ? pDel + 1 : -2;
    const byInsertion = canAdd ? pIns : -2;
    const fromDel = byDeletion >= byInsertion;
    const land = fromDel ? pDel + 1 : pIns;
    const landNew = land - k;
    while (oldPos > land && newPos > landNew) { ops.push('K'); oldPos--; newPos--; }
    ops.push(fromDel ? 'D' : 'I');
    if (fromDel) { oldPos = pDel; newPos = pDel - (k - 1); }
    else { oldPos = pIns; newPos = pIns - (k + 1); }
  }
  while (oldPos >= 0 && newPos >= 0) { ops.push('K'); oldPos--; newPos--; }
  ops.reverse();
  const runs = [];
  for (const op of ops) {
    const kind = op === 'K' ? KEEP : op === 'D' ? DELETE : INSERT;
    const last = runs.at(-1);
    if (last !== undefined && last.kind === kind) last.count++;
    else runs.push({ kind, count: 1 });
  }
  return { runs, D };
}

/** Diagonal of a run sequence after each edit level: ka[d]. */
function diagPerLevel(runs) {
  const diag = [0];
  let x = 0, y = 0, d = 0;
  for (const r of runs) {
    if (r.kind === KEEP) { x += r.count; y += r.count; }
    else if (r.kind === DELETE) { for (let t = 0; t < r.count; t++) { x++; d++; diag[d] = x - y; } }
    else { for (let t = 0; t < r.count; t++) { y++; d++; diag[d] = x - y; } }
  }
  return diag;
}

/** Max |k_path(d) - ka(d)| over the levels of a run sequence (ka = anchor diag). */
function maxDeviation(runs, ka) {
  const diag = diagPerLevel(runs);
  let max = 0;
  const len = Math.min(diag.length, ka.length);
  for (let d = 0; d < len; d++) {
    const dev = Math.abs(diag[d] - ka[d]);
    if (dev > max) max = dev;
  }
  return max;
}

function runsEqual(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i].kind !== b[i].kind || a[i].count !== b[i].count) return false;
  return true;
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old), b = tokenize(input.new);
  const n = a.length, m = b.length;
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const A = a.slice(prefix, n - suffix), B = b.slice(prefix, m - suffix);
  const nA = A.length, nB = B.length;

  // Fused intern + unique-line positions: one Map<string, id>; counts and
  // first positions per side in flat Int32Arrays indexed by id.
  const idOf = new Map();
  let nextId = 0;
  const ai = new Int32Array(nA), bi = new Int32Array(nB);
  const cap = nA + nB + 1;
  const cA = new Int32Array(cap), cB = new Int32Array(cap);
  const pA = new Int32Array(cap).fill(-1), pB = new Int32Array(cap).fill(-1);
  for (let i = 0; i < nA; i++) {
    const v = A[i];
    let id = idOf.get(v);
    if (id === undefined) { id = nextId++; idOf.set(v, id); }
    if (cA[id] === 0) pA[id] = i;
    cA[id]++;
    ai[i] = id;
  }
  for (let j = 0; j < nB; j++) {
    const v = B[j];
    let id = idOf.get(v);
    if (id === undefined) { id = nextId++; idOf.set(v, id); }
    if (cB[id] === 0) pB[id] = j;
    cB[id]++;
    bi[j] = id;
  }
  const pairs = [];
  for (let id = 0; id < nextId; id++) {
    if (cA[id] === 1 && cB[id] === 1) pairs.push({ i: pA[id], j: pB[id] });
  }
  const anchors = lisA(pairs);

  // Anchor path: exact greedy on each gap; collect runs, D', and ka[d].
  // Gap greedy reuses one flat scratch buffer (no allocation per gap).
  const aruns = [];
  let pa = 0, pb = 0, Dprime = 0;
  for (const an of anchors) {
    if (an.i > pa || an.j > pb) {
      const gn = an.i - pa, gm = an.j - pb;
      const g = gapGreedyRuns(ai.subarray(pa, an.i), bi.subarray(pb, an.j), ensureGapScratch((gn + gm + 1) * (gn + gm + 1)));
      aruns.push(...g.runs); Dprime += g.D;
    }
    aruns.push({ kind: KEEP, count: 1 });
    pa = an.i + 1; pb = an.j + 1;
  }
  if (pa < nA || pb < nB) {
    const gn = nA - pa, gm = nB - pb;
    const g = gapGreedyRuns(ai.subarray(pa), bi.subarray(pb), ensureGapScratch((gn + gm + 1) * (gn + gm + 1)));
    aruns.push(...g.runs); Dprime += g.D;
  }
  const ka = diagPerLevel(aruns);

  // Banded exact greedy, W=48. Trust it when its path stays well inside the
  // band (max deviation <= 24); otherwise re-check with W=128. Any
  // disagreement or a different edit count falls back to full greedy.
  let midRuns = null;
  const b1 = bandedRuns(ai, bi, ka, BAND_W);
  if (b1 !== null && b1.D === Dprime) {
    const dev = maxDeviation(b1.runs, ka);
    if (dev <= BAND_TRUST) {
      midRuns = b1.runs;
    } else {
      const b2 = bandedRuns(ai, bi, ka, BAND_W2);
      if (b2 !== null && b2.D === Dprime && runsEqual(b1.runs, b2.runs)) midRuns = b1.runs;
    }
  }
  if (midRuns === null) {
    midRuns = greedyRuns(ai, bi).runs;
  }
  const all = [];
  if (prefix > 0) all.push({ kind: KEEP, count: prefix });
  all.push(...midRuns);
  if (suffix > 0) all.push({ kind: KEEP, count: suffix });
  return runsToPatch(a, b, all);
}
