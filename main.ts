// gogo-nonogram-solver — deterministic nonogram solver for make.fun
// nonogram-solver-01-run-20261202.
//
// Method: exact line solving by forward/backward placement DP, iterated to
// a fixed point, then single-cell probing (try both values, keep what is
// forced), then DFS backtracking on the most constrained line (fewest
// feasible placements). Any grid satisfying every clue scores; uniqueness
// is not required.
//
// Determinism: every budget is a count of work (line solves, probe
// attempts, DFS nodes) — the program never reads the wall clock, the
// environment, or any file outside /input and /bot. Two runs on the same
// set write byte-identical outputs.
//
// Run: node main.ts  (reads /input/<id>/puzzle.txt, writes
// /output/<id>/solution.txt). Locally, MAKEFUN_INPUT_DIR and
// MAKEFUN_OUTPUT_DIR override the paths, as in the kit's starter.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---- Fixed work budgets (deterministic; tuned on the practice set) ----
const MAX_STEPS_PER_PUZZLE = 60000; // line solves per puzzle (all phases)
const MAX_PROBES_PER_PUZZLE = 8000; // single-cell probe attempts per puzzle
const MAX_PROBE_ROUNDS = 4;
const MAX_DFS_NODES_PER_PUZZLE = 12000;
const MAX_DFS_DEPTH = 400;
const COUNT_CAP = 128; // placement-count cap when picking a branch line

// propagate() result codes
const OK = 1;
const CONTRADICTION = 0;
const BUDGET_OUT = -1;

// ---- scratch buffers for the line DP (reused, never reallocated hot) ----
const SCRATCH = 128 * 128;
const prefBuf = new Uint8Array(SCRATCH);
const suffBuf = new Uint8Array(SCRATCH);

/**
 * Exact line solve. line[i]: -1 unknown, 0 empty, 1 filled. clue: block
 * lengths. Writes into ded[i]: -1 no forced value, else 0/1 for unknown
 * cells that are forced. Returns false when no placement is consistent
 * with the known cells (contradiction).
 */
function lineSolve(line, n, clue, ded) {
  const m = clue.length;
  const stride = m + 1;
  const size = (n + 1) * stride;
  const pref = size <= SCRATCH ? prefBuf : new Uint8Array(size);
  const suff = size <= SCRATCH ? suffBuf : new Uint8Array(size);
  // pref[i][k]: first k blocks fit in cells [0, i). Blocks need a one-cell
  // empty gap between them; the gap cell is checked by the caller side.
  pref.fill(0, 0, size);
  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    const base = i * stride;
    const prev = (i - 1) * stride;
    pref[base] = line[i - 1] !== 1 && pref[prev] ? 1 : 0;
    for (let k = 1; k <= m; k++) {
      let v = 0;
      if (line[i - 1] !== 1 && pref[prev + k]) {
        v = 1; // cell i-1 empty, first k blocks already placed before it
      } else {
        const b = clue[k - 1];
        if (i >= b) {
          let fits = 1;
          for (let j = i - b; j < i; j++) if (line[j] === 0) { fits = 0; break; }
          if (fits) {
            // cell i-b-1 (when it exists) must stay empty: blocks need a gap.
            if (i - b === 0) { if (k === 1) v = 1; }
            else if (line[i - b - 1] !== 1 && pref[(i - b - 1) * stride + (k - 1)]) v = 1;
          }
        }
      }
      pref[base + k] = v;
    }
  }
  if (!pref[n * stride + m]) return false;
  // suff[i][k]: blocks k.. fit in cells [i, n).
  suff.fill(0, 0, size);
  suff[n * stride + m] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * stride;
    const next = (i + 1) * stride;
    suff[base + m] = line[i] !== 1 && suff[next + m] ? 1 : 0;
    for (let k = m - 1; k >= 0; k--) {
      let v = 0;
      if (line[i] !== 1 && suff[next + k]) {
        v = 1; // cell i empty, blocks k.. placed after it
      } else {
        const b = clue[k];
        if (i + b <= n) {
          let fits = 1;
          for (let j = i; j < i + b; j++) if (line[j] === 0) { fits = 0; break; }
          if (fits) {
            // cell i+b (when it exists) must stay empty: blocks need a gap.
            if (i + b === n) { if (k + 1 === m) v = 1; }
            else if (line[i + b] !== 1 && suff[(i + b + 1) * stride + (k + 1)]) v = 1;
          }
        }
      }
      suff[base + k] = v;
    }
  }
  // Deductions for unknown cells.
  for (let i = 0; i < n; i++) {
    ded[i] = -1;
    if (line[i] !== -1) continue;
    let canEmpty = false;
    for (let k = 0; k <= m; k++) {
      if (pref[i * stride + k] && suff[(i + 1) * stride + k]) { canEmpty = true; break; }
    }
    if (!canEmpty) { ded[i] = 1; continue; }
    let canFill = false;
    outer: for (let k = 0; k < m; k++) {
      const b = clue[k];
      const sMin = Math.max(0, i - b + 1);
      const sMax = Math.min(i, n - b);
      for (let s = sMin; s <= sMax; s++) {
        let fits = 1;
        for (let j = s; j < s + b; j++) if (line[j] === 0) { fits = 0; break; }
        if (!fits) continue;
        // Separator before the block: cell s-1 empty (or s==0 with k==0).
        if (s === 0) { if (k !== 0) continue; }
        else if (line[s - 1] === 1 || !pref[(s - 1) * stride + k]) continue;
        // Separator after the block: cell s+b empty (or s+b==n with k+1==m).
        if (s + b === n) { if (k + 1 === m) { canFill = true; break outer; } }
        else if (line[s + b] !== 1 && suff[(s + b + 1) * stride + (k + 1)]) { canFill = true; break outer; }
      }
    }
    if (!canFill) ded[i] = 0;
  }
  return true;
}

/** Count feasible placements of a line, capped at cap+1. */
function countPlacements(line, n, clue, cap) {
  const m = clue.length;
  const stride = m + 1;
  const f = new Float64Array((n + 1) * stride);
  f[0] = 1;
  for (let i = 1; i <= n; i++) {
    const base = i * stride;
    const prev = (i - 1) * stride;
    f[base] = line[i - 1] !== 1 ? f[prev] : 0;
    for (let k = 1; k <= m; k++) {
      let v = line[i - 1] !== 1 ? f[prev + k] : 0;
      const b = clue[k - 1];
      if (i >= b) {
        let fits = 1;
        for (let j = i - b; j < i; j++) if (line[j] === 0) { fits = 0; break; }
        if (fits) {
          // cell i-b-1 (when it exists) must stay empty: blocks need a gap.
          if (i - b === 0) { if (k === 1) v += 1; }
          else if (line[i - b - 1] !== 1) v += f[(i - b - 1) * stride + (k - 1)];
        }
      }
      f[base + k] = v > cap ? cap + 1 : v;
    }
  }
  return f[n * stride + m];
}

/**
 * Propagate line deductions to a fixed point. queue holds line ids:
 * 0..h-1 rows, h..h+w-1 columns. seedRow/seedCol (>=0) seed the queue
 * instead of all lines (initAll=false). Returns OK / CONTRADICTION /
 * BUDGET_OUT. work.steps counts line solves against the puzzle budget.
 */
function propagate(w, h, rows, cols, g, work, initAll, seedRow, seedCol) {
  const total = w + h;
  const inQ = new Uint8Array(total);
  const q = [];
  const push = (id) => { if (!inQ[id]) { inQ[id] = 1; q.push(id); } };
  if (initAll) {
    for (let i = 0; i < total; i++) push(i);
  } else {
    if (seedRow >= 0) push(seedRow);
    if (seedCol >= 0) push(h + seedCol);
  }
  const line = new Int8Array(Math.max(w, h));
  const ded = new Int8Array(Math.max(w, h));
  while (q.length > 0) {
    const id = q.pop();
    inQ[id] = 0;
    const isRow = id < h;
    const idx = isRow ? id : id - h;
    const n = isRow ? w : h;
    const clue = isRow ? rows[idx] : cols[idx];
    for (let i = 0; i < n; i++) line[i] = isRow ? g[idx * w + i] : g[i * w + idx];
    if (work.steps >= MAX_STEPS_PER_PUZZLE) return BUDGET_OUT;
    work.steps++;
    if (!lineSolve(line, n, clue, ded)) return CONTRADICTION;
    for (let i = 0; i < n; i++) {
      if (ded[i] === -1) continue;
      const pos = isRow ? idx * w + i : i * w + idx;
      if (g[pos] !== -1) continue;
      g[pos] = ded[i];
      if (isRow) push(h + i); else push(i);
    }
  }
  return OK;
}

function isSolved(g) {
  for (let i = 0; i < g.length; i++) if (g[i] === -1) return false;
  return true;
}

/**
 * Single-cell probing: for each unknown cell, try both values with
 * propagation; if one contradicts, the other is forced. Repeats rounds
 * until a round makes no progress. Returns OK / CONTRADICTION / BUDGET_OUT.
 */
function probe(w, h, rows, cols, g, work) {
  for (let round = 0; round < MAX_PROBE_ROUNDS; round++) {
    let progress = false;
    for (let pos = 0; pos < g.length; pos++) {
      if (g[pos] !== -1) continue;
      if (work.probes >= MAX_PROBES_PER_PUZZLE) return BUDGET_OUT;
      const y = Math.floor(pos / w);
      const x = pos % w;
      let forced = -1;
      for (let v = 0; v <= 1; v++) {
        work.probes++;
        const g2 = g.slice();
        g2[pos] = v;
        const r = propagate(w, h, rows, cols, g2, work, false, y, x);
        if (r === BUDGET_OUT) return BUDGET_OUT;
        if (r === CONTRADICTION) { forced = 1 - v; break; }
      }
      if (forced !== -1) {
        g[pos] = forced;
        const r = propagate(w, h, rows, cols, g, work, false, y, x);
        if (r === BUDGET_OUT) return BUDGET_OUT;
        if (r === CONTRADICTION) return CONTRADICTION;
        progress = true;
      }
    }
    if (!progress) break;
  }
  return OK;
}

/**
 * DFS backtracking on the most constrained line. g is at a fixed point on
 * entry. On success g holds a full solution. Returns OK (solved) /
 * CONTRADICTION (no solution in this subtree) / BUDGET_OUT.
 */
function dfs(w, h, rows, cols, g, work, depth) {
  if (isSolved(g)) return OK;
  if (depth >= MAX_DFS_DEPTH) return BUDGET_OUT;
  if (work.nodes >= MAX_DFS_NODES_PER_PUZZLE) return BUDGET_OUT;
  const line = new Int8Array(Math.max(w, h));
  const ded = new Int8Array(Math.max(w, h));
  // Pick the line with the fewest feasible placements (>1) that still
  // has unknown cells; among its cells, the first that differs across
  // placements becomes the branch cell.
  let bestCount = Infinity;
  let bestIsRow = true;
  let bestIdx = -1;
  for (let r = 0; r < h; r++) {
    let unknown = false;
    for (let x = 0; x < w; x++) if (g[r * w + x] === -1) { unknown = true; break; }
    if (!unknown) continue;
    for (let x = 0; x < w; x++) line[x] = g[r * w + x];
    const c = countPlacements(line, w, rows[r], COUNT_CAP);
    if (c > 1 && c < bestCount) { bestCount = c; bestIsRow = true; bestIdx = r; }
  }
  for (let c = 0; c < w; c++) {
    let unknown = false;
    for (let y = 0; y < h; y++) if (g[y * w + c] === -1) { unknown = true; break; }
    if (!unknown) continue;
    for (let y = 0; y < h; y++) line[y] = g[y * w + c];
    const cnt = countPlacements(line, h, cols[c], COUNT_CAP);
    if (cnt > 1 && cnt < bestCount) { bestCount = cnt; bestIsRow = false; bestIdx = c; }
  }
  if (bestIdx === -1) return CONTRADICTION; // unknowns but no line can move: stuck
  const n = bestIsRow ? w : h;
  const clue = bestIsRow ? rows[bestIdx] : cols[bestIdx];
  for (let i = 0; i < n; i++) {
    line[i] = bestIsRow ? g[bestIdx * w + i] : g[i * w + bestIdx];
  }
  if (!lineSolve(line, n, clue, ded)) return CONTRADICTION;
  let bx = -1;
  let by = -1;
  for (let i = 0; i < n; i++) {
    if (line[i] === -1 && ded[i] === -1) {
      if (bestIsRow) { by = bestIdx; bx = i; } else { by = i; bx = bestIdx; }
      break;
    }
  }
  if (bx === -1) return CONTRADICTION;
  const pos = by * w + bx;
  for (let v = 1; v >= 0; v--) {
    if (work.nodes >= MAX_DFS_NODES_PER_PUZZLE) return BUDGET_OUT;
    work.nodes++;
    const g2 = g.slice();
    g2[pos] = v;
    const r = propagate(w, h, rows, cols, g2, work, false, by, bx);
    if (r === BUDGET_OUT) return BUDGET_OUT;
    if (r === CONTRADICTION) continue;
    const s = dfs(w, h, rows, cols, g2, work, depth + 1);
    if (s === OK) { g.set(g2); return OK; }
    if (s === BUDGET_OUT) return BUDGET_OUT;
  }
  return CONTRADICTION;
}

/** Solve one puzzle; always returns a format-valid grid (unknowns as '.'). */
function solvePuzzle(puzzle) {
  const { w, h, rows, cols } = puzzle;
  const g = new Int8Array(w * h).fill(-1);
  const work = { steps: 0, probes: 0, nodes: 0 };
  let r = propagate(w, h, rows, cols, g, work, true, -1, -1);
  if (r === OK && !isSolved(g)) r = probe(w, h, rows, cols, g, work);
  if (r === OK && !isSolved(g)) {
    const s = dfs(w, h, rows, cols, g, work, 0);
    if (s === OK) r = OK;
  }
  void r;
  return g;
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + h).map(clue);
  const cols = lines.slice(1 + h, 1 + h + w).map(clue);
  return { w, h, rows, cols };
}

function gridText(puzzle, g) {
  const out = [];
  for (let y = 0; y < puzzle.h; y++) {
    let row = '';
    for (let x = 0; x < puzzle.w; x++) row += g[y * puzzle.w + x] === 1 ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

for (const id of readdirSync(INPUT_DIR).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
  const g = solvePuzzle(puzzle);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(puzzle, g));
}
