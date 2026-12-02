// Nonogram solver: exact line solving by dynamic programming, constraint
// propagation, and deterministic backtracking search that branches on whole
// line placements, most likely first.
//
// Input:  /input/<id>/puzzle.txt — "<width> <height>", then one line of block
//         lengths per row (top to bottom), then one per column (left to
//         right); an empty line's clue is "0".
// Output: /output/<id>/solution.txt — one line per row, '#' filled, '.' empty.
//
// Determinism: the search is budgeted by counted work (search nodes), never
// by the wall clock, the environment, or anything outside /bot, /input,
// /output and /tmp. Two runs on the same input write identical bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// --- puzzle ---------------------------------------------------------------

type Puzzle = {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
};

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.trim().split(/\s+/).map(Number);
  const clue = (l: string): number[] =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  return {
    width: width!,
    height: height!,
    rows: lines.slice(1, 1 + height!).map(clue),
    cols: lines.slice(1 + height!, 1 + height! + width!).map(clue),
  };
}

// --- line solving ---------------------------------------------------------
// A line of length n with block clues `blocks` and known cells `known`
// (-1 unknown, 0 empty, 1 filled). Returns the forced values for every cell
// (-1 where the line does not decide), the number of consistent placements
// (capped), and per cell how many of them fill that cell — or null when no
// placement is consistent with the known cells.
//
// Counting is done with two dynamic programs: cntPref[i][j] counts the ways
// to place the first j blocks within the first i cells, cntSuff[i][j] the
// ways to place blocks j.. within cells i... A cell is forced when every
// consistent placement agrees on it.

const COUNT_CAP = 1e9;

// Scratch buffers, reused across calls (solveLine is synchronous).
let scratchPref = new Uint32Array(0);
let scratchSuff = new Uint32Array(0);
let scratchCanFill = new Uint8Array(0);
let scratchCanEmpty = new Uint8Array(0);
let scratchFillPref = new Int32Array(0);
let scratchDiff = new Float64Array(0);

type LineResult = {
  forced: Int8Array;
  placements: number;
  fillCount: Float64Array;
};

function solveLine(n: number, blocks: number[], known: Int8Array): LineResult | null {
  const k = blocks.length;
  const W = k + 1;
  if (scratchPref.length < (n + 1) * W) {
    scratchPref = new Uint32Array((n + 1) * W * 2);
    scratchSuff = new Uint32Array((n + 1) * W * 2);
  }
  const cntPref = scratchPref;
  const cntSuff = scratchSuff;
  if (scratchCanFill.length < n) {
    scratchCanFill = new Uint8Array(n * 2);
    scratchCanEmpty = new Uint8Array(n * 2);
    scratchFillPref = new Int32Array(n * 2 + 1);
    scratchDiff = new Float64Array(n * 2 + 1);
  }
  const canFill = scratchCanFill;
  const canEmpty = scratchCanEmpty;
  for (let i = 0; i < n; i++) {
    canFill[i] = known[i] === 0 ? 0 : 1;
    canEmpty[i] = known[i] === 1 ? 0 : 1;
  }
  const fillPref = scratchFillPref;
  for (let i = 0; i < n; i++) fillPref[i + 1] = fillPref[i] + canFill[i];

  cntPref.fill(0, 0, (n + 1) * W);
  cntPref[0] = 1;
  for (let i = 1; i <= n; i++) {
    cntPref[i * W] = canEmpty[i - 1] ? cntPref[(i - 1) * W] : 0;
    for (let j = 1; j <= k; j++) {
      let v = canEmpty[i - 1] ? cntPref[(i - 1) * W + j] : 0;
      const s = i - blocks[j - 1]!;
      if (s >= 0 && fillPref[i] - fillPref[s] === i - s) {
        if (s === 0) {
          if (j === 1) v += 1;
        } else if (canEmpty[s - 1]) {
          v += cntPref[(s - 1) * W + (j - 1)];
        }
      }
      cntPref[i * W + j] = v > COUNT_CAP ? COUNT_CAP : v;
    }
  }
  const placements = cntPref[n * W + k];
  if (placements === 0) return null;

  cntSuff.fill(0, 0, (n + 1) * W);
  cntSuff[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    cntSuff[i * W + k] = canEmpty[i] ? cntSuff[(i + 1) * W + k] : 0;
    for (let j = k - 1; j >= 0; j--) {
      let v = canEmpty[i] ? cntSuff[(i + 1) * W + j] : 0;
      const e = i + blocks[j]!;
      if (e <= n && fillPref[e] - fillPref[i] === e - i) {
        if (e === n) {
          if (j === k - 1) v += 1;
        } else if (canEmpty[e]) {
          v += cntSuff[(e + 1) * W + (j + 1)];
        }
      }
      cntSuff[i * W + j] = v > COUNT_CAP ? COUNT_CAP : v;
    }
  }

  // Fill counts via difference arrays: each (block, start) pair contributes
  // preWays * sufWays to every cell the block covers.
  const diff = scratchDiff;
  diff.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const b = blocks[j]!;
    for (let s = 0; s + b <= n; s++) {
      const e = s + b;
      if (fillPref[e] - fillPref[s] !== e - s) continue;
      let pre = 0;
      if (s === 0) pre = j === 0 ? 1 : 0;
      else if (canEmpty[s - 1]) pre = cntPref[(s - 1) * W + j];
      if (pre === 0) continue;
      let suf = 0;
      if (e === n) suf = j === k - 1 ? 1 : 0;
      else if (canEmpty[e]) suf = cntSuff[(e + 1) * W + (j + 1)];
      if (suf === 0) continue;
      let contrib = pre * suf;
      if (contrib > COUNT_CAP) contrib = COUNT_CAP;
      diff[s] += contrib;
      diff[e] -= contrib;
    }
  }
  const forced = new Int8Array(n).fill(-1);
  const fillCount = new Float64Array(n);
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += diff[i];
    const fillWays = run > COUNT_CAP ? COUNT_CAP : run;
    fillCount[i] = fillWays;
    // Every placement fills the cell or leaves it empty, so when the counts
    // are exact (placements below the cap) the empty count is the difference.
    // At the cap, fall back to the direct sum (only its zero/non-zero matters).
    let emptyWays: number;
    if (placements < COUNT_CAP) {
      emptyWays = placements - fillWays;
    } else {
      emptyWays = 0;
      if (canEmpty[i]) {
        for (let j = 0; j <= k; j++) {
          emptyWays += cntPref[i * W + j] * cntSuff[(i + 1) * W + j];
          if (emptyWays > 0) break;
        }
      }
    }
    if (fillWays === 0 && emptyWays === 0) return null;
    if (fillWays > 0 && emptyWays === 0) forced[i] = 1;
    else if (emptyWays > 0 && fillWays === 0) forced[i] = 0;
  }
  return { forced, placements, fillCount };
}

// Do a finished line's cells match its clue exactly?
function lineMatches(n: number, blocks: number[], cells: Int8Array): boolean {
  let bi = 0;
  let run = 0;
  for (let i = 0; i < n; i++) {
    if (cells[i] === 1) {
      run++;
    } else if (run > 0) {
      if (bi >= blocks.length || blocks[bi] !== run) return false;
      bi++;
      run = 0;
    }
  }
  if (run > 0) {
    if (bi >= blocks.length || blocks[bi] !== run) return false;
    bi++;
  }
  return bi === blocks.length;
}

// --- solver ---------------------------------------------------------------

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// Work budget: counted search nodes. Deterministic across
// runs and machines.
let nodeBudget = 0;
let nodesUsed = 0;

class Solver {
  p: Puzzle;
  grid: Int8Array; // row-major, -1 unknown, 0 empty, 1 filled
  unknown: number;
  linePlacements: Float64Array;
  lineFillCounts: (Float64Array | null)[];

  constructor(p: Puzzle) {
    this.p = p;
    this.grid = new Int8Array(p.width * p.height).fill(UNKNOWN);
    this.unknown = p.width * p.height;
    this.linePlacements = new Float64Array(p.width + p.height).fill(Infinity);
    this.lineFillCounts = new Array(p.width + p.height).fill(null);
  }

  clone(): Solver {
    const s = new Solver(this.p);
    s.grid.set(this.grid);
    s.unknown = this.unknown;
    // Placement counts stay valid for lines the branch cell does not touch;
    // the lines it does touch are re-solved by the child's propagation.
    s.linePlacements.set(this.linePlacements);
    for (let i = 0; i < this.lineFillCounts.length; i++) s.lineFillCounts[i] = this.lineFillCounts[i];
    return s;
  }

  rowCells(y: number, out: Int8Array): void {
    out.set(this.grid.subarray(y * this.p.width, (y + 1) * this.p.width));
  }

  colCells(x: number, out: Int8Array): void {
    for (let y = 0; y < this.p.height; y++) out[y] = this.grid[y * this.p.width + x];
  }

  setCell(x: number, y: number, v: number): void {
    const idx = y * this.p.width + x;
    if (this.grid[idx] === UNKNOWN) this.unknown--;
    this.grid[idx] = v;
  }

  // Propagate line solving to a fixed point. Returns 'solved' | 'stalled' |
  // 'contradiction'. Seed rows/cols are the only lines (re-)solved first;
  // changed lines enqueue their perpendicular. Passing null seeds every line.
  propagate(seedRows: number[] | null, seedCols: number[] | null): string {
    const { width: w, height: h } = this.p;
    const rowQ: number[] = [];
    const colQ: number[] = [];
    const inRowQ = new Uint8Array(h);
    const inColQ = new Uint8Array(w);
    if (seedRows === null) {
      for (let y = 0; y < h; y++) { rowQ.push(y); inRowQ[y] = 1; }
    } else {
      for (const y of seedRows) { rowQ.push(y); inRowQ[y] = 1; }
    }
    if (seedCols === null) {
      for (let x = 0; x < w; x++) { colQ.push(x); inColQ[x] = 1; }
    } else {
      for (const x of seedCols) { colQ.push(x); inColQ[x] = 1; }
    }
    const buf = new Int8Array(Math.max(w, h));
    let guard = 0;
    while (rowQ.length > 0 || colQ.length > 0) {
      if (++guard > 200000) return 'stalled'; // safety; deterministic
      while (rowQ.length > 0) {
        const y = rowQ.pop()!;
        inRowQ[y] = 0;
        this.rowCells(y, buf);
        let hasUnknown = false;
        for (let x = 0; x < w; x++) if (buf[x] === UNKNOWN) { hasUnknown = true; break; }
        if (!hasUnknown) {
          // Nothing left to force, but the finished line must still match
          // its clue, or the branch that filled it is contradictory.
          if (!lineMatches(w, this.p.rows[y]!, buf)) return 'contradiction';
          this.linePlacements[y] = 1;
          const fc = new Float64Array(w);
          for (let x = 0; x < w; x++) fc[x] = buf[x] === 1 ? 1 : 0;
          this.lineFillCounts[y] = fc;
          continue;
        }
        const r = solveLine(w, this.p.rows[y]!, buf.subarray(0, w));
        if (r === null) return 'contradiction';
        this.linePlacements[y] = r.placements;
        this.lineFillCounts[y] = r.fillCount;
        for (let x = 0; x < w; x++) {
          const f = r.forced[x]!;
          if (f !== UNKNOWN && this.grid[y * w + x] === UNKNOWN) {
            this.setCell(x, y, f);
            if (!inColQ[x]) { colQ.push(x); inColQ[x] = 1; }
          }
        }
      }
      while (colQ.length > 0) {
        const x = colQ.pop()!;
        inColQ[x] = 0;
        this.colCells(x, buf);
        let hasUnknown = false;
        for (let y = 0; y < h; y++) if (buf[y] === UNKNOWN) { hasUnknown = true; break; }
        if (!hasUnknown) {
          if (!lineMatches(h, this.p.cols[x]!, buf)) return 'contradiction';
          this.linePlacements[h + x] = 1;
          const fc = new Float64Array(h);
          for (let y = 0; y < h; y++) fc[y] = buf[y] === 1 ? 1 : 0;
          this.lineFillCounts[h + x] = fc;
          continue;
        }
        const r = solveLine(h, this.p.cols[x]!, buf.subarray(0, h));
        if (r === null) return 'contradiction';
        this.linePlacements[h + x] = r.placements;
        this.lineFillCounts[h + x] = r.fillCount;
        for (let y = 0; y < h; y++) {
          const f = r.forced[y]!;
          if (f !== UNKNOWN && this.grid[y * w + x] === UNKNOWN) {
            this.setCell(x, y, f);
            if (!inRowQ[y]) { rowQ.push(y); inRowQ[y] = 1; }
          }
        }
      }
    }
    return this.unknown === 0 ? 'solved' : 'stalled';
  }

  // The line with the fewest consistent placements (> 1), or -1.
  mostConstrainedLine(): number {
    let best = -1;
    let bestCount = Infinity;
    for (let i = 0; i < this.linePlacements.length; i++) {
      const c = this.linePlacements[i]!;
      if (c > 1 && c < bestCount) { bestCount = c; best = i; }
    }
    return best;
  }

  // Pick the branching cell: the unknown cell of the most constrained line
  // whose filled/empty split is most balanced. Returns [x, y, tryFilled].
  pickBranch(): [number, number, boolean] {
    const { width: w, height: h } = this.p;
    const line = this.mostConstrainedLine();
    if (line < 0) {
      for (let idx = 0; idx < this.grid.length; idx++) {
        if (this.grid[idx] === UNKNOWN) return [idx % w, Math.floor(idx / w), true];
      }
      return [0, 0, true];
    }
    let bx = 0;
    let by = 0;
    let bestBal = -1;
    let bestFill = true;
    const isRow = line < h;
    const len = isRow ? w : h;
    const fc = this.lineFillCounts[line]!;
    const total = this.linePlacements[line]!;
    for (let i = 0; i < len; i++) {
      const x = isRow ? i : line - h;
      const y = isRow ? line : i;
      if (this.grid[y * w + x] !== UNKNOWN) continue;
      const f = fc[i]!;
      const bal = Math.min(f, total - f);
      if (bal > bestBal) {
        bestBal = bal;
        bx = x;
        by = y;
        bestFill = f * 2 >= total;
      }
    }
    return [bx, by, bestFill];
  }
}

// Generate up to `cap` placements of a line, best first. A placement is
// scored by the log-likelihood of its cells under the perpendicular lines'
// fill probabilities (each perpendicular line's fill count over its
// placements), so the placements most consistent with the rest of the grid
// come first. Best-first search over the block positions, with a fixed
// tie-break, so the order is deterministic. Returns fewer than `cap` when
// the line has fewer consistent placements, or none when it has none.
// The expansion cap bounds the work per call; the best placements are
// found first, so a capped run still returns the top ones it reached.
function topPlacements(s: Solver, line: number, cap: number): Int8Array[] {
  const { width: w, height: h } = s.p;
  const isRow = line < h;
  const len = isRow ? w : h;
  const blocks = isRow ? s.p.rows[line]! : s.p.cols[line - h]!;
  const k = blocks.length;
  const known = new Int8Array(len);
  if (isRow) s.rowCells(line, known);
  else s.colCells(line - h, known);
  if (k === 0) {
    for (let i = 0; i < len; i++) if (known[i] === 1) return [];
    return [new Int8Array(len)];
  }
  // Per-cell log-likelihood of filled / empty, from the perpendicular line.
  const logF = new Float64Array(len);
  const logE = new Float64Array(len);
  for (let i = 0; i < len; i++) {
    const x = isRow ? i : line - h;
    const y = isRow ? line : i;
    const perp = isRow ? h + x : y;
    const fc = s.lineFillCounts[perp];
    let p = 0.5;
    if (fc !== null) {
      const total = s.linePlacements[perp]!;
      if (total > 0 && total < Infinity) p = fc[isRow ? y : x]! / total;
    }
    if (p < 1e-6) p = 1e-6;
    if (p > 1 - 1e-6) p = 1 - 1e-6;
    logF[i] = Math.log(p);
    logE[i] = Math.log(1 - p);
  }
  const prefF = new Float64Array(len + 1);
  const prefE = new Float64Array(len + 1);
  for (let i = 0; i < len; i++) {
    prefF[i + 1] = prefF[i] + logF[i];
    prefE[i + 1] = prefE[i] + logE[i];
  }
  const rangeF = (a: number, b: number): number => prefF[b] - prefF[a];
  const rangeE = (a: number, b: number): number => prefE[b] - prefE[a];
  // Minimum cells needed from block j onward (blocks + mandatory gaps).
  const minNeed = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) minNeed[j] = minNeed[j + 1] + blocks[j]! + (j < k - 1 ? 1 : 0);

  // A state is one partial placement: blocks 0..j-1 placed, the next block
  // starts at or after pos, with this log-likelihood score. States are kept
  // in a binary heap, best first; `parent` chains back to the start, so no
  // start list is copied per state. For one (j, pos) only the four
  // best-scoring states are kept: the future of a partial placement depends
  // only on j and pos, so keeping a few best histories per (j, pos) bounds
  // the heap to about 4 x k x n states while preserving the diversity the
  // top placements need. This keeps the call fast even when the line has
  // hundreds of thousands of placements.
  type State = { j: number; pos: number; score: number; seq: number; parent: State | null; start: number };
  const heap: State[] = [];
  const bestAt = new Map<number, number[]>();
  const heapPush = (st: State): void => {
    const key = st.j * (len + 1) + st.pos;
    let kept = bestAt.get(key);
    if (kept === undefined) {
      kept = [];
      bestAt.set(key, kept);
    }
    if (kept.length >= 4) {
      let worst = 0;
      for (let i = 1; i < kept.length; i++) if (kept[i]! < kept[worst]!) worst = i;
      if (st.score <= kept[worst]!) return;
      kept[worst] = st.score;
    } else {
      kept.push(st.score);
    }
    let i = heap.length - 1;
    while (i > 0) {
      const parent = (i - 1) >> 1;
      const a = heap[i]!;
      const b = heap[parent]!;
      if (a.score > b.score || (a.score === b.score && a.seq < b.seq)) {
        heap[i] = b;
        heap[parent] = a;
        i = parent;
      } else break;
    }
  };
  const heapPop = (): State => {
    const top = heap[0]!;
    const last = heap.pop()!;
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1;
        const r = l + 1;
        let best = i;
        for (const c of [l, r]) {
          if (c < heap.length) {
            const a = heap[c]!;
            const b = heap[best]!;
            if (a.score > b.score || (a.score === b.score && a.seq < b.seq)) best = c;
          }
        }
        if (best === i) break;
        const tmp = heap[i]!;
        heap[i] = heap[best]!;
        heap[best] = tmp;
        i = best;
      }
    }
    return top;
  };

  const out: Int8Array[] = [];
  let seq = 0;
  let expansions = 0;
  heapPush({ j: 0, pos: 0, score: 0, seq: seq++, parent: null, start: -1 });
  while (heap.length > 0 && out.length < cap && expansions < 4000) {
    const st = heapPop();
    if (st.j === k) {
      // Cells after the last block must be empty.
      let ok = true;
      for (let i = st.pos; i < len; i++) if (known[i] === 1) { ok = false; break; }
      if (!ok) continue;
      const pl = new Int8Array(len);
      let cur: State | null = st;
      while (cur !== null && cur.parent !== null) {
        const s0 = cur.start;
        for (let i = s0; i < s0 + blocks[cur.j - 1]!; i++) pl[i] = 1;
        cur = cur.parent;
      }
      out.push(pl);
      continue;
    }
    expansions++;
    const b = blocks[st.j]!;
    for (let start = st.pos; start + b <= len && len - start >= minNeed[st.j]; start++) {
      let ok = true;
      for (let i = st.pos; i < start; i++) if (known[i] === 1) { ok = false; break; }
      if (!ok) break;
      for (let i = start; i < start + b; i++) if (known[i] === 0) { ok = false; break; }
      if (!ok) continue;
      if (st.j < k - 1 && (start + b >= len || known[start + b] === 1)) continue;
      let score = st.score + rangeE(st.pos, start) + rangeF(start, start + b);
      let nextPos = start + b;
      if (st.j < k - 1) {
        score += logE[start + b];
        nextPos = start + b + 1;
      }
      heapPush({ j: st.j + 1, pos: nextPos, score, seq: seq++, parent: st, start });
    }
  }
  return out;
}

function search(s: Solver, seedRows: number[] | null, seedCols: number[] | null): Solver | null {
  if (nodeBudget <= 0) return null;
  nodeBudget--;
  nodesUsed++;
  const status = s.propagate(seedRows, seedCols);
  if (status === 'solved') return s;
  if (status === 'contradiction') return null;
  if (nodeBudget <= 0) return null;

  // Branch over the most constrained line's placements, most likely first.
  // Setting a whole line at once collapses the perpendicular lines far
  // faster than branching on a single cell, which matters when line solving
  // alone forces almost nothing.
  const { width: w, height: h } = s.p;
  const line = s.mostConstrainedLine();
  if (line >= 0) {
    const placements = topPlacements(s, line, 24);
    if (placements.length >= 2) {
      const isRow = line < h;
      const len = isRow ? w : h;
      for (const pl of placements) {
        const child = s.clone();
        const touched: number[] = [];
        for (let i = 0; i < len; i++) {
          const x = isRow ? i : line - h;
          const y = isRow ? line : i;
          if (child.grid[y * w + x] === UNKNOWN) {
            child.setCell(x, y, pl[i]!);
            touched.push(i);
          }
        }
        const r = search(
          child,
          isRow ? [line] : touched,
          isRow ? touched : [line - h],
        );
        if (r !== null) return r;
        if (nodeBudget <= 0) return null;
      }
      return null;
    }
  }
  const [x, y, tryFilled] = s.pickBranch();
  const first = tryFilled ? FILLED : EMPTY;
  const second = tryFilled ? EMPTY : FILLED;
  for (const v of [first, second]) {
    const child = s.clone();
    child.setCell(x, y, v);
    const r = search(child, [y], [x]);
    if (r !== null) return r;
    if (nodeBudget <= 0) return null;
  }
  return null;
}

function solvePuzzle(p: Puzzle, budget: number): { grid: Int8Array; solved: boolean } {
  nodeBudget = budget;
  nodesUsed = 0;
  const s = new Solver(p);
  const r = search(s, null, null);
  if (r !== null) return { grid: r.grid, solved: true };
  // Budget exhausted (a solution exists for every puzzle). Answer with the
  // partial grid, unknowns left empty: a valid format that scores 0 on this
  // instance rather than no answer at all.
  const g = s.grid;
  for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) g[i] = EMPTY;
  return { grid: g, solved: false };
}

function gridText(p: Puzzle, grid: Int8Array): string {
  const lines: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

// --- main -----------------------------------------------------------------

function main(): void {
  const ids = readdirSync(INPUT_DIR).sort();
  // One work budget for the whole set, shared across puzzles in order, so
  // the run stays far inside the 60 s wall whatever the set looks like.
  let globalBudget = 20000;
  for (const id of ids) {
    const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
    const p = parsePuzzle(text);
    const cells = p.width * p.height;
    // Per-puzzle cap spreads the shared budget across the set instead of
    // letting one hard puzzle eat it all: the later 60-70 puzzles keep a
    // real share, so an easier one among them still gets its chance.
    const budget = Math.max(1, Math.min(2500 + cells, 2200 + Math.floor(cells / 2), globalBudget));
    const { grid, solved } = solvePuzzle(p, budget);
    globalBudget -= nodesUsed;
    if (process.env.MAKEFUN_DEBUG) {
      console.error(`${id} ${p.width}x${p.height} solved=${solved} nodes=${nodesUsed}`);
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(p, grid));
  }
}

main();
