// Nonogram solver: fast line propagation over a block automaton, then
// probing search. Work is budgeted by line-solve counts, never by the
// clock, so two executions of the same set produce identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// A line automaton: states are (block b, run r), flattened. emptyNext /
// fillNext give the next state or -1. endOk marks states that may end.
function makeAutomaton(clues) {
  const blocks = clues.length;
  const offset = [];
  let total = 0;
  for (let b = 0; b <= blocks; b++) { offset.push(total); total += (b < blocks ? clues[b] : 0) + 1; }
  const emptyNext = new Int32Array(total).fill(-1);
  const fillNext = new Int32Array(total).fill(-1);
  const endOk = new Uint8Array(total);
  for (let b = 0; b <= blocks; b++) {
    const maxRun = b < blocks ? clues[b] : 0;
    for (let r = 0; r <= maxRun; r++) {
      const s = offset[b] + r;
      if (r === 0) emptyNext[s] = s;
      else if (r === clues[b] && b < blocks) emptyNext[s] = offset[b + 1];
      if (b < blocks && r < clues[b]) fillNext[s] = offset[b] + r + 1;
    }
  }
  endOk[offset[blocks]] = 1;
  if (blocks > 0) endOk[offset[blocks - 1] + clues[blocks - 1]] = 1;
  return { total, emptyNext, fillNext, endOk };
}

// Solve one line in place: cells is a scratch Int8Array view of length n.
// Returns false on contradiction; writes forced values into `out`.
function solveLine(auto, cells, n, out, fwd, bwd) {
  const S = auto.total;
  fwd.fill(0, 0, (n + 1) * S);
  fwd[0] = 1;
  for (let i = 0; i < n; i++) {
    const cell = cells[i];
    const base = i * S, next = (i + 1) * S;
    let any = 0;
    for (let s = 0; s < S; s++) {
      if (!fwd[base + s]) continue;
      if (cell !== 1 && auto.emptyNext[s] >= 0) { fwd[next + auto.emptyNext[s]] = 1; any = 1; }
      if (cell !== 0 && auto.fillNext[s] >= 0) { fwd[next + auto.fillNext[s]] = 1; any = 1; }
    }
    if (!any) return false;
  }
  bwd.fill(0, 0, (n + 1) * S);
  let anyEnd = 0;
  for (let s = 0; s < S; s++) if (fwd[n * S + s] && auto.endOk[s]) { bwd[n * S + s] = 1; anyEnd = 1; }
  if (!anyEnd) return false;
  for (let i = n - 1; i >= 0; i--) {
    const cell = cells[i];
    const base = i * S, next = (i + 1) * S;
    for (let s = 0; s < S; s++) {
      if (!fwd[base + s]) continue;
      if (cell !== 1 && auto.emptyNext[s] >= 0 && bwd[next + auto.emptyNext[s]]) bwd[base + s] = 1;
      else if (cell !== 0 && auto.fillNext[s] >= 0 && bwd[next + auto.fillNext[s]]) bwd[base + s] = 1;
    }
  }
  for (let i = 0; i < n; i++) {
    out[i] = cells[i];
    if (cells[i] !== -1) continue;
    const base = i * S, next = (i + 1) * S;
    let canFill = 0, canEmpty = 0;
    for (let s = 0; s < S; s++) {
      if (!bwd[base + s]) continue;
      if (auto.emptyNext[s] >= 0 && bwd[next + auto.emptyNext[s]]) canEmpty = 1;
      if (auto.fillNext[s] >= 0 && bwd[next + auto.fillNext[s]]) canFill = 1;
      if (canFill && canEmpty) break;
    }
    if (canFill && !canEmpty) out[i] = 1;
    else if (canEmpty && !canFill) out[i] = 0;
  }
  return true;
}

class Puzzle {
  constructor(w, h, rowClues, colClues) {
    this.w = w; this.h = h;
    this.rowAutos = rowClues.map(makeAutomaton);
    this.colAutos = colClues.map(makeAutomaton);
    this.grid = new Int8Array(w * h).fill(-1);
    const maxS = Math.max(...this.rowAutos.map((a) => a.total), ...this.colAutos.map((a) => a.total));
    const maxN = Math.max(w, h);
    this.fwd = new Uint8Array((maxN + 1) * maxS);
    this.bwd = new Uint8Array((maxN + 1) * maxS);
    this.lineBuf = new Int8Array(maxN);
    this.outBuf = new Int8Array(maxN);
    this.work = 0;
    this.workBudget = Infinity;
  }
  propagate() {
    const { w, h, grid } = this;
    const rowDirty = new Uint8Array(h).fill(1);
    const colDirty = new Uint8Array(w).fill(1);
    let rowsLeft = h, colsLeft = w;
    while (rowsLeft || colsLeft) {
      for (let i = 0; i < h; i++) {
        if (!rowDirty[i]) continue;
        rowDirty[i] = 0; rowsLeft--;
        if (++this.work > this.workBudget) return false;
        for (let j = 0; j < w; j++) this.lineBuf[j] = grid[i * w + j];
        if (!solveLine(this.rowAutos[i], this.lineBuf, w, this.outBuf, this.fwd, this.bwd)) return false;
        for (let j = 0; j < w; j++) {
          if (this.outBuf[j] !== -1 && grid[i * w + j] === -1) {
            grid[i * w + j] = this.outBuf[j];
            if (!colDirty[j]) { colDirty[j] = 1; colsLeft++; }
          }
        }
      }
      for (let j = 0; j < w; j++) {
        if (!colDirty[j]) continue;
        colDirty[j] = 0; colsLeft--;
        if (++this.work > this.workBudget) return false;
        for (let i = 0; i < h; i++) this.lineBuf[i] = grid[i * w + j];
        if (!solveLine(this.colAutos[j], this.lineBuf, h, this.outBuf, this.fwd, this.bwd)) return false;
        for (let i = 0; i < h; i++) {
          if (this.outBuf[i] !== -1 && grid[i * w + j] === -1) {
            grid[i * w + j] = this.outBuf[i];
            if (!rowDirty[i]) { rowDirty[i] = 1; rowsLeft++; }
          }
        }
      }
    }
    return true;
  }
  unknownCount() {
    let c = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === -1) c++;
    return c;
  }
  clone() {
    const p = Object.create(Puzzle.prototype);
    Object.assign(p, this);
    p.grid = Int8Array.from(this.grid);
    p.fwd = new Uint8Array(this.fwd.length);
    p.bwd = new Uint8Array(this.bwd.length);
    p.lineBuf = new Int8Array(this.lineBuf.length);
    p.outBuf = new Int8Array(this.outBuf.length);
    return p;
  }
  // Branch cell: unknown whose row+column hold the fewest unknowns.
  pickCell() {
    const { w, h, grid } = this;
    const rowUnknown = new Int32Array(h);
    const colUnknown = new Int32Array(w);
    for (let i = 0; i < h; i++) for (let j = 0; j < w; j++) {
      if (grid[i * w + j] === -1) { rowUnknown[i]++; colUnknown[j]++; }
    }
    let best = -1, bestScore = Infinity;
    for (let i = 0; i < h; i++) for (let j = 0; j < w; j++) {
      if (grid[i * w + j] !== -1) continue;
      const score = rowUnknown[i] + colUnknown[j];
      if (score < bestScore) { bestScore = score; best = i * w + j; }
    }
    return best;
  }
  // Fully probing: try both values of candidate cells; a contradiction
  // fixes the cell, and cells forced under both values are fixed too.
  probeRound() {
    const { w, h, grid } = this;
    const rowUnknown = new Int32Array(h);
    const colUnknown = new Int32Array(w);
    for (let i = 0; i < h; i++) for (let j = 0; j < w; j++) {
      if (grid[i * w + j] === -1) { rowUnknown[i]++; colUnknown[j]++; }
    }
    const candidates = [];
    for (let i = 0; i < h; i++) for (let j = 0; j < w; j++) {
      if (grid[i * w + j] === -1) candidates.push([rowUnknown[i] + colUnknown[j], i * w + j]);
    }
    candidates.sort((a, b) => a[0] - b[0]);
    let changed = false;
    for (const [, idx] of candidates.slice(0, 24)) {
      if (this.grid[idx] !== -1) continue;
      const asFill = this.clone(); asFill.grid[idx] = 1;
      const fillOk = asFill.propagate();
      const asEmpty = this.clone(); asEmpty.grid[idx] = 0;
      const emptyOk = asEmpty.propagate();
      this.work = Math.max(this.work, asFill.work, asEmpty.work);
      if (!fillOk && !emptyOk) return false;
      if (!fillOk) { this.grid.set(asEmpty.grid); changed = true; continue; }
      if (!emptyOk) { this.grid.set(asFill.grid); changed = true; continue; }
      for (let k = 0; k < this.grid.length; k++) {
        if (this.grid[k] === -1 && asFill.grid[k] !== -1 && asFill.grid[k] === asEmpty.grid[k]) {
          this.grid[k] = asFill.grid[k];
          changed = true;
        }
      }
      if (this.work > this.workBudget) break;
    }
    return changed ? this.propagate() : true;
  }
  search(depth) {
    if (!this.propagate()) return null;
    if (this.unknownCount() === 0) return this;
    if (this.work > this.workBudget) return null;
    if (depth < 10 && !this.probeRound()) return null;
    if (this.unknownCount() === 0) return this;
    if (this.work > this.workBudget) return null;
    const idx = this.pickCell();
    for (const value of [1, 0]) {
      const child = this.clone();
      child.grid[idx] = value;
      child.work = this.work;
      const solved = child.search(depth + 1);
      if (solved) return solved;
      this.work = child.work;
      if (this.work > this.workBudget) return null;
    }
    return null;
  }
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n').map((l) => l.trim());
  const [w, h] = lines[0].split(/\s+/).map(Number);
  const clue = (line) => (line === '0' || line === '' ? [] : line.split(/\s+/).map(Number));
  return new Puzzle(w, h, lines.slice(1, 1 + h).map(clue), lines.slice(1 + h, 1 + h + w).map(clue));
}

const ids = readdirSync(I).sort();
for (const id of ids) {
  const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const puzzle = parsePuzzle(text);
  // Work budget in line solves, scaled so the whole set stays in the wall.
  puzzle.workBudget = Math.floor(9000000 / Math.max(puzzle.w, puzzle.h));
  const solved = puzzle.search(0);
  const grid = solved ? solved.grid : puzzle.grid;
  const rows = [];
  for (let i = 0; i < puzzle.h; i++) {
    let row = '';
    for (let j = 0; j < puzzle.w; j++) row += grid[i * puzzle.w + j] === 1 ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
