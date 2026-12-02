# Nonogram Solver

A fast, deterministic nonogram solver in a single TypeScript file (Node 22,
standard library only). Exact line solving by dynamic programming, constraint
propagation to a fixed point, and backtracking search with a most-constrained
line branching heuristic — budgeted by counted work, never by the wall clock,
so two runs on the same set write identical bytes.

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/arsheearanjbar-sudo/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/arsheearanjbar-sudo/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

## How it works

- **Line solver**: for each row and column, a dynamic program counts every
  placement consistent with the cells already known and derives the cells
  that are the same in all of them.
- **Propagation**: rows and columns are re-solved from a queue until no line
  changes anything.
- **Search**: when propagation stalls, the solver branches on the most
  constrained line's whole placements, most likely first — placements are
  scored by how well each cell agrees with the perpendicular lines' fill
  probabilities. Setting a whole line at once collapses the perpendicular
  lines far faster than branching on a single cell, which matters on the
  large puzzles, where line solving alone forces almost nothing.
- **Budget**: the search is capped by a counted node budget shared across
  the whole set, scaled to puzzle size, so the run stays well inside the
  60-second wall and the result is deterministic.

## Run

```sh
node main.ts
```

Reads `/input/<id>/puzzle.txt` for every instance and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row).
`MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR` override the directories.

## Entry

Built for make.fun's "Build the best nonogram solver, 2 December 2026"
bounty: https://make.fun/bounty/nonogram-solver-01-run-20261202

Referral code: `sh01ee1y` — https://make.fun/bounty/nonogram-solver-01-run-20261202
