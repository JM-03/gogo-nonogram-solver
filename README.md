# gogo-nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/JM-03/gogo-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/JM-03/gogo-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

Deterministic nonogram solver for the [make.fun nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty. One program answers all 10 instances of a set in a single run, within the 60-second wall budget.

## Method

- **Exact line solving by DP** — forward/backward placement tables per row and column, iterated to a fixed point (every cell all placements agree on is forced).
- **Single-cell probing** — each unknown cell is tried both ways with propagation; a value that contradicts is ruled out, and cells both trials agree on are kept.
- **DFS backtracking** — branches on whole-line placements of the most constrained line (fewest feasible placements), falling back to a single-cell branch when the placement count is large.
- **Deterministic by construction** — every budget is a count of work (line solves, probe attempts, search nodes), never the wall clock, so two runs write byte-identical outputs.

## Run it

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` reads `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row). Plain Node 22, no dependencies, no network.

## Practice result

Practice set (kit `practice/`, scored with the kit scorer): **600,000 / 1,000,000 — 6/10 puzzles solved** (i001–i006), all 10 instances answered in format, deterministic (two runs byte-identical), total runtime ~13 s locally (budget 60 s). House baseline `line-guess 1.0.0` scores **200,000** on the same set (2/10) — this entry beats it by 400,000. The four 60–70 puzzles stay unsolved: line solving settles ~2 of ~4,000 cells on them and probing fixes almost nothing, so they exhaust the fixed work budget (the kit's own reference search with probing also fails them at 2,000,000 work units).

---

<sub>Entered on [make.fun](https://make.fun/?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
