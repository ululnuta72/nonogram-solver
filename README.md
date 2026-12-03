# Nonogram Solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/ululnuta72/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/ululnuta72/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver in one Node 22 program: each line
is solved with a block automaton (forward/backward DP finds every
forced cell), lines propagate to a fixpoint, and a probing search
fixes cells whose one value contradicts and cells forced under both
values before branching. Work is budgeted by line-solve counts, never
by the clock, so runs are deterministic.

On make.fun's practice set it solves 5 of 10 puzzles, against 2 of 10
for the house baseline.

MIT licensed.
