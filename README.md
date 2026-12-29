# Adaptive inference in Lean 4

This repository contains Lean 4 proofs about the number of noisy measurements needed to decide a yes or no question, when each measurement may be chosen after seeing the previous replies. We compare this with fixed schedules, where all measurements are chosen in advance. There are two parts. The first is a combinatorial game about a sensor with bounded range and bounded error. The second is about an unknown Lipschitz function on the rationals that has to agree with a finite list of recorded values. Everything is proved over `Rat` and depends only on the Lean standard library, so there is no Mathlib to download.

## The sensor game

There are $m$ hypotheses on each side of a binary question and exactly one of them is true. A query returns a rational number. For each hypothesis the permitted replies form a closed interval which contains $[c-e,c+e]$ for some centre $c\in[0,D]$, so $D$ is the range of the sensor and $e$ is its error. We call the game *sparse* if a single query can separate at most one pair of opposite hypotheses, where separating means that their two intervals are disjoint. The replies are chosen by an adversary. A strategy solves the game if it names the correct side whatever the replies are.

The main result is the following. For $m\ge4$ there is a sparse game which can be solved in three queries if and only if

$$D>2e(m-1).$$

The inequality is strict because the intervals are closed, and at equality two neighbouring intervals still share an endpoint. In Lean this reads

```lean
theorem range_threshold (hm : 4 ≤ m) (he : 0 ≤ e) :
    (∃ (Q : Type) (G : Game Q m e D), G.SolvableIn 3) ↔ 2*e*((m : Rat)-1) < D
```

The assumption $m\ge4$ is needed. For $m\le3$ the condition is only $D>2e$ (`small_threshold`), so with $e=1$ the required range goes from 2 to 6 when a fourth hypothesis is added. The game that shows this for $m=3$ uses overlapping intervals and is described in the [notes](docs/NOTES.md#three-hypotheses).

Any sparse game that can be solved at all needs exactly $m^2$ queries in a fixed schedule. This follows from sparsity by a counting argument and has nothing to do with $e$ or $D$. Sparsity therefore carries most of the weight in the comparison between adaptive and fixed schedules, and without it one query can be enough for every $m$ (`dense_query`).

If the range is too small for three queries we can use more of them. The table gives the case $m=512$, $e=1$, where every fixed schedule has at least 262144 queries.

| Range | Adaptive queries | Theorem |
|:--|:--|:--|
| $D\le2$ | not solvable | `solvable_iff` |
| $D>2$ | at most 18 | `halving_upper` |
| $D>14$ | at most 7 | `digit_upper` |
| $D>44$ | at most 5 | `digit_upper` |
| $D>1022$ | exactly 3 | `range_threshold`, `three_versus_square` |

For $2<D\le1022$ we also know that at least four queries are needed (`middle_regime`). We do not know the exact number in general. For $m=4$ it is four (`four_hypotheses`).

## Functions with recorded values

Here the unknown is a function $g$ on the rationals with $|g(x)-g(y)|\le|x-y|$, and a record is a finite list of bounds $l\le g(x)\le h$. The results are:

* `possible_iff_compatible` describes which solutions of $g(p)=2p$ are consistent with a record. These are the fixed points of $g/2$.
* `solvable_iff_not_cross` decides when two records can be told apart by an adaptive strategy with error $e$. If any strategy works then a single query does (`one_query`), and `canSolve` is an executable version of the test.
* `parity_adaptive` and `parity_fixed` treat a family of records where the question is the parity of a hidden index. For $2^k$ records the adaptive cost is $k$ and the fixed cost is $2^k-1$, for queries at arbitrary rational points.
* `robust_iff`, `one_query_iff` and `adaptive_iff` work out an example with three rows, one of which may be wrong.

## Building

You need [elan](https://github.com/leanprover/elan), which installs the Lean version given in `lean-toolchain`. Then run

```sh
lake build
lake test
```

The tests check the axioms used by each main theorem, which are `propext`, `Classical.choice` and `Quot.sound`, together with some numerical cases on both sides of each threshold. There are two small programs. The first picks the best place to measure from a list of input and error pairs, and the second runs the test for two records and a binary search.

```sh
lake exe planner 0:4 1/2:3 -1:9/2
lake exe records
```

The Python scripts need version 3.10 or later and no packages. They repeat some of the finite computations with exact fractions.

```sh
python3 scripts/sensor_game.py 4 1 6.01
python3 scripts/fixed_points.py
```

## Organisation

* `AdaptiveInference/Strategy.lean` defines strategies, their runs and their depth. It is used by both parts.
* `AdaptiveInference/Digits.lean` reads an index digit by digit.
* `AdaptiveInference/BlindSpots/` is the sensor game. The definition is in `Game.lean`, the main theorem in `Threshold.lean` and the results for other parameters in `Limits.lean`.
* `AdaptiveInference/Archive/` is the part on Lipschitz functions. One can start with `FaultyRow.lean`.
* `docs/NOTES.md` contains the proofs in ordinary mathematical language, along with the limitations of the model and references.

## Copyright

All rights reserved. The code is public so that it can be read, but it may not be copied, modified or redistributed without written permission. See [LICENSE](LICENSE).
