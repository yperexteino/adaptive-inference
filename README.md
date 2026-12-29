# Adaptive Inference in Lean 4

[![build](https://github.com/yperexteino/adaptive-inference/actions/workflows/build.yml/badge.svg)](https://github.com/yperexteino/adaptive-inference/actions/workflows/build.yml)

This repository contains formal proofs about what can be learned from inexact answers to a sequence of queries, when each query may depend on the previous answers. The main question is how well the best possible method can do, so most results come as an upper bound together with a lower bound that holds for every adaptive method.

There are three applications. The first is the minimization of a strongly convex function on a Hilbert space when every gradient may be wrong by a fixed amount. The second is a combinatorial game about a sensor with bounded range and bounded error. The third is about an unknown Lipschitz function that has to agree with a finite list of recorded values. In all three the errors are bounded and chosen by an adversary.

## Formalization at a glance

| | Core package | Optimization package |
|:--|:--|:--|
| Location | repository root | [`optimization/`](optimization) |
| Subject | adaptive strategies, sensor game, Lipschitz functions | gradient methods with inexact gradients |
| Numbers | exact rationals | real Hilbert spaces |
| Depends on | Lean standard library | Mathlib and the core package |
| Versions | Lean 4.24.0 | Lean 4.24.0, Mathlib v4.24.0 |
| Proof notes | [`docs/NOTES.md`](docs/NOTES.md) | [`optimization/README.md`](optimization/README.md) |

There are no unfinished proofs. The main theorems use at most the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Selected mathematical results

| Result | Mathematical contribution | Lean formalization |
|---|---|---|
| Optimal accuracy under inexact gradients | The smallest worst case error over all adaptive methods, as an infimum | [isGLB_accuracy](optimization/InexactGradient/Accuracy.lean#L131) |
| Exact gradient descent error | The largest distance to the minimizer after $n$ steps, for every $n$, with equality | [descent_worst_case](optimization/InexactGradient/WorstCase.lean#L55) |
| Optimal one-dimensional recovery | On the line the infimum is attained by a form of bisection | [isLeast_accuracy_real](optimization/InexactGradient/Line.lean#L94) |
| Sharp sensor range threshold | Exactly when three queries are enough, for $m\ge4$ hypotheses on each side | [range_threshold](AdaptiveInference/BlindSpots/Threshold.lean#L115) |
| Adaptive query complexity | Three adaptive queries against exactly $m^2$ in a fixed schedule | [three_versus_square](AdaptiveInference/BlindSpots/Threshold.lean#L122) |
| General indistinguishability principle | The lemma behind the lower bounds in all three applications | [common_run](AdaptiveInference/Strategy.lean#L43) |

## Optimization with inexact gradient oracles

Let $E$ be a real Hilbert space, not the zero space, and let $0<\mu\le L$. We consider differentiable functions $f:E\to\mathbb R$ which are $\mu$ strongly convex and whose gradient is Lipschitz with constant $L$. The minimizer $p$ is known to satisfy $\lVert p\rVert\le R$, where $R\ge0$. A method may ask for the gradient at any point $x$, and the reply can be any vector $y$ with $\lVert y-\nabla f(x)\rVert\le\varepsilon$, where $\varepsilon\ge0$. After finitely many queries it returns an estimate of $p$.

The infimum of the accuracies that can be guaranteed is

$$\min(R,\ \varepsilon/\mu).$$

```lean
theorem isGLB_accuracy [Nontrivial E] (hμ : 0 < μ) (hL : μ ≤ L) (hε : 0 ≤ ε) (hR : 0 ≤ R) :
    IsGLB {r | ∃ T : Method E, Guarantees μ L ε R r T} (min R (ε / μ))
```

A method is a decision tree here. It may use all previous replies in any way, and the number of queries is not bounded. The same lower bound holds for the expected error of a randomized method (`min_le_expected_error`), and there is a version for function values (`exists_run_value`).

In one variable the infimum is attained when $\varepsilon>0$ (`isLeast_accuracy_real`). For $R>\varepsilon/\mu$ this is done by a form of bisection with at most $n$ queries, where $2^n\ge R\mu/\varepsilon$. The number does not depend on $L$.

## Exact worst-case convergence guarantees

Put $q=(L-\mu)/(L+\mu)$ and run gradient descent from the origin with step size $2/(\mu+L)$. After $n$ steps the largest possible distance to the minimizer is

$$q^nR+(1-q^n)\,\varepsilon/\mu.$$

This is an equality for every $n$ and not only an upper bound. In Lean it is stated with `IsGreatest` (`descent_worst_case`). If $R<\varepsilon/\mu$ the expression increases with $n$ when $L>\mu$, so in that case it is better to return the origin without any query. An explicit number of steps for a given accuracy $r>\varepsilon/\mu$ is in `descent_guarantees`.

The existence of the minimizer and the inequalities for the gradient are proved from the definition of the class of functions. This includes the descent lemma, the inequality of Baillon and Haddad and the contraction estimate for the gradient step. If the errors tend to zero then the iterates converge to the minimizer, even when the errors are not summable (`SmoothStrong.tendsto_of_error`).

## Adaptive query complexity

In the sensor game there are $m$ hypotheses on each side of a yes or no question and exactly one of them is true. A query returns a rational number. For each hypothesis the permitted replies form a closed interval which contains $[c-e,c+e]$ for some centre $c\in[0,D]$, so $D$ is the range of the sensor and $e$ is its error. The game is *sparse* if a single query can separate at most one pair of opposite hypotheses, where separating means that their two intervals are disjoint. A strategy solves the game if it names the correct side whatever the replies are.

Let $m\ge4$ and $e\ge0$. There is a sparse game which can be solved in three queries if and only if

$$D>2e(m-1).$$

```lean
theorem range_threshold (hm : 4 ≤ m) (he : 0 ≤ e) :
    (∃ (Q : Type) (G : Game Q m e D), G.SolvableIn 3) ↔ 2*e*((m : Rat)-1) < D
```

The inequality is strict because the intervals are closed, and at equality two neighbouring intervals still share an endpoint. The assumption $m\ge4$ is needed. For $1\le m\le3$ and $e\ge0$ the condition is only $D>2e$ (`small_threshold`), so with $e=1$ the required range goes from 2 to 6 when a fourth hypothesis is added. The game that shows this for $m=3$ uses overlapping intervals and is described in the [notes](docs/NOTES.md#three-hypotheses).

Any sparse game that can be solved at all needs exactly $m^2$ queries in a fixed schedule. This follows from sparsity by a counting argument and has nothing to do with $e$ or $D$. So the gap between adaptive and fixed schedules is mainly a consequence of sparsity. Without this assumption one query can be enough for every $m$ (`dense_query`).

If the range is too small for three queries we can use more of them. The table gives the case $m=512$, $e=1$, where every fixed schedule has at least 262144 queries.

| Range | Adaptive queries | Theorem |
|:--|:--|:--|
| $D\le2$ | not solvable | `solvable_iff` |
| $D>2$ | at most 18 | `halving_upper` |
| $D>14$ | at most 7 | `digit_upper` |
| $D>44$ | at most 5 | `digit_upper` |
| $D>1022$ | exactly 3 | `range_threshold`, `three_versus_square` |

## Lipschitz-constrained inference

Here the unknown is a function $g$ on the rationals with $|g(x)-g(y)|\le|x-y|$, and a record is a finite list of bounds $l\le g(x)\le h$.

* `possible_iff_compatible` describes which solutions of $g(p)=2p$ are consistent with a record. These are the fixed points of $g/2$.
* `solvable_iff_not_cross` decides when two records can be told apart by an adaptive strategy with error $e$. If any strategy works then a single query does (`one_query`), and `canSolve` is an executable version of the test.
* `parity_adaptive` and `parity_fixed` treat a family of records where the question is the parity of a hidden index. For $2^k$ records the adaptive cost is $k$ and the fixed cost is $2^k-1$, for queries at arbitrary rational points.
* `robust_iff`, `one_query_iff` and `adaptive_iff` work out an example with three rows, one of which may be wrong.

## Proof architecture and design decisions

```mermaid
flowchart TD
  T[Polymorphic decision trees] --> X[Execution semantics]
  X --> C[Common run theorem]
  C --> S[Sparse sensor games]
  C --> P[Lipschitz inference]
  C --> O[Inexact gradient optimization]
  M[Mathlib analysis] --> O
  S --> Q[Query complexity bounds]
  P --> F[Feasibility and recovery]
  O --> G[Convergence guarantees]
  O --> L[Minimax lower bounds]
  Q --> V[Automated proof verification]
  F --> V
  G --> V
  L --> V
```

### Reusable adaptive strategies

A strategy is an inductive decision tree whose queries, replies and answers can have any type, in any universe. In the core package the replies are rational and the answer is yes or no. The basic lemmas do not need this, so the same definition also covers gradient methods, where all three are vectors. So there is one definition of a run and one of the number of queries in the whole repository. A node has a branch for every possible reply. This makes the trees infinite, but it means that the lower bounds hold for all deterministic methods and not just for some class of algorithms.

### Indistinguishability and lower bounds

The lower bounds rest on `common_run`. Suppose two hidden states have a common permitted reply to every query. Then every strategy has a run which is possible for both and which ends with the same output, and the proof is a short induction on the tree. What remains in each application is to find two states that are hard to tell apart, which only involves single queries. For the sensor game these are two opposite hypotheses. For recorded values they are two Lipschitz functions that stay close to each other, and for gradient methods two quadratic functions with different minimizers.

### Constructive upper bounds

The upper bounds come from explicit strategies. In the sensor game we read the hidden index digit by digit, and in the optimization part we use gradient descent and bisection.

### Exact mathematical specifications

We use `IsGreatest`, `IsLeast` and `IsGLB` to say precisely what kind of optimum is meant. The worst case error of gradient descent is attained, so it is a greatest element. The best accuracy over all methods is only known to be an infimum in a general Hilbert space, and we state it as a minimum on the line, where we can prove it.

### Dependency architecture

The core package needs only Lean's standard library, since everything in it can be done with rational numbers. It builds in a few seconds. Hilbert spaces, convexity and gradients come from Mathlib, and that part is kept in a separate package so that the core can be used without the download.

### Source layout

* `AdaptiveInference/Strategy.lean` defines strategies, their runs and their depth.
* `AdaptiveInference/BlindSpots/` is the sensor game, and `AdaptiveInference/Digits.lean` reads an index digit by digit.
* `AdaptiveInference/Archive/` is the part on Lipschitz functions. One can start with `FaultyRow.lean`.
* `optimization/InexactGradient/` is the part on gradient methods.
* `Tests/` and `optimization/InexactGradientTests.lean` contain the axiom checks and examples.
* `scripts/` has the verification script and the computations in Python.

## Automated proof verification

All proofs are checked by the Lean kernel when the packages are built. The versions of Lean and Mathlib are pinned, a warning counts as a failure, and GitHub Actions builds and tests both packages after every push. In addition there are

* 40 axiom dependency checks for the main theorems and some of the lemmas,
* 25 formal examples, mostly at the boundary of a theorem or just next to it,
* Python scripts that repeat finite cases with exact fractions, written separately from the Lean code,
* a script which checks that the theorem links and the two numbers above agree with the source.

### Axiom dependency auditing

For each selected theorem the output of `#print axioms` is recorded in the test files with `#guard_msgs`. If a proof is left open, or starts to use another axiom, the output changes and the tests fail.

### Verification scope

Lean checks that a proof establishes the statement as it is written. Whether the definitions describe the intended problem is a separate question which the reader has to judge, and the notes of each package explain them for this purpose. The Python scripts look at finitely many cases. No theorem depends on them.

## Reproducibility

### Requirements

- [Elan](https://github.com/leanprover/elan), which installs the Lean version given in `lean-toolchain`
- Lean 4.24.0
- Mathlib v4.24.0 for the optimization package, downloaded in compiled form (a few gigabytes)
- Python 3.10 or later for independent computational checks, with no extra packages

All checks can be run with one command. With the option `--core` it leaves out the optimization package, and Mathlib is not downloaded.

```sh
bash scripts/verify_all.sh
```

### Core formalization

```sh
lake build
lake test
```

### Mathlib optimization formalization

```sh
cd optimization
lake exe cache get
lake build
lake test
cd ..
```

### Independent computational validation

```sh
python3 scripts/fixed_points.py
python3 scripts/sensor_game.py 4 1 6
python3 scripts/sensor_game.py 4 1 6.01
```

The last two commands take the range at the threshold, where three queries are not enough, and slightly above it.

### Example programs

The first program picks the best place to measure from a list of input and error pairs. The second runs the test for two records and a binary search.

```sh
lake exe planner 0:4 1/2:3 -1:9/2
lake exe records
```

## Limitations and open questions

We make no claim that the results are new. The errors are bounded and adversarial throughout, and nothing is said about random noise. The range threshold is a statement about the existence of a game and does not say that a given game becomes solvable when the range increases. Accuracy in the optimization part is the distance to the minimizer, apart from one lower bound for function values. More details are in the notes of the two packages.

The following questions are open here.

* Is the accuracy $\varepsilon/\mu$ attained in dimension two or more when $\mu<L$ and $R>\varepsilon/\mu$? For $\varepsilon=0$ we have not settled attainment on the line either.
* What is the best guarantee for $f(z)-f(p)$, where $z$ is the output? The lower and upper bounds we have differ by a factor $L/\mu$.
* What is the exact number of queries in the sensor game for $2e<D\le2e(m-1)$? At least four are needed for $m\ge4$ (`middle_regime`), and for $m=4$ the number is four (`four_hypotheses`).
* How do the bounds for the sensor game change if a query may separate a few pairs instead of one?

## References

* A. Vasin, A. Gasnikov, P. Dvurechensky and V. Spokoiny, [Accelerated gradient methods with absolute and relative noise in the gradient](https://arxiv.org/abs/2102.02921).
* A. Vasin and A. Gasnikov, [Lower and upper bounds of the convergence rate of gradient methods with composite noise in gradient](https://arxiv.org/abs/2603.12376).
* C. Li, Z. Wang, W. He, Y. Wu, S. Xu and Z. Wen, [Formalization of Complexity Analysis of the First-order Algorithms for Convex Optimization](https://arxiv.org/abs/2403.11437).
* M. Milanese and C. Novara, [Set membership identification of nonlinear systems](https://hdl.handle.net/11583/1402345), Automatica 40 (2004), pages 957 to 975.

Further references for the core package are in [`docs/NOTES.md`](docs/NOTES.md#references).

## Author

[yperexteino](https://github.com/yperexteino)

All rights reserved. The code is public so that it can be read, but it may not be copied, modified or redistributed without written permission. See [LICENSE](LICENSE).
