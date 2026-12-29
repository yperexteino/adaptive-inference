# Notes on the proofs

These notes follow the Lean files of the main package and use the same names. The package on optimization has [its own notes](../optimization/README.md). All numbers are rational and all intervals are closed.

## Strategies

A strategy is a tree. A leaf holds an answer, and a node holds a query together with a subtree for every possible reply, which is a rational number throughout these notes. The trees may branch infinitely, but every branch is finite. A run fixes the hidden state at the start, and at each node the adversary picks any reply which that state permits. A strategy solves a problem if every run ends with the right answer.

The lower bounds use one simple fact, `common_run`. If two hidden states have a common permitted reply to every query, then for any strategy there is a run which is possible for both and which ends in the same answer. The proof is by induction on the tree. So in order to show that two states cannot be told apart it is enough to look at single queries.

## The range threshold

Suppose that $m\ge4$ and $e\ge0$, and that a strategy solves a sparse game in three queries. I want to show $D>2e(m-1)$.

Consider the hypotheses which are still possible after the first reply. I claim that there cannot be two on one side and three on the other (`exclude_six`). Say that two rows and three columns survive. The second query separates at most one pair, so after dropping a column there are two rows and two columns such that every row interval meets every column interval. If the two row intervals meet, then they and either column interval have a common point, because pairwise intersecting intervals on a line do. If the row intervals are disjoint then both column intervals cover the gap between them, and one row interval and both column intervals have a common point. In both cases some reply leaves two opposite pairs for the last query, which can separate only one.

Now look at the intervals of the first query. At most one opposite pair is disjoint, and after renaming the hypotheses I may assume that it is the pair with index $(0,0)$. The renaming is done in the proof of `range_of_three`, so the theorem itself has no condition on the indices. If columns 1, 2 and 3 meet pairwise, then two rows that meet would give a common point of two rows and three columns, which has just been excluded. Hence all row intervals are pairwise disjoint. Otherwise two of these columns are disjoint, so rows 1, 2 and 3 all cover the gap between them and meet pairwise, and the same argument with the sides exchanged shows that all column intervals are pairwise disjoint (`dichotomy`).

So on one side there are $m$ disjoint closed intervals, each containing an interval of radius $e$ around a centre in $[0,D]$. Neighbouring centres are more than $2e$ apart, which gives $D>2e(m-1)$ (`packing`, `capacity`).

For the converse, take $m$ centres which are more than $2e$ apart. The first query gives each row its own interval and gives every column the full interval $[-e,D+e]$. The second does the same for the columns. The two replies leave at most one row and one column, and a third query separates this pair. The second query does not depend on the first reply, so two rounds are enough.

The same exclusion argument shows that two queries are never sufficient when $m\ge4$, for any range (`not_two`).

## Fixed schedules

A fixed schedule solves the game if there is a function from lists of replies to answers which is correct for every permitted list. This holds if and only if every opposite pair is separated by some query on the list (`fixedSolves_iff`). In one direction, a pair that is never separated has a common list of replies. In the other, answer "right" when some hypothesis on the right permits the whole list.

There are $m^2$ opposite pairs and a query separates at most one of them, so at least $m^2$ queries are needed. If the game is solvable by any strategy then each pair is separated by some query, by `common_run`, and one query per pair is enough. This gives `Game.Solves.fixed_cost`. The construction plays no role here. A version of the result that weakens sparsity would be more interesting, for example with at most $s$ separated pairs per query.

## Smaller range

If $D\le2e$ then the point $e$ lies in every interval and no query separates anything. If $D>2e$ then the schedule with one query per pair works, so $D>2e$ is the exact condition for solvability (`solvable_iff`).

Between the two bounds one can trade range for queries. If $b$ centres fit into $[0,D]$ at distance more than $2e$, then a query can return one digit in base $b$ of the hidden index. For $m\le b^k$ this takes $k$ digits on each side and a last query for the pair, $2k+1$ queries in total (`digit_upper`). With $k=1$ and $b=m$ this is the construction above. When $D$ is only slightly larger than $2e$ only $b=2$ is possible. One query can then be saved by reading all but one of the binary digits and finishing with the two queries described in the next section, which gives $2k+2$ queries for $m\le2^{k+1}$ (`halving_upper`).

I have no matching lower bound beyond `middle_regime`, which says that four queries are necessary if $D\le2e(m-1)$. It would be good to know the exact cost as a function of $m$ and $D/e$.

## Three hypotheses

For $m=3$ the argument for the lower bound breaks down, since columns 1, 2 and 3 are not all available once the exceptional pair has index $(0,0)$. The bound itself is also false. Write $D=2e+6s$ with $s>0$.

The main step is to separate two rows and two columns with two queries. Take the intervals

| Hypothesis | Interval |
|:--|:--|
| row $r$ | $[-e,\ e]$ |
| column $c$ | $[-e,\ e+4s]$ |
| row $r'$ | $[e+2s,\ D+e]$ |
| column $c'$ | $[e+6s,\ D+e]$ |

Only $r$ and $c'$ are disjoint. A reply up to $e$ leaves the pair $(r,c)$, a reply in $[e+2s,e+4s]$ leaves $(r',c)$, and a reply from $e+6s$ on leaves $(r',c')$. Whatever the reply is, at most one opposite pair is left and the next query separates it. For three rows and three columns one first uses a query of the same kind which leaves at most two hypotheses on each side. The intervals are in `Zigzag.left` and `Zigzag.right`.

## Lipschitz functions with recorded values

In this part $g$ satisfies $|g(x)-g(y)|\le|x-y|$, and I am interested in the solutions of $g(p)=2p$. One can think of $g$ as $2F$ where $F$ is a contraction with constant $1/2$. Working with $g$ avoids fractions.

Given a record and a candidate $p$, add the row $g(p)=2p$ to the record. A suitable $g$ exists if and only if $l_i-h_j\le|x_i-x_j|$ for all rows $i$ and $j$. The condition is clearly necessary. If it holds then $g(t)=\max_i\,(l_i-|x_i-t|)$ works, and since the maximum is over a finite nonempty list the completeness of the reals is never needed. This is the usual McShane extension with interval data.

For two records $X$ and $Y$ and error $e$, suppose that $l_r-h_s\le|x_r-x_s|+2e$ for all rows $r$ in $X$ and $s$ in $Y$, and also with $X$ and $Y$ exchanged. Then there are functions $f$ and $g$ which fit $X$ and $Y$ and differ by at most $2e$ at every point (`close_models_iff`). The difficulty is that both functions have to be constructed together. I start from a common function lying below all upper bounds and go through the rows. For a row of $X$ I raise $f$ to the required value by taking the maximum with a cone, and I raise $g$ by the same cone lowered by $2e$, and similarly for $Y$. By `common_run` no strategy can tell $f$ and $g$ apart. If on the other hand one of the inequalities fails for rows $r$ and $s$, then a query at $x_r$ gives two disjoint sets of replies and decides the question.

For the parity problem let $g_i(t)=\min(4,\max(0,t-4i))$ for $0\le i<n$, with error 1. The adversary answers 1 if $t\le4i+2$ and 3 otherwise. The answers for $i$ and $i+1$ differ only when $t$ lies in $(4i+2,4i+6]$, and these intervals are disjoint. As $i$ and $i+1$ have different parity, a fixed schedule needs a query in each of the $n-1$ intervals. For an adaptive strategy of depth $d$ I follow only the replies 1 and 3, which visits at most $2^d-1$ query points, and the same argument gives $n\le2^d$.

## Example with a faulty row

The values are bounds for $g$, and at most one of the rows is wrong.

| Row | Input | Bounds |
|:--|:--|:--|
| A | 0 | $[2,3]$ |
| B | 1 | $[13,15]$ |
| C | 6 | $[0,u]$ |

Rows A and B contradict each other. If A and C are correct then $p\in[2/3,3]$. If B and C are correct and $7\le u\le10$ then $p\in[14/3,(u+6)/3]$, which is empty for $u<8$ (`robust_iff`). A new reading at any point of $[0,1]$ separates the two cases by at least 9, and for $u\ge8$ no point does better. So one reading decides between them if and only if $2e<9$. For larger errors no adaptive strategy helps, however many readings it takes (`adaptive_iff`).

The program `planner` chooses the reading with the largest margin from a list of inputs and errors, for rows A and B. Its choice is proved to be optimal within the list (`best_spec`). Parsing and printing are ordinary code and nothing is proved about them.

## Limitations

The range threshold is a statement about the existence of a game. It does not say that a given game becomes solvable when the range increases. The queries form an abstract type and are not points of a space, and I have not shown that the games come from measurements of an actual function. The two parts of the repository share the definition of a strategy, but neither result implies the other. Errors are bounded and adversarial throughout. Nothing is said about random noise. I count measurements and ignore the cost of calibration and computation. In particular the construction for $m$ hypotheses uses $m^2$ different queries of the last type, of which only one is asked.

I make no claim that the statements are new. Extension of Lipschitz functions, Helly's theorem on a line and binary search are all standard.

## References

* M. Milanese and C. Novara, [Set membership identification of nonlinear systems](https://hdl.handle.net/11583/1402345), Automatica 40 (2004), pages 957 to 975. Bounded errors and Lipschitz bounds in system identification.
* V. Lecomte, G. Ódor and P. Thiran, [The power of adaptivity in source identification with time queries on the path](https://arxiv.org/abs/2002.07336). Another problem with a large gap between adaptive and fixed queries.
* R. Huseynzade, [An Exact Rounds-versus-Queries Trade-off for Pointer Chasing, Machine-Checked in Lean 4](https://arxiv.org/abs/2510.08577). Query lower bounds in Lean without Mathlib.
* A. Blum and A. T. Nguyen, [Robustly reliable learning for regression](https://arxiv.org/abs/2610.17381). Prediction from Lipschitz data with a few corrupted points.
* [Slides on active learning](https://nowak.ece.wisc.edu/ASL_part3.pdf), 2011. Binary search for a threshold, with and without noise.
