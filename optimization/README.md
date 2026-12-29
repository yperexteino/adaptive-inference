# Gradient methods with an inexact gradient

This package uses Mathlib. It asks how accurately a strongly convex function can be minimized if every gradient we are given may be wrong by a fixed amount, and it applies the adaptive strategies of the main package to answer the question for all methods at once.

## Statement

Let $E$ be a real Hilbert space, not the zero space, and let $0<\mu\le L$. We consider the functions $f:E\to\mathbb R$ which are differentiable and $\mu$ strongly convex, with $\nabla f$ Lipschitz with constant $L$. Such a function has exactly one minimizer $p$. We assume $\lVert p\rVert\le R$, where $R\ge0$ is known. A method queries points of $E$, and the reply to $x$ can be any vector $y$ with $\lVert y-\nabla f(x)\rVert\le\varepsilon$, where $\varepsilon\ge0$. After finitely many queries it returns a point. A method has accuracy $r$ if the returned point is always within $r$ of $p$, for every $f$ and all permitted replies.

**Every method.** The infimum of the possible accuracies is

$$\min(R,\ \varepsilon/\mu).$$

```lean
theorem isGLB_accuracy [Nontrivial E] (hμ : 0 < μ) (hL : μ ≤ L) (hε : 0 ≤ ε) (hR : 0 ≤ R) :
    IsGLB {r | ∃ T : Method E, Guarantees μ L ε R r T} (min R (ε / μ))
```

A method here is a decision tree. It may use all previous replies, it is not restricted to linear combinations of them, and the number of queries is not bounded. The lower bound also holds for the expected error of a randomized method, if the function and the replies are fixed before the random choice is made and the output is measurable (`min_le_expected_error`).

The same argument gives a bound for function values. For every method there are a function $f$ and a run whose output $z$ satisfies $f(z)-f(p)\ge\frac\mu2\min(R,\varepsilon/\mu)^2$ (`exists_run_value`). We have no matching upper bound for this quantity. The estimate $f(z)-f(p)\le\frac L2\lVert z-p\rVert^2$ loses a factor $L/\mu$.

**One variable.** If $E=\mathbb R$ and $\varepsilon>0$, the infimum is a minimum (`isLeast_accuracy_real`). For $R>\varepsilon/\mu$ it is attained by a form of bisection which needs at most $n$ queries when $2^n\ge R\mu/\varepsilon$. This number does not depend on $L$, whereas the number of steps of gradient descent grows like $L/\mu$.

**Gradient descent.** Put $q=(L-\mu)/(L+\mu)$. After $n$ steps of size $2/(\mu+L)$ from the origin, the largest possible distance to the minimizer is

$$q^nR+(1-q^n)\,\varepsilon/\mu.$$

This is an equality (`descent_worst_case`), stated in Lean as `IsGreatest`, so the bound is attained for every $n$. If $\varepsilon/\mu<r$ and $\varepsilon/\mu<R$, then it is enough to take

$$n\ \ge\ \frac{L+\mu}{2\mu}\,\log\frac{R-\varepsilon/\mu}{r-\varepsilon/\mu}$$

steps to have accuracy $r$ (`descent_guarantees`). If $R<\varepsilon/\mu$ the worst case grows with $n$, and it is better to return the origin without any query.

## Proof

The first step is the contraction estimate. The function $h=f-\frac\mu2\lVert\cdot\rVert^2$ lies above its tangents and below the same tangents plus $\frac{L-\mu}2\lVert y-x\rVert^2$. By the argument of Baillon and Haddad its gradient satisfies

$$\lVert\nabla h(x)-\nabla h(y)\rVert^2\le(L-\mu)\,\langle\nabla h(x)-\nabla h(y),\,x-y\rangle.$$

We prove this for any pair of functions with the two inequalities (`cocoercive`), including the case $L=\mu$. Expanding the square of $(L-\mu)(x-y)-2(\nabla h(x)-\nabla h(y))$ then shows that the gradient step contracts distances by $q$ (`SmoothStrong.norm_step_sub_le`). The minimizer is obtained from Banach's fixed point theorem in Mathlib, so its existence is not an assumption.

An error of size $\varepsilon$ in the gradient moves the next point by at most $2\varepsilon/(\mu+L)=(1-q)\,\varepsilon/\mu$, and the upper bound follows by induction. For equality take $f(x)=\frac\mu2\lVert x-p\rVert^2$ with $\lVert p\rVert=R$ and let all errors have length $\varepsilon$ and point along $p$. The distance to $p$ then satisfies the recursion with equality at every step.

For the lower bound choose $p$ with $\lVert p\rVert=\min(R,\varepsilon/\mu)$ and compare $\frac\mu2\lVert x-p\rVert^2$ with $\frac\mu2\lVert x+p\rVert^2$. The gradients at $x$ are $\mu x-\mu p$ and $\mu x+\mu p$. Both are within $\varepsilon$ of $\mu x$, so $\mu x$ is a permitted reply for either function. By `common_run`, the lemma that also gives the lower bounds for the sensor game, every method has a run which is possible for both functions and returns the same point. That point cannot be closer than $\lVert p\rVert$ to both $p$ and $-p$. For a randomized method one integrates the same inequality.

In one variable we query the midpoint $x$ of an interval known to contain $p$. If the reply satisfies $|y|>\varepsilon$ then $f'(x)$ has the sign of $y$, which tells us in which half $p$ lies. If $|y|\le\varepsilon$ we return $x-y/\mu$. This is within $\varepsilon/\mu$ of $p$. Suppose for instance that $x>p$. Then $\mu(x-p)\le f'(x)\le y+\varepsilon$ by strong convexity, and $\mu(x-p)-y\ge-\varepsilon$ because $y\le\varepsilon$. The case $x<p$ is the same with signs changed. If no reply is that small, the interval has length at most $2\varepsilon/\mu$ after $n$ queries and we return its midpoint.

## Further results

* `dist_le_sum` bounds the error of a contraction in a metric space when step $i$ has its own error $\delta_i$, and `tendsto_of_error_tendsto_zero` shows that the iterates converge to the fixed point if $\delta_i\to0$. The errors need not be summable.
* `SmoothStrong.tendsto_of_error` is the same statement for gradient descent.
* `SmoothStrong.norm_sub_le_of_reply` can be used as a stopping rule. If $y$ is a reply at $x$ then $\lVert x-p\rVert\le(\lVert y\rVert+\varepsilon)/\mu$.

## Building

The first command downloads compiled Mathlib files and needs a few gigabytes of disk space.

```sh
cd optimization
lake exe cache get
lake build
lake test
```

## Files

* `InexactGradient/Smooth.lean` has the class of functions, the contraction estimate and the minimizer.
* `InexactGradient/Perturbed.lean` is about contractions with errors.
* `InexactGradient/Oracle.lean` defines replies, methods and gradient descent, and contains the upper bound.
* `InexactGradient/WorstCase.lean` has the equality for gradient descent.
* `InexactGradient/Accuracy.lean` has the lower bounds and the main theorem.
* `InexactGradient/Line.lean` treats functions of one variable.

## Limitations

We do not know whether the infimum in the main theorem is attained when $E$ has dimension at least two, $\mu<L$ and $R>\varepsilon/\mu$. The bisection above uses the order of the line and does not carry over directly. For $\varepsilon=0$ the question is also left open here, including on the line. The number of steps given above is sufficient for gradient descent, and we do not prove that other methods need as many. Accelerated methods should need fewer steps when $L/\mu$ is large. Apart from the one lower bound for function values, accuracy always means the distance to the minimizer. The replies are exact real vectors, so rounding is covered only as far as it can be included in $\varepsilon$.

We do not claim that the bounds are new. That an absolute error in the gradient limits the accuracy is well known, and the papers of Vasin and coauthors below discuss it for function values, with a limit of order $\varepsilon^2/\mu$.

## References

* A. Vasin, A. Gasnikov, P. Dvurechensky and V. Spokoiny, [Accelerated gradient methods with absolute and relative noise in the gradient](https://arxiv.org/abs/2102.02921).
* A. Vasin and A. Gasnikov, [Lower and upper bounds of the convergence rate of gradient methods with composite noise in gradient](https://arxiv.org/abs/2603.12376).
* C. Li, Z. Wang, W. He, Y. Wu, S. Xu and Z. Wen, [Formalization of Complexity Analysis of the First-order Algorithms for Convex Optimization](https://arxiv.org/abs/2403.11437). Upper bounds in Lean for gradient descent and several other methods, with exact gradients.
