import InexactGradient.Oracle

/-!
# The exact worst case of gradient descent

Let `q = (L - μ) / (L + μ)`. Gradient descent with step size `2 / (μ + L)`, started at `0`, is run
for `n` steps with gradient error `ε`. Over all functions in the class with minimizer in the ball
of radius `R`, and over all permitted replies, the largest distance between the output and the
minimizer is

`q^n * R + (1 - q^n) * (ε / μ)`.

The upper bound is `descent_bound`. It is attained by a quadratic function when all errors point
in the same direction. If `R < ε / μ` this quantity increases with `n`, so in that case every
gradient step makes the guarantee worse.
-/

open Set AdaptiveInference
open scoped Gradient RealInnerProductSpace

namespace InexactGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ L ε R : ℝ}

/-- All distances between an output of `T` and the minimizer. -/
def errors (μ L ε R : ℝ) (T : Method E) : Set ℝ :=
  {d | ∃ f p z, Instance μ L R f p ∧ Run (Reply ε f) T z ∧ ‖z - p‖ = d}

omit [CompleteSpace E] in
/-- Gradient descent on `μ/2 * ‖x - p‖^2` when every reply is wrong by `-ε • v`. -/
theorem follow_descent_sub (hμ : 0 < μ) (hL : μ ≤ L) (p v : E) (n : ℕ) (x : E) (a : ℝ)
    (h : x - p = a • v) :
    follow (fun x => μ • (x - p) - ε • v) (descent (2 / (μ + L)) n x) - p =
      (((L - μ) / (L + μ)) ^ n * a + (1 - ((L - μ) / (L + μ)) ^ n) * (ε / μ)) • v := by
  have ne : L + μ ≠ 0 := by linarith
  have ne' : μ + L ≠ 0 := by linarith
  have ne'' : μ ≠ 0 := hμ.ne'
  induction n generalizing x a with
  | zero => simpa [descent, follow] using h
  | succ n ih =>
    have step : x - (2 / (μ + L)) • (μ • (x - p) - ε • v) - p =
        ((L - μ) / (L + μ) * a + (1 - (L - μ) / (L + μ)) * (ε / μ)) • v := by
      rw [show x - (2 / (μ + L)) • (μ • (x - p) - ε • v) - p =
        (x - p) - (2 / (μ + L)) • (μ • (x - p) - ε • v) by abel, h]
      match_scalars
      field_simp
      ring
    rw [descent, follow, ih _ _ step]
    congr 1
    rw [pow_succ]
    ring

/-- The worst case error of `n` steps of gradient descent, with equality. -/
theorem descent_worst_case [Nontrivial E] (hμ : 0 < μ) (hL : μ ≤ L) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (n : ℕ) :
    IsGreatest (errors (E := E) μ L ε R (descent (2 / (μ + L)) n 0))
      (((L - μ) / (L + μ)) ^ n * R + (1 - ((L - μ) / (L + μ)) ^ n) * (ε / μ)) := by
  have pos : 0 < L + μ := by linarith
  have hq : 0 ≤ (L - μ) / (L + μ) := div_nonneg (sub_nonneg.2 hL) pos.le
  have hq' : (L - μ) / (L + μ) ≤ 1 := (div_le_one pos).2 (by linarith)
  constructor
  · obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    refine ⟨bowl μ (-(R • v)), -(R • v), _, bowl_instance hμ.le hL ?_,
      run_follow (g := fun x => μ • (x - -(R • v)) - ε • v) (fun x => ?_) _, ?_⟩
    · rw [norm_neg, norm_smul, hv, mul_one, Real.norm_of_nonneg hR]
    · rw [Reply, gradient_bowl, sub_sub_cancel_left, norm_neg, norm_smul, hv, mul_one,
        Real.norm_of_nonneg hε]
    · rw [follow_descent_sub hμ hL _ _ n 0 R (by rw [zero_sub, neg_neg]), norm_smul, hv, mul_one,
        Real.norm_of_nonneg]
      have := pow_nonneg hq n
      have := sub_nonneg.2 (pow_le_one₀ hq hq' (n := n))
      positivity
  · rintro _ ⟨f, p, z, hf, run, rfl⟩
    refine (descent_bound hf.smoothStrong hμ hL hf.critical n 0 z run).trans ?_
    rw [zero_sub, norm_neg]
    have := mul_le_mul_of_nonneg_left hf.norm_le (pow_nonneg hq n)
    linarith

/-- If the gradient errors tend to zero, gradient descent converges to the minimizer. -/
theorem SmoothStrong.tendsto_of_error {f : E → ℝ} (hf : SmoothStrong μ L f) (hμ : 0 < μ)
    (hL : μ ≤ L) {p : E} (hp : ∇ f p = 0) {x y : ℕ → E} {δ : ℕ → ℝ}
    (hy : ∀ n, Reply (δ n) f (x n) (y n)) (hx : ∀ n, x (n+1) = x n - (2 / (μ + L)) • y n)
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) : Filter.Tendsto x Filter.atTop (nhds p) := by
  have pos : 0 < L + μ := by linarith
  have h2 : 0 < 2 / (μ + L) := div_pos two_pos (by linarith)
  refine tendsto_of_error_tendsto_zero (T := fun x => x - (2 / (μ + L)) • ∇ f x)
    (q := (L - μ) / (L + μ)) (δ := fun n => 2 / (μ + L) * δ n)
    (div_nonneg (sub_nonneg.2 hL) pos.le) ((div_lt_one pos).2 (by linarith))
    (fun z => ?_) (fun n => ?_) (by simpa using hδ.const_mul (2 / (μ + L)))
  · have := hf.norm_step_sub_le hμ hL z p
    rwa [hp, smul_zero, sub_zero, ← dist_eq_norm, ← dist_eq_norm] at this
  · rw [hx, dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul,
      Real.norm_of_nonneg h2.le, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hy n) h2.le

end InexactGradient
