import InexactGradient.Smooth
import InexactGradient.Perturbed
import AdaptiveInference.Strategy

/-!
# Methods with an inexact gradient

A method is an adaptive strategy which queries points of `E`, receives vectors, and finally
returns a point. If it is run on `f` with error `ε`, the reply to `x` can be any vector within
`ε` of `∇ f x`. The replies are chosen by an adversary, and they need not be the gradient of any
function. There is no restriction on memory, on the choice of the query points or on how the
output is computed.

## Main definitions

* `Reply ε f`: the replies permitted for `f`.
* `Guarantees μ L ε R r T`: the method `T` returns a point within `r` of the minimizer for every
  `f` in the class with minimizer in the ball of radius `R` around `0`.
* `descent η n x`: gradient descent with constant step size `η`, as a method.
-/

open Set AdaptiveInference
open scoped Gradient RealInnerProductSpace

namespace InexactGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A method: queries, replies and the output are points of `E`. -/
abbrev Method (E : Type*) := Tree E E E

section
variable [CompleteSpace E]

/-- Within `ε` of the gradient. -/
def Reply (ε : ℝ) (f : E → ℝ) (x y : E) : Prop := ‖y - ∇ f x‖ ≤ ε

/-- The instances on which a method is judged: `f` is in the class and its critical point `p`
has norm at most `R`. -/
structure Instance (μ L R : ℝ) (f : E → ℝ) (p : E) : Prop where
  smoothStrong : SmoothStrong μ L f
  critical : ∇ f p = 0
  norm_le : ‖p‖ ≤ R

/-- Every possible output of `T` is within `r` of the minimizer, for every instance. -/
def Guarantees (μ L ε R r : ℝ) (T : Method E) : Prop :=
  ∀ f p, Instance μ L R f p → ∀ z, Run (Reply ε f) T z → ‖z - p‖ ≤ r

end

/-- Gradient descent with step size `η`, started at `x`, for `n` steps. -/
def descent (η : ℝ) : ℕ → E → Method E
  | 0, x => .stop x
  | n+1, x => .ask x fun y => descent η n (x - η • y)

theorem descent_within (η : ℝ) (n : ℕ) (x : E) : Within (descent η n x) n := by
  induction n generalizing x with
  | zero => exact .leaf _ _
  | succ n ih => exact .node fun y => ih _

/-- The output of `T` when the reply to `x` is always `g x`. -/
def follow (g : E → E) : Method E → E
  | .stop z => z
  | .ask x k => follow g (k (g x))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem run_follow {ok : E → E → Prop} {g : E → E} (h : ∀ x, ok x (g x)) (T : Method E) :
    Run ok T (follow g T) := by
  induction T with
  | stop z => exact .done z
  | ask x k ih => exact .step (h x) (ih _)

variable [CompleteSpace E] {μ L ε R : ℝ}

/-- A reply bounds the distance to the minimizer. This can be used as a stopping rule. -/
theorem SmoothStrong.norm_sub_le_of_reply {f : E → ℝ} (hf : SmoothStrong μ L f) (hμ : 0 < μ)
    {p x y : E} (hp : ∇ f p = 0) (h : Reply ε f x y) : ‖x - p‖ ≤ (‖y‖ + ε) / μ := by
  rw [le_div_iff₀ hμ, mul_comm]
  have a := hf.mul_norm_sub_le x p
  rw [hp, sub_zero] at a
  have b := norm_sub_norm_le (∇ f x) y
  rw [norm_sub_rev] at b
  unfold Reply at h
  linarith

/-- Every run of gradient descent stays below the convex combination of `‖x - p‖` and `ε / μ`. -/
theorem descent_bound {f : E → ℝ} (hf : SmoothStrong μ L f) (hμ : 0 < μ) (hL : μ ≤ L) {p : E}
    (hp : ∇ f p = 0) (n : ℕ) (x z : E)
    (run : Run (Reply ε f) (descent (2 / (μ + L)) n x) z) :
    ‖z - p‖ ≤ ((L - μ) / (L + μ)) ^ n * ‖x - p‖ + (1 - ((L - μ) / (L + μ)) ^ n) * (ε / μ) := by
  have pos : 0 < L + μ := by linarith
  have hq : 0 ≤ (L - μ) / (L + μ) := div_nonneg (sub_nonneg.2 hL) pos.le
  induction n generalizing x with
  | zero => cases run; simp
  | succ n ih =>
    cases run with
    | @step _ y _ _ hy tail =>
      have a := ih _ tail
      have c := hf.norm_step_sub_le hμ hL x p
      rw [hp, smul_zero, sub_zero] at c
      have e : ‖x - (2 / (μ + L)) • y - p‖ ≤
          (L - μ) / (L + μ) * ‖x - p‖ + (1 - (L - μ) / (L + μ)) * (ε / μ) := by
        have s : x - (2 / (μ + L)) • y - p =
            (x - (2 / (μ + L)) • ∇ f x - p) - (2 / (μ + L)) • (y - ∇ f x) := by
          rw [smul_sub]; abel
        have h2 : 0 < 2 / (μ + L) := div_pos two_pos (by linarith)
        have k : (1 - (L - μ) / (L + μ)) * (ε / μ) = 2 / (μ + L) * ε := by
          have : μ + L ≠ 0 := by linarith
          field_simp
          ring
        rw [s, k]
        refine (norm_sub_le _ _).trans (add_le_add c ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2]
        exact mul_le_mul_of_nonneg_left hy h2.le
      have := mul_le_mul_of_nonneg_left e (pow_nonneg hq n)
      rw [pow_succ]
      linarith

/-! ### Quadratic functions -/

/-- The function `μ/2 * ‖x - p‖^2`, up to a constant. -/
noncomputable def bowl (μ : ℝ) (p x : E) : ℝ := μ / 2 * ‖x‖ ^ 2 + ⟪-(μ • p), x⟫

theorem gradient_bowl (μ : ℝ) (p x : E) : ∇ (bowl μ p) x = μ • (x - p) := by
  have h : HasGradientAt (bowl μ p) _ x := hasGradientAt_quadratic μ (-(μ • p)) x
  rw [h.gradient, smul_sub, sub_eq_add_neg]

theorem bowl_smoothStrong (hμ : 0 ≤ μ) (hL : μ ≤ L) (p : E) : SmoothStrong μ L (bowl μ p) where
  differentiable x := (hasGradientAt_quadratic μ (-(μ • p)) x).differentiableAt
  strongConvex := by
    rw [strongConvexOn_iff_convex]
    refine ((innerSL ℝ (-(μ • p))).toLinearMap.convexOn convex_univ).congr fun x _ => ?_
    simp [bowl, real_inner_smul_left]
  lipschitz x y := by
    rw [gradient_bowl, gradient_bowl, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)

theorem bowl_instance (hμ : 0 ≤ μ) (hL : μ ≤ L) {p : E} (hp : ‖p‖ ≤ R) :
    Instance μ L R (bowl μ p) p :=
  ⟨bowl_smoothStrong hμ hL p, by rw [gradient_bowl, sub_self, smul_zero], hp⟩

end InexactGradient
