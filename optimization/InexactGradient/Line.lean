import InexactGradient.Accuracy

/-!
# Functions of one variable

On the real line the best accuracy `min R (ε / μ)` is attained if `ε` is positive. The method is
bisection with a different stopping rule, and it takes `n` queries as soon as `R * μ ≤ 2^n * ε`.
The constant `L` does not enter.

If the reply `y` at `x` satisfies `|y| ≤ ε`, the minimizer is within `ε / μ` of `x - y / μ` and we
stop. Otherwise the sign of `y` is the sign of the derivative, and half of the interval can be
discarded.
-/

open Set AdaptiveInference
open scoped Gradient RealInnerProductSpace

namespace InexactGradient

private theorem abs_mul_of_pos {a b : ℝ} (hb : 0 < b) : |a * b| = |a| * b := by
  rw [abs_mul, abs_of_pos hb]

variable {μ L ε R : ℝ}

/-- Bisection on `[lo, hi]` with at most `n` queries. -/
noncomputable def bisect (μ ε : ℝ) : ℕ → ℝ → ℝ → Method ℝ
  | 0, lo, hi => .stop ((lo + hi) / 2)
  | n+1, lo, hi => .ask ((lo + hi) / 2) fun y =>
      if |y| ≤ ε then .stop ((lo + hi) / 2 - y / μ)
      else if 0 < y then bisect μ ε n lo ((lo + hi) / 2)
      else bisect μ ε n ((lo + hi) / 2) hi

theorem bisect_within (μ ε : ℝ) (n : ℕ) (lo hi : ℝ) : Within (bisect μ ε n lo hi) n := by
  induction n generalizing lo hi with
  | zero => exact .leaf _ _
  | succ n ih =>
    refine .node fun y => ?_
    split_ifs
    · exact .leaf _ _
    · exact ih _ _
    · exact ih _ _

theorem bisect_spec {f : ℝ → ℝ} (hf : SmoothStrong μ L f) (hμ : 0 < μ) {p : ℝ}
    (hp : ∇ f p = 0) (n : ℕ) (lo hi z : ℝ) (h₁ : lo ≤ p) (h₂ : p ≤ hi)
    (len : (hi - lo) * μ ≤ 2 ^ n * (2 * ε)) (run : Run (Reply ε f) (bisect μ ε n lo hi) z) :
    |z - p| ≤ ε / μ := by
  induction n generalizing lo hi with
  | zero =>
    cases run
    rw [le_div_iff₀ hμ, ← abs_mul_of_pos hμ, abs_le]
    constructor <;> nlinarith
  | succ n ih =>
    cases run with
    | @step _ y _ _ hy tail =>
      set x := (lo + hi) / 2 with hx
      have m : μ * (x - p) ^ 2 ≤ ∇ f x * (x - p) := by
        have := hf.mul_norm_sq_le_inner x p
        rw [hp, sub_zero, Real.norm_eq_abs, sq_abs] at this
        simpa [mul_comm] using this
      have hy' := abs_le.1 (show |y - ∇ f x| ≤ ε from hy)
      beta_reduce at tail
      split_ifs at tail with small sign
      · cases tail
        have hs := abs_le.1 small
        rw [le_div_iff₀ hμ, ← abs_mul_of_pos hμ,
          show (x - y / μ - p) * μ = μ * (x - p) - y by field_simp; ring, abs_le]
        rcases lt_trichotomy (x - p) 0 with neg | zero | pos
        · have : ∇ f x ≤ μ * (x - p) := by nlinarith
          constructor <;> nlinarith
        · rw [zero]; constructor <;> linarith
        · have : μ * (x - p) ≤ ∇ f x := by nlinarith
          constructor <;> nlinarith
      · rw [abs_of_pos sign, not_le] at small
        refine ih _ _ h₁ ?_ ?_ tail
        · by_contra! h
          nlinarith
        · rw [pow_succ] at len
          rw [hx]; linarith
      · rw [abs_of_nonpos (not_lt.1 sign), not_le] at small
        refine ih _ _ ?_ h₂ ?_ tail
        · by_contra! h
          nlinarith
        · rw [pow_succ] at len
          rw [hx]; linarith

/-- Bisection has accuracy `ε / μ` after `n` queries if `R * μ ≤ 2^n * ε`. -/
theorem bisect_guarantees (hμ : 0 < μ) {n : ℕ} (hn : R * μ ≤ 2 ^ n * ε) :
    Guarantees μ L ε R (ε / μ) (bisect μ ε n (-R) R) := by
  intro f p hf z run
  have := abs_le.1 (show |p| ≤ R from hf.norm_le)
  exact bisect_spec hf.smoothStrong hμ hf.critical n _ _ z this.1 this.2 (by linarith) run

/-- For functions of one variable and `ε > 0` the best accuracy is attained. -/
theorem isLeast_accuracy_real (hμ : 0 < μ) (hL : μ ≤ L) (hε : 0 < ε) (hR : 0 ≤ R) :
    IsLeast {r | ∃ T : Method ℝ, Guarantees μ L ε R r T} (min R (ε / μ)) := by
  refine ⟨?_, (isGLB_accuracy hμ hL hε.le hR).1⟩
  rcases le_total R (ε / μ) with h | h
  · rw [min_eq_left h]
    refine ⟨.stop 0, fun f p hf z run => ?_⟩
    cases run
    rw [zero_sub, norm_neg]
    exact hf.norm_le
  · rw [min_eq_right h]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R * μ / ε) (one_lt_two (α := ℝ))
    exact ⟨_, bisect_guarantees hμ ((div_le_iff₀ hε).1 hn.le)⟩

end InexactGradient
