import InexactGradient.WorstCase
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The best accuracy of any method

The minimizer is known to lie in the ball of radius `R`, and each gradient may be wrong by `ε`.
The best accuracy which can be guaranteed is `min R (ε / μ)`. The lower bound holds for every
adaptive method with any number of queries, and it does not involve `L`.

## Main results

* `exists_run_far`, `min_le_of_guarantees`: the lower bound.
* `exists_run_value`: a lower bound for `f z - f p`, where `z` is the output.
* `descent_guarantees`: a number of steps after which gradient descent has accuracy `r > ε / μ`.
* `isGLB_accuracy`: the infimum of the accuracies which can be guaranteed is `min R (ε / μ)`.
* `min_le_expected_error`: the lower bound for the expected error of a randomized method.

For the lower bound take the functions `μ/2 * ‖x - p‖^2` and `μ/2 * ‖x + p‖^2` with
`‖p‖ = min R (ε / μ)`. Their gradients at `x` are `μ • x - μ • p` and `μ • x + μ • p`, so `μ • x` is
a permitted reply for both. By `common_run` some output occurs for both functions, and it cannot
be closer than `‖p‖` to `p` and to `-p`.
-/

open Set AdaptiveInference MeasureTheory
open scoped Gradient RealInnerProductSpace ENNReal

namespace InexactGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ L ε R r : ℝ}

/-- The reply `μ • x` is permitted for `bowl μ p` if `μ * ‖p‖ ≤ ε`. -/
theorem reply_bowl (hμ : 0 ≤ μ) {p : E} (hp : μ * ‖p‖ ≤ ε) (x : E) :
    Reply ε (bowl μ p) x (μ • x) := by
  rwa [Reply, gradient_bowl, ← smul_sub, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hμ]

omit [CompleteSpace E] in
/-- A point `p` with `‖p‖ = min R (ε / μ)`. -/
theorem exists_hard_point [Nontrivial E] (hμ : 0 < μ) (hε : 0 ≤ ε) (hR : 0 ≤ R) :
    ∃ p : E, ‖p‖ = min R (ε / μ) ∧ ‖p‖ ≤ R ∧ μ * ‖p‖ ≤ ε := by
  obtain ⟨p, hp⟩ := exists_norm_eq E (le_min hR (div_nonneg hε hμ.le))
  refine ⟨p, hp, hp ▸ min_le_left _ _, ?_⟩
  rw [hp, mul_comm, ← le_div_iff₀ hμ]
  exact min_le_right _ _

/-- For every method there are a function in the class and a run on it which ends at distance at
least `min R (ε / μ)` from the minimizer. -/
theorem exists_run_far [Nontrivial E] (hμ : 0 < μ) (hL : μ ≤ L) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (T : Method E) :
    ∃ f p z, Instance μ L R f p ∧ Run (Reply ε f) T z ∧ min R (ε / μ) ≤ ‖z - p‖ := by
  obtain ⟨p, hp, hpR, hpε⟩ := exists_hard_point (E := E) hμ hε hR
  have hpR' : ‖-p‖ ≤ R := by rwa [norm_neg]
  have hpε' : μ * ‖-p‖ ≤ ε := by rwa [norm_neg]
  obtain ⟨z, run, run'⟩ := common_run
    (fun x => ⟨μ • x, reply_bowl hμ.le hpε x, reply_bowl hμ.le hpε' x⟩) T
  have c : ‖(2 : ℝ) • p‖ ≤ ‖z - -p‖ + ‖z - p‖ := by
    rw [show (2 : ℝ) • p = (z - -p) - (z - p) by rw [two_smul]; abel]
    exact norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg two_pos.le] at c
  rcases le_total ‖p‖ ‖z - p‖ with h | h
  · exact ⟨_, p, z, bowl_instance hμ.le hL hpR, run, hp ▸ h⟩
  · exact ⟨_, -p, z, bowl_instance hμ.le hL hpR', run', hp ▸ by linarith⟩

/-- The corresponding bound for function values. If `ε ≤ μ * R` the bound equals
`ε^2 / (2 * μ)`. -/
theorem exists_run_value [Nontrivial E] (hμ : 0 < μ) (hL : μ ≤ L) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (T : Method E) :
    ∃ f p z, Instance μ L R f p ∧ Run (Reply ε f) T z ∧
      μ / 2 * min R (ε / μ) ^ 2 ≤ f z - f p := by
  obtain ⟨f, p, z, hf, run, far⟩ := exists_run_far hμ hL hε hR T
  refine ⟨f, p, z, hf, run, ?_⟩
  have a := hf.smoothStrong.quadratic_lower p z
  rw [hf.critical, inner_zero_left] at a
  have b := pow_le_pow_left₀ (le_min hR (div_nonneg hε hμ.le)) far 2
  have := mul_le_mul_of_nonneg_left b (half_pos hμ).le
  linarith

/-- No method guarantees an accuracy better than `min R (ε / μ)`. -/
theorem min_le_of_guarantees [Nontrivial E] (hμ : 0 < μ) (hL : μ ≤ L) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    {T : Method E} (h : Guarantees μ L ε R r T) : min R (ε / μ) ≤ r := by
  obtain ⟨f, p, z, hf, run, far⟩ := exists_run_far hμ hL hε hR T
  exact far.trans (h f p hf z run)

/-- A sufficient number of steps for accuracy `r > ε / μ`. -/
theorem descent_guarantees (hμ : 0 < μ) (hL : μ ≤ L) (hr : ε / μ < r) (hR : ε / μ < R) {n : ℕ}
    (hn : (L + μ) / (2 * μ) * Real.log ((R - ε / μ) / (r - ε / μ)) ≤ n) :
    Guarantees (E := E) μ L ε R r (descent (2 / (μ + L)) n 0) := by
  have pos : 0 < L + μ := by linarith
  have hr' := sub_pos.2 hr
  have hR' := sub_pos.2 hR
  have hq : 0 ≤ (L - μ) / (L + μ) := div_nonneg (sub_nonneg.2 hL) pos.le
  have key : ((L - μ) / (L + μ)) ^ n * (R - ε / μ) ≤ r - ε / μ := by
    have a : (L - μ) / (L + μ) ≤ Real.exp (-(2 * μ / (L + μ))) := by
      have := Real.add_one_le_exp (-(2 * μ / (L + μ)))
      have e : (L - μ) / (L + μ) = -(2 * μ / (L + μ)) + 1 := by field_simp; ring
      rwa [e]
    have b : Real.log ((R - ε / μ) / (r - ε / μ)) ≤ n * (2 * μ / (L + μ)) := by
      have := mul_le_mul_of_nonneg_right hn (div_pos (mul_pos two_pos hμ) pos).le
      refine le_trans (le_of_eq ?_) this
      field_simp
    have c : ((L - μ) / (L + μ)) ^ n ≤ ((R - ε / μ) / (r - ε / μ))⁻¹ := by
      refine (pow_le_pow_left₀ hq a n).trans ?_
      rw [← Real.exp_nat_mul, ← Real.exp_log (inv_pos.2 (div_pos hR' hr')), Real.log_inv]
      exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ ((R - ε / μ) / (r - ε / μ))⁻¹ * (R - ε / μ) :=
          mul_le_mul_of_nonneg_right c hR'.le
      _ = r - ε / μ := by rw [inv_div, div_mul_cancel₀ _ hR'.ne']
  intro f p hf z run
  have d := descent_bound hf.smoothStrong hμ hL hf.critical n 0 z run
  rw [zero_sub, norm_neg] at d
  have := mul_le_mul_of_nonneg_left hf.norm_le (pow_nonneg hq n)
  linarith

/-- Every accuracy above `min R (ε / μ)` is reached with finitely many queries. -/
theorem exists_guarantees (hμ : 0 < μ) (hL : μ ≤ L) (hr : min R (ε / μ) < r) :
    ∃ (n : ℕ) (T : Method E), Within T n ∧ Guarantees μ L ε R r T := by
  rcases le_or_gt R (ε / μ) with h | h
  · rw [min_eq_left h] at hr
    refine ⟨0, .stop 0, .leaf _ _, fun f p hf z run => ?_⟩
    cases run
    rw [zero_sub, norm_neg]
    exact hf.norm_le.trans hr.le
  · rw [min_eq_right h.le] at hr
    obtain ⟨n, hn⟩ := exists_nat_ge ((L + μ) / (2 * μ) * Real.log ((R - ε / μ) / (r - ε / μ)))
    exact ⟨n, _, descent_within _ n 0, descent_guarantees hμ hL hr h hn⟩

/-- The best accuracy is `min R (ε / μ)`. The infimum is over all methods, with no limit on the
number of queries. -/
theorem isGLB_accuracy [Nontrivial E] (hμ : 0 < μ) (hL : μ ≤ L) (hε : 0 ≤ ε) (hR : 0 ≤ R) :
    IsGLB {r | ∃ T : Method E, Guarantees μ L ε R r T} (min R (ε / μ)) := by
  refine ⟨fun r ⟨T, h⟩ => min_le_of_guarantees hμ hL hε hR h, fun b hb => ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨-, T, -, h⟩ := exists_guarantees (E := E) hμ hL hr
  exact hb ⟨T, h⟩

/-- Randomization does not help. A randomized method is a family `T ω` of methods, with `ω` drawn
from a probability measure `ρ`. There are a function in the class and a fixed map `g` which gives
permitted replies, chosen before `ω` is drawn, such that the expected error is at least
`min R (ε / μ)`. The expectation is a Lebesgue integral with values in `[0, ∞]`. -/
theorem min_le_expected_error [Nontrivial E] (hμ : 0 < μ) (hL : μ ≤ L) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] (T : Ω → Method E)
    (hT : AEStronglyMeasurable (fun ω => follow (fun x => μ • x) (T ω)) ρ) :
    ∃ f p, Instance μ L R f p ∧ ∃ g : E → E, (∀ x, Reply ε f x (g x)) ∧
      ENNReal.ofReal (min R (ε / μ)) ≤ ∫⁻ ω, ‖follow g (T ω) - p‖ₑ ∂ρ := by
  obtain ⟨p, hp, hpR, hpε⟩ := exists_hard_point (E := E) hμ hε hR
  have hpR' : ‖-p‖ ≤ R := by rwa [norm_neg]
  have hpε' : μ * ‖-p‖ ≤ ε := by rwa [norm_neg]
  rw [← hp, ofReal_norm]
  by_contra! small
  have a := small _ _ (bowl_instance hμ.le hL hpR) _ (reply_bowl hμ.le hpε)
  have b := small _ _ (bowl_instance hμ.le hL hpR') _ (reply_bowl hμ.le hpε')
  have total : ‖p‖ₑ + ‖p‖ₑ ≤ (∫⁻ ω, ‖follow (fun x => μ • x) (T ω) - p‖ₑ ∂ρ) +
      ∫⁻ ω, ‖follow (fun x => μ • x) (T ω) - -p‖ₑ ∂ρ := by
    have meas : AEMeasurable (fun ω => ‖follow (fun x => μ • x) (T ω) - p‖ₑ) ρ :=
      (hT.sub aestronglyMeasurable_const).enorm
    rw [← lintegral_add_left' meas]
    calc ‖p‖ₑ + ‖p‖ₑ = ∫⁻ _, (‖p‖ₑ + ‖p‖ₑ) ∂ρ := by simp
      _ ≤ _ := lintegral_mono fun ω => ?_
    set z := follow (fun x => μ • x) (T ω)
    have two : ‖p‖ₑ + ‖p‖ₑ = ‖(z - -p) - (z - p)‖ₑ := by
      rw [show (z - -p) - (z - p) = (2 : ℝ) • p by rw [two_smul]; abel, enorm_smul, ← two_mul]
      congr 1
      rw [← ofReal_norm]
      norm_num
    rw [two, add_comm]
    exact enorm_sub_le
  exact absurd (total.trans_lt (ENNReal.add_lt_add a b)) (lt_irrefl _)

end InexactGradient
