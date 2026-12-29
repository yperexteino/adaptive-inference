import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# Strongly convex functions with Lipschitz gradient

Let `E` be a real Hilbert space, possibly of infinite dimension. We consider differentiable
functions `f : E → ℝ` which are `μ`-strongly convex and whose gradient is Lipschitz with
constant `L`. In this file we prove that the gradient step with step size `2 / (μ + L)` is a
contraction with factor `(L - μ) / (L + μ)`, and deduce that `f` has exactly one critical point.

The only hypotheses are the ones in `SmoothStrong`. In particular the quadratic bounds, the
cocoercivity of the gradient and the existence of a minimizer are proved here.

## Main results

* `SmoothStrong.quadratic_lower`, `SmoothStrong.quadratic_upper`: the two quadratic bounds.
* `cocoercive`: the inequality of Baillon and Haddad.
* `SmoothStrong.norm_step_sub_le`: the gradient step is a contraction.
* `SmoothStrong.existsUnique_critical`: there is a unique point with zero gradient.
* `SmoothStrong.isMinOn_iff`: the critical point is the minimizer.
-/

open Set InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal

namespace InexactGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `f` is differentiable, `μ`-strongly convex, and `∇ f` is Lipschitz with constant `L`. -/
structure SmoothStrong (μ L : ℝ) (f : E → ℝ) : Prop where
  differentiable : Differentiable ℝ f
  strongConvex : StrongConvexOn univ μ f
  lipschitz : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖

/-- Derivative along a line. -/
theorem hasDerivAt_line {f : E → ℝ} (hf : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) ⟪∇ f (x + t • v), v⟫ t := by
  have h := (hf (x + t • v)).hasGradientAt.hasFDerivAt
  have l : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  simpa using h.comp_hasDerivAt t l

/-- The tangent of a convex function lies below it. -/
theorem tangent_le {h : E → ℝ} (hd : Differentiable ℝ h) (hc : ConvexOn ℝ univ h) (x y : E) :
    h x + ⟪∇ h x, y - x⟫ ≤ h y := by
  have line : ConvexOn ℝ univ (fun s : ℝ => h (x + s • (y - x))) := by
    have := hc.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
    refine (this.congr ?_).subset (subset_univ _) convex_univ
    intro s _
    simp [AffineMap.lineMap_apply, add_comm]
  have d := hasDerivAt_line hd x (y - x) 0
  have := line.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one d
  simp [slope_def_field] at this
  linarith

omit [CompleteSpace E] in
/-- If a function lies above its tangents and at most `ℓ/2 * ‖y - x‖^2` above them, then `g` is
cocoercive. This is the inequality of Baillon and Haddad. -/
theorem cocoercive {h : E → ℝ} {g : E → E} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (lower : ∀ x y, h x + ⟪g x, y - x⟫ ≤ h y)
    (upper : ∀ x y, h y ≤ h x + ⟪g x, y - x⟫ + ℓ / 2 * ‖y - x‖ ^ 2) (x y : E) :
    ‖g x - g y‖ ^ 2 ≤ ℓ * ⟪g x - g y, x - y⟫ := by
  have half (t : ℝ) (x y : E) :
      h x + ⟪g x, y - x⟫ + (t - ℓ / 2 * t ^ 2) * ‖g x - g y‖ ^ 2 ≤ h y := by
    have a := lower x (y - t • (g y - g x))
    have b := upper y (y - t • (g y - g x))
    have e₁ : ⟪g x, y - t • (g y - g x) - x⟫ = ⟪g x, y - x⟫ - t * ⟪g x, g y - g x⟫ := by
      rw [show y - t • (g y - g x) - x = (y - x) - t • (g y - g x) by abel, inner_sub_right,
        real_inner_smul_right]
    have e₂ : ⟪g y, y - t • (g y - g x) - y⟫ = - (t * ⟪g y, g y - g x⟫) := by
      rw [show y - t • (g y - g x) - y = -(t • (g y - g x)) by abel, inner_neg_right,
        real_inner_smul_right]
    have e₃ : ‖y - t • (g y - g x) - y‖ ^ 2 = t ^ 2 * ‖g x - g y‖ ^ 2 := by
      rw [show y - t • (g y - g x) - y = t • (g x - g y) by rw [smul_sub, smul_sub]; abel,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have e₄ : ⟪g y, g y - g x⟫ - ⟪g x, g y - g x⟫ = ‖g x - g y‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev]
    rw [e₁] at a
    rw [e₂, e₃] at b
    have : t * ⟪g y, g y - g x⟫ - t * ⟪g x, g y - g x⟫ = t * ‖g x - g y‖ ^ 2 := by
      rw [← mul_sub, e₄]
    nlinarith
  have key (t : ℝ) : (2 * t - ℓ * t ^ 2) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ := by
    have a := half t x y
    have b := half t y x
    rw [norm_sub_rev (g y)] at b
    have e : ⟪g x - g y, x - y⟫ = -⟪g x, y - x⟫ - ⟪g y, x - y⟫ := by
      rw [inner_sub_left, ← neg_sub y x, inner_neg_right, inner_neg_right]
    rw [e]
    linarith
  rcases hℓ.eq_or_lt with rfl | pos
  · have k₀ := key 0
    have := sq_nonneg ‖g x - g y‖
    simp only [zero_mul, sub_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at k₀ ⊢
    by_contra! pos
    -- With `s = ⟪g x - g y, x - y⟫ ≥ 0`, the choice of `t` below makes the left side exceed `s`.
    have k := key ((⟪g x - g y, x - y⟫ + 1) / ‖g x - g y‖ ^ 2)
    rw [zero_mul, sub_zero, mul_assoc, div_mul_cancel₀ _ pos.ne'] at k
    linarith
  · have k := key ℓ⁻¹
    have : 2 * ℓ⁻¹ - ℓ * ℓ⁻¹ ^ 2 = ℓ⁻¹ := by field_simp; ring
    rw [this, inv_mul_le_iff₀ pos] at k
    exact k

namespace SmoothStrong

variable {μ L : ℝ} {f : E → ℝ}

theorem hasGradientAt (hf : SmoothStrong μ L f) (x : E) : HasGradientAt f (∇ f x) x :=
  (hf.differentiable x).hasGradientAt

/-- The gradient of `c/2 * ‖x‖^2 + ⟪b, x⟫` is `c • x + b`. -/
theorem _root_.InexactGradient.hasGradientAt_quadratic (c : ℝ) (b x : E) :
    HasGradientAt (fun x : E => c / 2 * ‖x‖ ^ 2 + ⟪b, x⟫) (c • x + b) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (c / 2)).add
    (innerSL ℝ b).hasFDerivAt
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

/-- `f` lies above its tangents by at least `μ/2 * ‖y - x‖^2`. -/
theorem quadratic_lower (hf : SmoothStrong μ L f) (x y : E) :
    f x + ⟪∇ f x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hc := strongConvexOn_iff_convex.1 hf.strongConvex
  have grad (z : E) : HasGradientAt (fun x => f x - μ / 2 * ‖x‖ ^ 2) (∇ f z - μ • z) z := by
    have a := (hf.hasGradientAt z).hasFDerivAt
    have b := (hasGradientAt_quadratic μ (0 : E) z).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa using a.sub b
  have t := tangent_le (fun z => (grad z).differentiableAt) hc x y
  rw [(grad x).gradient, inner_sub_left, real_inner_smul_left] at t
  have e : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y - x⟫ - ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  rw [e]
  linarith

/-- The descent lemma: `f` lies above its tangents by at most `L/2 * ‖y - x‖^2`. -/
theorem quadratic_upper (hf : SmoothStrong μ L f) (x y : E) :
    f y ≤ f x + ⟪∇ f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  set v := y - x
  let φ : ℝ → ℝ := fun t => f (x + t • v) - t * ⟪∇ f x, v⟫ - L / 2 * ‖v‖ ^ 2 * t ^ 2
  have d (t : ℝ) : HasDerivAt φ (⟪∇ f (x + t • v), v⟫ - ⟪∇ f x, v⟫ - L * ‖v‖ ^ 2 * t) t := by
    have h := ((hasDerivAt_line hf.differentiable x v t).sub
      ((hasDerivAt_id t).mul_const ⟪∇ f x, v⟫)).sub
      ((hasDerivAt_pow 2 t).const_mul (L / 2 * ‖v‖ ^ 2))
    refine h.congr_deriv ?_
    simp
    ring
  have anti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(d t).deriv, ← inner_sub_left]
    have c := real_inner_le_norm (∇ f (x + t • v) - ∇ f x) v
    have l := hf.lipschitz (x + t • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at l
    nlinarith [mul_le_mul_of_nonneg_right l (norm_nonneg v)]
  have := anti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ, zero_smul, add_zero, one_smul, v, add_sub_cancel] at this
  simp only [v]
  linarith

/-- The function `f - μ/2 * ‖x‖^2` has a cocoercive gradient with constant `L - μ`. -/
theorem norm_sq_shifted_le (hf : SmoothStrong μ L f) (hL : μ ≤ L) (x y : E) :
    ‖(∇ f x - μ • x) - (∇ f y - μ • y)‖ ^ 2 ≤
      (L - μ) * ⟪(∇ f x - μ • x) - (∇ f y - μ • y), x - y⟫ := by
  have e (x y : E) : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y - x⟫ - ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  refine cocoercive (h := fun x => f x - μ / 2 * ‖x‖ ^ 2) (g := fun x => ∇ f x - μ • x)
    (sub_nonneg.2 hL) ?_ ?_ x y
  · intro x y
    have := hf.quadratic_lower x y
    simp only [inner_sub_left, real_inner_smul_left]
    linarith [e x y, congrArg (μ / 2 * ·) (e x y)]
  · intro x y
    have := hf.quadratic_upper x y
    simp only [inner_sub_left, real_inner_smul_left]
    linarith [congrArg (μ / 2 * ·) (e x y)]

/-- The gradient step with step size `2 / (μ + L)` is a contraction. -/
theorem norm_step_sub_le (hf : SmoothStrong μ L f) (hμ : 0 < μ) (hL : μ ≤ L) (x y : E) :
    ‖(x - (2 / (μ + L)) • ∇ f x) - (y - (2 / (μ + L)) • ∇ f y)‖ ≤
      (L - μ) / (L + μ) * ‖x - y‖ := by
  have pos : 0 < L + μ := by linarith
  set d := (∇ f x - μ • x) - (∇ f y - μ • y) with hd
  have c : ‖d‖ ^ 2 ≤ (L - μ) * ⟪d, x - y⟫ := hf.norm_sq_shifted_le hL x y
  have split : (x - (2 / (μ + L)) • ∇ f x) - (y - (2 / (μ + L)) • ∇ f y) =
      (L + μ)⁻¹ • ((L - μ) • (x - y) - (2 : ℝ) • d) := by
    have : ∇ f x - ∇ f y = d + μ • (x - y) := by rw [hd, smul_sub]; abel
    rw [show (x - (2 / (μ + L)) • ∇ f x) - (y - (2 / (μ + L)) • ∇ f y) =
      (x - y) - (2 / (μ + L)) • (∇ f x - ∇ f y) by rw [smul_sub]; abel, this]
    have ne : L + μ ≠ 0 := pos.ne'
    have ne' : μ + L ≠ 0 := by rwa [add_comm]
    match_scalars <;> field_simp <;> ring
  rw [split, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 pos), div_mul_eq_mul_div,
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 pos).le
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (sub_nonneg.2 hL) (norm_nonneg _)) |>.2
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
  norm_num
  nlinarith

/-- The gradient is strongly monotone. -/
theorem mul_norm_sq_le_inner (hf : SmoothStrong μ L f) (x y : E) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫ := by
  have a := hf.quadratic_lower x y
  have b := hf.quadratic_lower y x
  rw [norm_sub_rev y x] at a
  have e : ⟪∇ f x - ∇ f y, x - y⟫ = -⟪∇ f x, y - x⟫ - ⟪∇ f y, x - y⟫ := by
    rw [inner_sub_left, ← neg_sub y x, inner_neg_right, inner_neg_right]
  linarith

/-- Two points are at most as far apart as their gradients allow. -/
theorem mul_norm_sub_le (hf : SmoothStrong μ L f) (x y : E) :
    μ * ‖x - y‖ ≤ ‖∇ f x - ∇ f y‖ := by
  rcases (norm_nonneg (x - y)).eq_or_lt with h | pos
  · rw [← h, mul_zero]; exact norm_nonneg _
  have a := hf.mul_norm_sq_le_inner x y
  have c := real_inner_le_norm (∇ f x - ∇ f y) (x - y)
  refine le_of_mul_le_mul_right ?_ pos
  nlinarith

/-- There is exactly one point where the gradient vanishes. -/
theorem existsUnique_critical (hf : SmoothStrong μ L f) (hμ : 0 < μ) (hL : μ ≤ L) :
    ∃! p, ∇ f p = 0 := by
  have pos : 0 < L + μ := by linarith
  have step : 2 / (μ + L) ≠ 0 := (div_pos two_pos (by linarith)).ne'
  have hq : 0 ≤ (L - μ) / (L + μ) := div_nonneg (sub_nonneg.2 hL) pos.le
  have hc : ContractingWith ⟨_, hq⟩ fun x => x - (2 / (μ + L)) • ∇ f x := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [← NNReal.coe_lt_coe]
      exact (div_lt_one pos).2 (by linarith)
    · rw [dist_eq_norm, dist_eq_norm]
      exact hf.norm_step_sub_le hμ hL x y
  have fixed (p : E) : p - (2 / (μ + L)) • ∇ f p = p ↔ ∇ f p = 0 := by
    rw [sub_eq_self, smul_eq_zero, or_iff_right step]
  refine ⟨ContractingWith.fixedPoint _ hc, (fixed _).1 hc.fixedPoint_isFixedPt, ?_⟩
  intro p hp
  exact hc.fixedPoint_unique ((fixed p).2 hp)

/-- The critical point is the minimizer. -/
theorem isMinOn_iff (hf : SmoothStrong μ L f) (hμ : 0 ≤ μ) (p : E) :
    IsMinOn f univ p ↔ ∇ f p = 0 := by
  constructor
  · intro h
    have := (h.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero (hf.hasGradientAt p).hasFDerivAt
    simpa using this
  · intro h y _
    have := hf.quadratic_lower p y
    rw [h, inner_zero_left] at this
    have := mul_nonneg (half_pos (zero_lt_one' ℝ)).le (mul_nonneg hμ (sq_nonneg ‖y - p‖))
    simp only [mem_setOf_eq]
    linarith

end SmoothStrong
end InexactGradient
