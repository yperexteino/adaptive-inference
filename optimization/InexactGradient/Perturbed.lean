import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# Contractions with an error at every step

Let `T` be a map on a metric space with `dist (T x) p ≤ q * dist x p`, where `q < 1`. We follow a
sequence `x` for which `x (n+1)` is only within `δ n` of `T (x n)`.

## Main results

* `dist_le_sum`: the error after `n` steps, for arbitrary `δ`.
* `dist_le_geometric`: for `δ n = (1 - q) * c` the bound is `q^n * R + (1 - q^n) * c`.
* `tendsto_of_error_tendsto_zero`: if `δ` tends to zero then `x` tends to `p`.
-/

open Filter Topology Finset

namespace InexactGradient

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {p : X} {q : ℝ} {x : ℕ → X} {δ : ℕ → ℝ}

/-- One step of the error recursion. -/
theorem dist_succ_le (hT : ∀ z, dist (T z) p ≤ q * dist z p)
    (hx : ∀ n, dist (x (n+1)) (T (x n)) ≤ δ n) (n : ℕ) :
    dist (x (n+1)) p ≤ q * dist (x n) p + δ n := by
  linarith [dist_triangle (x (n+1)) (T (x n)) p, hT (x n), hx n]

/-- An error made at step `i` has shrunk by `q^(n-1-i)` after `n` steps. -/
theorem dist_le_sum (hq : 0 ≤ q) (hT : ∀ z, dist (T z) p ≤ q * dist z p)
    (hx : ∀ n, dist (x (n+1)) (T (x n)) ≤ δ n) (n : ℕ) :
    dist (x n) p ≤ q ^ n * dist (x 0) p + ∑ i ∈ range n, q ^ (n - 1 - i) * δ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have shift : ∑ i ∈ range n, q ^ (n + 1 - 1 - i) * δ i =
        q * ∑ i ∈ range n, q ^ (n - 1 - i) * δ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ]
      ring
    rw [sum_range_succ, shift, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, pow_succ]
    have := dist_succ_le hT hx n
    have := mul_le_mul_of_nonneg_left ih hq
    linarith

/-- If the error of every step is at most `(1 - q) * c`, the distance is at most a convex
combination of the initial distance and `c`. -/
theorem dist_le_geometric (hq : 0 ≤ q) (hT : ∀ z, dist (T z) p ≤ q * dist z p) {c : ℝ}
    (hx : ∀ n, dist (x (n+1)) (T (x n)) ≤ (1 - q) * c) (n : ℕ) :
    dist (x n) p ≤ q ^ n * dist (x 0) p + (1 - q ^ n) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := dist_succ_le hT (δ := fun _ => (1 - q) * c) hx n
    have := mul_le_mul_of_nonneg_left ih hq
    rw [pow_succ]
    linarith

/-- Errors which tend to zero do no harm in the limit, even if they are not summable. -/
theorem tendsto_of_error_tendsto_zero (hq : 0 ≤ q) (hq' : q < 1)
    (hT : ∀ z, dist (T z) p ≤ q * dist z p)
    (hx : ∀ n, dist (x (n+1)) (T (x n)) ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 p) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have pos : 0 < 1 - q := sub_pos.2 hq'
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hδ) ((1 - q) * (ε / 2)) (by positivity)
  -- From step `N` on, the errors are at most `(1 - q) * (ε / 2)`.
  have tail (n : ℕ) : dist (x (N + n)) p ≤ q ^ n * dist (x N) p + (1 - q ^ n) * (ε / 2) := by
    refine dist_le_geometric (x := fun n => x (N + n)) hq hT (fun n => ?_) n
    have h := hN (N + n) (by omega)
    rw [Real.dist_eq, sub_zero] at h
    exact (hx (N + n)).trans ((le_abs_self _).trans h.le)
  have small : Tendsto (fun n => q ^ n * dist (x N) p) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (dist (x N) p)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 small) (ε / 2) (by positivity)
  refine ⟨N + M, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have a := hM k (by omega)
  rw [Real.dist_eq, sub_zero] at a
  have := (le_abs_self _).trans_lt a
  have := tail k
  have := mul_nonneg (pow_nonneg hq k) (half_pos hε).le
  linarith

end InexactGradient
