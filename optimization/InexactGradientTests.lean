import InexactGradient

/-!
Axioms of the main theorems, and one concrete choice of constants: `μ = 1`, `L = 3`, `ε = 1/10`
and `R = 1`. The contraction factor is `1/2` and the best accuracy is `1/10`.
-/

open InexactGradient AdaptiveInference

/-- info: 'InexactGradient.cocoercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cocoercive

/--
info: 'InexactGradient.SmoothStrong.norm_step_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms SmoothStrong.norm_step_sub_le

/--
info: 'InexactGradient.SmoothStrong.existsUnique_critical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms SmoothStrong.existsUnique_critical

/--
info: 'InexactGradient.SmoothStrong.tendsto_of_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms SmoothStrong.tendsto_of_error

/--
info: 'InexactGradient.descent_worst_case' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms descent_worst_case

/--
info: 'InexactGradient.descent_guarantees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms descent_guarantees

/--
info: 'InexactGradient.isGLB_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms isGLB_accuracy

/--
info: 'InexactGradient.min_le_expected_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms min_le_expected_error

/--
info: 'InexactGradient.exists_run_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms exists_run_value

/--
info: 'InexactGradient.isLeast_accuracy_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms isLeast_accuracy_real

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- After four steps the worst case error is exactly 5/32.
example : IsGreatest (errors (E := Plane) 1 3 (1/10) 1 (descent (2 / (1 + 3)) 4 0)) (5/32) := by
  have h := descent_worst_case (E := Plane) (μ := 1) (L := 3) (ε := 1/10) (R := 1)
    one_pos (by norm_num) (by norm_num) zero_le_one 4
  norm_num at h ⊢
  exact h

-- No method has a guarantee of 9/100.
example (T : Method Plane) : ¬ Guarantees 1 3 (1/10) 1 (9/100) T := fun h => by
  have := min_le_of_guarantees one_pos (by norm_num) (by norm_num) zero_le_one h
  norm_num at this

-- Some method has a guarantee of 11/100.
example : ∃ (n : ℕ) (T : Method Plane), Within T n ∧ Guarantees 1 3 (1/10) 1 (11/100) T :=
  exists_guarantees one_pos (by norm_num) (by norm_num)

-- On the line four queries reach the accuracy 1/10 itself, for any `L`.
example (L : ℝ) : Guarantees 1 L (1/10) 1 (1/10) (bisect 1 (1/10) 4 (-1) 1) := by
  have h := bisect_guarantees (μ := 1) (L := L) (ε := 1/10) (R := 1) (n := 4)
    one_pos (by norm_num)
  norm_num at h ⊢
  exact h

-- With `ε = 0` and `L = μ` one step finds the minimizer.
example (f : Plane → ℝ) (p z : Plane) (h : Instance 1 1 1 f p)
    (run : Run (Reply 0 f) (descent (2 / (1 + 1)) 1 0) z) : z = p := by
  have := descent_bound h.smoothStrong one_pos le_rfl h.critical 1 0 z run
  norm_num at this
  exact sub_eq_zero.1 this
