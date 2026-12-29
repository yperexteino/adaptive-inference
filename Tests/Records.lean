import AdaptiveInference

/-! Concrete cases of the record model, on both sides of each boundary. -/

open Archive AdaptiveInference

example : ¬ Robust 10 4 := by
  rw [robust_iff _ _ (by grind) (by grind)]
  decide +kernel

example : Robust 8 (14/3) := by
  rw [robust_iff _ _ (by grind) (by grind)]
  decide +kernel

example : ¬ (∃ t, ¬ Ambiguous 8 t (9/2)) := by
  rw [one_query_iff _ _ (by grind)]
  decide +kernel

example : ∃ t, ¬ Ambiguous 8 t 4 := by
  rw [one_query_iff _ _ (by grind)]
  decide +kernel

example : canSolve [rowA,rowC 10] [rowB,rowC 10] 4 = true := by decide +kernel

example : canSolve [rowA,rowC 10] [rowB,rowC 10] (9/2) = false := by decide +kernel

example : checkCross [rowB,rowC 7] [rowB,rowC 7] 0 = false := by decide +kernel

example : checkCross [] [] 0 = true := by decide +kernel

example : canSolve [rowB] [rowA] 4 = true := by decide +kernel

example : canSolve [rowA] [rowA] 0 = false := by decide +kernel

example : ¬ ∃ P, ArchiveWorks 1024 P ∧ Within P 9 := by
  rintro ⟨P,w,d⟩
  have := (parity_adaptive 10).2 P 9 w d
  omega

example (xs : List Rat) (h : xs.length = 1022) : ¬ ArchiveBatch 1024 xs := by
  intro b
  have := (parity_fixed 1023).2 xs b
  omega
