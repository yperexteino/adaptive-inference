import AdaptiveInference

/-! Concrete cases of the sensor game, on both sides of each boundary. -/

open BlindSpots

/-- Some sparse game with these numbers is solvable in three queries. -/
def ThreeSuffice (m : Nat) (e D : Rat) : Prop :=
  ∃ (Q : Type) (G : Game Q m e D), G.SolvableIn 3

-- Four per side: the boundary is 6, and it is excluded.
example : ¬ ThreeSuffice 4 1 6 := fun h =>
  absurd ((range_threshold (by decide) (by decide +kernel)).1 h) (by decide +kernel)

example : ThreeSuffice 4 1 (601/100) :=
  (range_threshold (by decide) (by decide +kernel)).2 (by decide +kernel)

-- Three per side: the boundary drops to 2.
example : ¬ ThreeSuffice 3 1 2 := fun h =>
  absurd ((small_threshold (by decide) (by decide) (by decide +kernel)).1 h) (by decide +kernel)

example : ThreeSuffice 3 1 (201/100) :=
  (small_threshold (by decide) (by decide) (by decide +kernel)).2 (by decide +kernel)

-- 512 per side.
example : ¬ ThreeSuffice 512 1 1022 := fun h =>
  absurd ((range_threshold (by decide) (by decide +kernel)).1 h) (by decide +kernel)

example : ThreeSuffice 512 1 1023 :=
  (range_threshold (by decide) (by decide +kernel)).2 (by decide +kernel)

-- An exact sensor needs any positive range.
example : ¬ ThreeSuffice 4 0 0 := fun h =>
  absurd ((range_threshold (by decide) (by decide +kernel)).1 h) (by decide +kernel)

example : ThreeSuffice 4 0 (1/100) :=
  (range_threshold (by decide) (by decide +kernel)).2 (by decide +kernel)
