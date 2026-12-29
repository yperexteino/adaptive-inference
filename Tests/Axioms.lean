import AdaptiveInference

/-!
Each main theorem may use Lean's three standard axioms and nothing else. The build fails if
this output changes, for example because a proof was left open.
-/

/-- info: 'BlindSpots.range_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.range_threshold

/-- info: 'BlindSpots.range_of_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.range_of_three

/-- info: 'BlindSpots.not_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.not_two

/-- info: 'BlindSpots.three_versus_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.three_versus_square

/-- info: 'BlindSpots.Game.Solves.fixed_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.Game.Solves.fixed_cost

/-- info: 'BlindSpots.Game.fixedSolves_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.Game.fixedSolves_iff

/-- info: 'BlindSpots.solvable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.solvable_iff

/-- info: 'BlindSpots.middle_regime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.middle_regime

/-- info: 'BlindSpots.small_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.small_threshold

/-- info: 'BlindSpots.formula_fails_at_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.formula_fails_at_three

/-- info: 'BlindSpots.digit_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.digit_upper

/-- info: 'BlindSpots.halving_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.halving_upper

/-- info: 'BlindSpots.four_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.four_hypotheses

/-- info: 'BlindSpots.dense_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BlindSpots.dense_query

/-- info: 'Archive.possible_iff_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.possible_iff_compatible

/-- info: 'Archive.robust_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.robust_iff

/-- info: 'Archive.separates_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.separates_nine

/-- info: 'Archive.separation_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.separation_le_nine

/-- info: 'Archive.one_query_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.one_query_iff

/-- info: 'Archive.adaptive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.adaptive_iff

/-- info: 'Archive.margin_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.margin_separates

/-- info: 'Archive.best_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.best_spec

/-- info: 'Archive.close_models_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.close_models_iff

/-- info: 'Archive.solvable_iff_not_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.solvable_iff_not_cross

/-- info: 'Archive.one_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.one_query

/-- info: 'Archive.canSolve_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.canSolve_iff

/-- info: 'Archive.checkCross_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.checkCross_self_iff

/-- info: 'Archive.parity_adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.parity_adaptive

/-- info: 'Archive.parity_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Archive.parity_fixed

/-- info: 'AdaptiveInference.common_run' does not depend on any axioms -/
#guard_msgs in #print axioms AdaptiveInference.common_run
