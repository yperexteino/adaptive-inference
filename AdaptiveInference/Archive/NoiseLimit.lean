import AdaptiveInference.Strategy
import AdaptiveInference.Archive.FaultyRow

/-!
# Adaptive strategies for the example with a faulty row

One reading works exactly when `2*e < 9` (`one_query_iff`). Above that error, any number of
adaptive readings fails as well.
-/

namespace Archive
open AdaptiveInference

/-- A strategy here queries rational inputs. In the example with a faulty row the answer `false`
means that A and C are sound, and `true` that B and C are. -/
abbrev Plan := Strategy Rat

/-- `Returns g e P b`: with replies within `e` of the fixed map `g`, some run of `P` ends in `b`.
The error may change from step to step, but `g` is fixed. -/
abbrev Returns (g : Rat → Rat) (e : Rat) : Plan → Bool → Prop :=
  Run fun t y => gap (g t) y ≤ e

/-- `P` names the sound explanation on every run and for every map that fits. -/
def Reliable (u e : Rat) (P : Plan) :=
  (∀ f, World rowA u f → ∀ b, Returns f e P b → b = false) ∧
  (∀ g, World rowB u g → ∀ b, Returns g e P b → b = true)

theorem total_run (g : Rat → Rat) (e : Rat) (he : 0 ≤ e) (P : Plan) :
    ∃ b, Returns g e P b := by
  have h : ∀ t, ∃ y, gap (g t) y ≤ e ∧ gap (g t) y ≤ e := by
    intro t
    refine ⟨g t, ?_, ?_⟩ <;> unfold gap <;> split <;> grind
  obtain ⟨b,a,_⟩ := common_run h P
  exact ⟨b,a⟩

def single : Plan := .ask 0 (fun y => .stop (if y+y < 15 then false else true))

theorem reliable_single (u e : Rat) (he : e+e < 9) : Reliable u e single := by
  constructor
  · intro f hf b r
    have bound := (hf.2.1 rowA (by simp)).2
    simp only [rowA] at bound
    unfold single at r
    cases r with
    | @step _ y _ _ herr tail =>
      cases tail
      unfold gap at herr
      split at herr <;> split <;> grind
  · intro g hg b r
    have a := (hg.2.1 rowB (by simp)).1
    simp only [rowB] at a
    have d := hg.1 1 0
    unfold gap at d
    unfold single at r
    cases r with
    | @step _ y _ _ herr tail =>
      cases tail
      unfold gap at herr
      split at d <;> split at herr <;> split <;> grind

/-- A reliable strategy that always answers exists exactly when `2*e < 9`, however many queries it
may ask. -/
theorem adaptive_iff (u e : Rat) (hu : 8 ≤ u) (he : 0 ≤ e) :
    (∃ P, Reliable u e P ∧ ∀ g, ∃ b, Returns g e P b) ↔ e+e < 9 := by
  constructor
  · rintro ⟨P, hP, _⟩
    apply Classical.byContradiction
    intro h
    have overlap : ∀ t, ∃ y, gap (tent 4 t) y ≤ e ∧ gap (tent 13 t) y ≤ e := by
      intro t
      have bound : tent 13 t - tent 4 t ≤ 9 ∧ tent 4 t ≤ tent 13 t := by
        unfold tent join
        split <;> split <;> grind
      refine ⟨tent 4 t + e, ?_, ?_⟩ <;> unfold gap <;> split <;> grind
    obtain ⟨v,a,b⟩ := common_run overlap P
    have x := hP.1 _ (left_world u hu) v a
    have y := hP.2 _ (right_world u hu) v b
    exact Bool.false_ne_true (x.symm.trans y)
  · intro h
    exact ⟨single, reliable_single u e h, fun g => total_run g e he single⟩

end Archive
