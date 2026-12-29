import AdaptiveInference.Archive.FaultyRow

/-!
# Choosing where to measure

A score for a proposed measurement, and the best choice from a finite list.
-/

namespace Archive

/-- An input and the error of a reading taken there. -/
structure Site where
  x : Rat
  err : Rat
  deriving Repr

/-- How far apart the replies under rows `a` and `b` must be at `s`. The rows belong to different
explanations. -/
def margin (a b : Row) (s : Site) :=
  (b.lo - gap b.x s.x - s.err) - (a.hi + gap a.x s.x + s.err)

/-- The reply `y` at `s` is consistent with row `r`. -/
def Observed (r : Row) (s : Site) (y : Rat) :=
  ∃ g, Lip g ∧ r.lo ≤ g r.x ∧ g r.x ≤ r.hi ∧ gap (g s.x) y ≤ s.err

/-- A positive margin means that no reply fits both explanations. -/
theorem margin_separates (a b : Row) (s : Site) (h : 0 < margin a b s) (y : Rat) :
    ¬ (Observed a s y ∧ Observed b s y) := by
  rintro ⟨⟨f,hf,_,ha,ea⟩,⟨g,hg,hb,_,eb⟩⟩
  have x := hf s.x a.x
  have z := hg b.x s.x
  have eq : gap s.x a.x = gap a.x s.x := by unfold gap; split <;> split <;> grind
  rw [eq] at x
  unfold margin at h
  unfold gap at ea eb
  split at ea <;> split at eb <;> grind

/-- The first site or a listed one, whichever has the largest margin. -/
def best (a b : Row) (first : Site) : List Site → Site
  | [] => first
  | t :: ts =>
    let other := best a b first ts
    if margin a b other ≤ margin a b t then t else other

/-- `best` picks a listed site, and no listed site has a larger margin. -/
theorem best_spec (a b : Row) (first : Site) (ts : List Site) :
    best a b first ts ∈ first :: ts ∧
    ∀ t ∈ first :: ts, margin a b t ≤ margin a b (best a b first ts) := by
  induction ts with
  | nil => simp [best]; grind
  | cons t ts ih =>
    have old := ih.1
    have bound := ih.2 (best a b first ts) old
    simp only [best, List.mem_cons]
    simp only [List.mem_cons] at old
    split
    · constructor
      · grind
      · intro s hs
        by_cases h : s = t
        · subst s; grind
        · have e := ih.2 s (by simp only [List.mem_cons]; grind)
          grind
    · constructor
      · grind
      · intro s hs
        by_cases h : s = t
        · subst s; grind
        · exact ih.2 s (by simp only [List.mem_cons]; grind)

end Archive
