import Std

/-!
# Fixed points from a record with one faulty row

An unknown map `F` satisfies `|F x - F y| ≤ |x - y| / 2`. All values are doubled, so that
`g = 2F` is Lipschitz with constant 1 and a fixed point of `F` solves `g p = 2p`. A row bounds `g` at one
input. `possible_iff_compatible` says exactly which fixed points a set of rows allows. The
rest of the file works through a record of three rows in which one may be wrong.
-/

namespace Archive

/-- The record says `lo ≤ g x ≤ hi`. -/
structure Row where
  x : Rat
  lo : Rat
  hi : Rat

/-- The distance `|a - b|`. -/
def gap (a b : Rat) := if a ≤ b then b-a else a-b
/-- The larger of `a` and `b`. -/
def join (a b : Rat) := if a ≤ b then b else a

/-- `g` is Lipschitz with constant 1. -/
def Lip (g : Rat → Rat) := ∀ x y, g x - g y ≤ gap x y
/-- `g` satisfies every row. -/
def Fits (rs : List Row) (g : Rat → Rat) :=
  ∀ r ∈ rs, r.lo ≤ g r.x ∧ g r.x ≤ r.hi

/-- No two rows contradict the Lipschitz bound. -/
def Compatible (rs : List Row) :=
  ∀ r ∈ rs, ∀ s ∈ rs, r.lo - s.hi ≤ gap r.x s.x

/-- The row that makes `p` a fixed point. -/
def anchor (p : Rat) : Row := ⟨p,p+p,p+p⟩
/-- Some map fits the rows and has fixed point `p`. -/
def Possible (rs : List Row) (p : Rat) :=
  ∃ g, Lip g ∧ Fits rs g ∧ g p = p+p

/-- The maximum of the lower cones of all rows. This is the witness map. -/
def roof (p : Rat) : List Row → Rat → Rat
  | [], t => p+p - gap p t
  | r::rs, t => join (r.lo - gap r.x t) (roof p rs t)

theorem triangle (a b c : Rat) : gap a c - gap a b ≤ gap b c := by
  unfold gap
  split <;> split <;> split <;> grind

theorem join_bound (a b c d e : Rat) (h : a-c ≤ e) (k : b-d ≤ e) :
    join a b - join c d ≤ e := by
  unfold join
  split <;> split <;> grind

theorem continuous_bound (p : Rat) (rs : List Row) : Lip (roof p rs) := by
  induction rs with
  | nil =>
    intro x y
    simp only [roof]
    have := triangle p x y
    grind
  | cons r rs ih =>
    intro x y
    simp only [roof]
    apply join_bound _ _ _ _ _ _ (ih x y)
    have := triangle r.x x y
    grind

theorem lower (p t : Rat) (rs : List Row) (s : Row) (hs : s ∈ anchor p :: rs) :
    s.lo - gap s.x t ≤ roof p rs t := by
  induction rs with
  | nil => simp at hs; subst s; simp [anchor, roof]; grind
  | cons r rs ih =>
    simp only [List.mem_cons] at hs
    simp only [roof, join]
    by_cases eq : s = r
    · subst s; split <;> grind
    · have h := ih (by simp only [List.mem_cons]; grind)
      split <;> grind

theorem upper (p t u : Rat) (rs : List Row)
    (h : ∀ s ∈ anchor p :: rs, s.lo - u ≤ gap s.x t) : roof p rs t ≤ u := by
  induction rs with
  | nil =>
    have a := h (anchor p) (by simp)
    simp only [anchor] at a
    simp only [roof]
    grind
  | cons r rs ih =>
    have a := h r (by simp)
    have b := ih (by intro s hs; apply h; simp only [List.mem_cons] at *; grind)
    simp only [roof, join]
    split <;> grind

/-- `p` is possible exactly when its row is compatible with the record. The function is given
explicitly, so the proof does not use completeness. -/
theorem possible_iff_compatible (rs : List Row) (p : Rat) :
    Possible rs p ↔ Compatible (anchor p :: rs) := by
  constructor
  · rintro ⟨g, hg, hf, hp⟩
    have all : Fits (anchor p :: rs) g := by
      intro r hr
      rcases List.mem_cons.mp hr with h | h
      · subst r; simp [anchor, hp]; grind
      · exact hf r h
    intro r hr s hs
    have a := (all r hr).1
    have b := (all s hs).2
    have c := hg r.x s.x
    grind
  · intro h
    have all : Fits (anchor p :: rs) (roof p rs) := by
      intro s hs
      constructor
      · have a := lower p s.x rs s hs
        have z : gap s.x s.x = 0 := by unfold gap; split <;> grind
        rw [z] at a
        grind
      · exact upper p s.x s.hi rs (fun r hr => h r hr s hs)
    refine ⟨roof p rs, continuous_bound p rs, fun r hr => all r (by simp [hr]), ?_⟩
    have a := all (anchor p) (by simp)
    simp only [anchor] at a
    grind

def rowA : Row := ⟨0,2,3⟩
def rowB : Row := ⟨1,13,15⟩
def rowC (u : Rat) : Row := ⟨6,0,u⟩

/-- `p` is a possible fixed point if at most one of the three rows is wrong. Keeping all three
implies keeping any pair, so pairs are enough. -/
def Robust (u p : Rat) :=
  Possible [rowA,rowB] p ∨ Possible [rowA,rowC u] p ∨ Possible [rowB,rowC u] p

theorem conflict (p : Rat) : ¬ Possible [rowA,rowB] p := by
  rw [possible_iff_compatible]
  intro h
  have bad := h rowB (by simp) rowA (by simp)
  revert bad
  unfold rowB rowA gap; split <;> grind

theorem leftBand (u p : Rat) (hu : 7 ≤ u) :
    Possible [rowA,rowC u] p ↔ 2 ≤ (p+p+p) ∧ p ≤ 3 := by
  rw [possible_iff_compatible]
  simp only [Compatible, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, anchor, rowA, rowC, gap, ite_self]
  constructor <;> intro h
  · have a := h.1.2.1
    have b := h.2.1.1
    clear h
    split at a <;> split at b <;> grind
  · repeat' first | apply And.intro | (split <;> grind) | grind

theorem rightBand (u p : Rat) (hu : 7 ≤ u) (hv : u ≤ 10) :
    Possible [rowB,rowC u] p ↔ 14 ≤ (p+p+p) ∧ (p+p+p) ≤ u+6 := by
  rw [possible_iff_compatible]
  simp only [Compatible, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, anchor, rowB, rowC, gap, ite_self]
  constructor <;> intro h
  · have a := h.1.2.2
    have b := h.2.1.1
    clear h
    split at a <;> split at b <;> grind
  · repeat' first | apply And.intro | (split <;> grind) | grind

/-- The possible fixed points form two separate intervals. The second appears at `u = 8`. -/
theorem robust_iff (u p : Rat) (hu : 7 ≤ u) (hv : u ≤ 10) :
    Robust u p ↔ (2 ≤ (p+p+p) ∧ p ≤ 3) ∨ (14 ≤ (p+p+p) ∧ (p+p+p) ≤ u+6) := by
  rw [Robust, leftBand u p hu, rightBand u p hu hv, or_iff_right (conflict p)]

def tent (h t : Rat) := join 0 (h - gap 1 t)

theorem tent_lip (h : Rat) : Lip (tent h) := by
  intro x y
  apply join_bound
  · unfold gap; split <;> grind
  · have := triangle 1 x y
    grind

def World (r : Row) (u : Rat) (g : Rat → Rat) :=
  Lip g ∧ Fits [r,rowC u] g ∧ ∃ p, g p = p+p

def Separates (u t m : Rat) :=
  ∀ f g, World rowA u f → World rowB u g → m ≤ g t - f t

/-- A reading anywhere in `[0,1]` separates the two explanations by at least 9. -/
theorem separates_nine (u t : Rat) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Separates u t 9 := by
  intro f g hf hg
  have a := (hf.2.1 rowA (by simp)).2
  have b := (hg.2.1 rowB (by simp)).1
  have c := hf.1 t 0
  have d := hg.1 1 t
  simp only [rowA,rowB] at a b
  unfold gap at c d
  split at c <;> split at d <;> grind

theorem left_world (u : Rat) (hu : 8 ≤ u) : World rowA u (tent 4) := by
  refine ⟨tent_lip _, ?_, 5/3, ?_⟩
  · simp only [Fits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, rowA, rowC, tent, join, gap]
    repeat' first | apply And.intro | (repeat' split) <;> grind
  · decide +kernel

theorem right_world (u : Rat) (hu : 8 ≤ u) : World rowB u (tent 13) := by
  refine ⟨tent_lip _, ?_, 14/3, ?_⟩
  · simp only [Fits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, rowB, rowC, tent, join, gap]
    repeat' first | apply And.intro | (repeat' split) <;> grind
  · decide +kernel

/-- No location guarantees more than 9. -/
theorem separation_le_nine (u t m : Rat) (hu : 8 ≤ u) (h : Separates u t m) : m ≤ 9 := by
  have a := h _ _ (left_world u hu) (right_world u hu)
  unfold tent join at a
  split at a <;> split at a <;> grind

/-- A new reading at `t`, with error at most `e` in doubled units, may fail to tell the two
explanations apart. -/
def Ambiguous (u t e : Rat) :=
  ∃ f g y, World rowA u f ∧ World rowB u g ∧ gap (f t) y ≤ e ∧ gap (g t) y ≤ e

/-- One reading can settle the question exactly when `2*e < 9`. -/
theorem one_query_iff (u e : Rat) (hu : 8 ≤ u) :
    (∃ t, ¬ Ambiguous u t e) ↔ e + e < 9 := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := h
    apply Classical.byContradiction
    intro he
    apply ht
    let a := tent 4 t
    let b := tent 13 t
    have h1 : b - a ≤ 9 ∧ a ≤ b := by
      unfold a b tent join
      split <;> split <;> grind
    refine ⟨tent 4, tent 13, a + e, left_world u hu, right_world u hu, ?_, ?_⟩
    · change gap a (a+e) ≤ e
      unfold gap; split <;> grind
    · change gap b (a+e) ≤ e
      unfold gap; split <;> grind
  · intro he
    refine ⟨0, ?_⟩
    rintro ⟨f,g,y,hf,hg,a,b⟩
    have d := separates_nine u 0 (by grind) (by grind) f g hf hg
    unfold gap at a b
    split at a <;> split at b <;> grind

end Archive
