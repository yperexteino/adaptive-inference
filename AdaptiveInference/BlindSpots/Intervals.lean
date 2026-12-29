import Std

/-!
# Intervals and packing

Facts about closed rational intervals ("bands"), and the packing bound they give. The key
step is `dichotomy`: under the exclusion property, all bands on one side are pairwise
disjoint. Disjoint bands of radius `e` need range, which `capacity` measures.

At the first query one opposite pair may be exceptional. It has index `(0,0)` here.
`Threshold.lean` proves that this loses no generality.
-/

namespace BlindSpots

/-- A nonempty closed interval with rational endpoints. -/
structure Band where
  lo : Rat
  hi : Rat
  ordered : lo ≤ hi

/-- `y` is a permitted reply for the band `b`. -/
def Inside (y : Rat) (b : Band) := b.lo ≤ y ∧ y ≤ b.hi
/-- Two bands share a reply. -/
def Meet (a b : Band) := ∃ y, Inside y a ∧ Inside y b
/-- The point of `b` nearest to `y`. -/
def clip (b : Band) (y : Rat) := if y < b.lo then b.lo else if b.hi < y then b.hi else y

/-- Clipping onto `b` stays inside every band that meets `b`. -/
theorem history_projection (b : Band) (y : Rat) :
    Inside (clip b y) b ∧ ∀ a, Meet a b → Inside y a → Inside (clip b y) a := by
  have := b.ordered
  constructor
  · unfold Inside clip; split <;> grind
  · rintro a ⟨z,ha,hb⟩ hy
    unfold Inside at *
    unfold clip; split <;> grind

/-- Pairwise intersecting bands on a line have a common point. -/
theorem helly (xs : List Band) (h : ∀ a ∈ xs, ∀ b ∈ xs, Meet a b) :
    ∃ y, ∀ a ∈ xs, Inside y a := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons r rs ih =>
    obtain ⟨y,hy⟩ := ih (by
      intro a ha b hb; exact h a (by simp [ha]) b (by simp [hb]))
    obtain ⟨e,k⟩ := history_projection r y
    refine ⟨clip r y,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with eq|mem
    · subst a; exact e
    · exact k a (h a (by simp [mem]) r (by simp)) (hy a mem)

/-- If two disjoint bands are both met by `x` and by `y`, then `x` meets `y`. -/
theorem bridge (a b x y : Band) (sep : ¬ Meet a b)
    (ax : Meet a x) (ay : Meet a y) (bx : Meet b x) (by' : Meet b y) : Meet x y := by
  obtain ⟨p,pa,px⟩ := ax
  obtain ⟨q,qa,qy⟩ := ay
  obtain ⟨s,sb,sx⟩ := bx
  obtain ⟨t,tb,ty⟩ := by'
  unfold Inside at *
  by_cases h : a.hi < b.lo
  · exact ⟨a.hi,by unfold Inside; grind⟩
  by_cases k : b.hi < a.lo
  · exact ⟨b.hi,by unfold Inside; grind⟩
  apply False.elim; apply sep
  by_cases l : a.lo ≤ b.lo
  · exact ⟨b.lo,by unfold Inside; grind⟩
  · exact ⟨a.lo,by unfold Inside; grind⟩

/-- The first `m` bands are pairwise disjoint. -/
def Disjoint (m : Nat) (f : Nat → Band) :=
  ∀ i < m, ∀ j < m, i ≠ j → ¬ Meet (f i) (f j)

-- Two overlapping intervals on one side cannot share a reply with the
-- common_of_three nonexceptional representatives on the other side.
def Excludes (m : Nat) (f g : Nat → Band) :=
  ∀ i < m, ∀ j < m, i ≠ j →
  ¬ ∃ y, Inside y (f i) ∧ Inside y (f j) ∧ Inside y (g 1) ∧
    Inside y (g 2) ∧ Inside y (g 3)

theorem meet_symm {a b : Band} (h : Meet a b) : Meet b a := by
  obtain ⟨y,p,q⟩ := h
  exact ⟨y,q,p⟩

theorem meet_self (a : Band) : Meet a a := by
  have := a.ordered
  exact ⟨a.lo,by unfold Inside; grind⟩

theorem force_side (m : Nat) (f g : Nat → Band) (ban : Excludes m f g)
    (cross : ∀ i < m, ∀ j ∈ [1,2,3], Meet (f i) (g j))
    (clique : ∀ i ∈ [1,2,3], ∀ j ∈ [1,2,3], Meet (g i) (g j)) :
    Disjoint m f := by
  intro i hi j hj ne pair
  have a := cross i hi
  have b := cross j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at a b clique
  have all : ∀ u ∈ [f i,f j,g 1,g 2,g 3], ∀ v ∈ [f i,f j,g 1,g 2,g 3], Meet u v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    repeat' first | apply And.intro | apply meet_self | assumption | exact meet_symm pair | (apply meet_symm; assumption) | grind [meet_symm]
  obtain ⟨y,h⟩ := helly _ all
  exact ban i hi j hj ne ⟨y,h _ (by simp),h _ (by simp),h _ (by simp),h _ (by simp),h _ (by simp)⟩

/-- One whole side is pairwise disjoint. -/
theorem dichotomy (m : Nat) (hm : 4 ≤ m) (f g : Nat → Band)
    (cross : ∀ i < m, ∀ j < m, i ≠ 0 ∨ j ≠ 0 → Meet (f i) (g j))
    (a : Excludes m f g) (b : Excludes m g f) :
    Disjoint m f ∨ Disjoint m g := by
  classical
  by_cases h : ∀ i ∈ [1,2,3], ∀ j ∈ [1,2,3], Meet (g i) (g j)
  · left
    apply force_side m f g a _ h
    intro i hi j hj
    simp at hj
    exact cross i hi j (by omega) (by omega)
  right
  apply force_side m g f b
  · intro i hi j hj
    simp at hj
    exact meet_symm (cross j (by omega) i hi (by omega))
  intro i hi j hj
  simp at hi hj
  apply Classical.byContradiction
  intro sep
  apply h
  intro x hx y hy
  simp at hx hy
  exact bridge _ _ _ _ sep (cross i (by omega) x (by omega) (by omega))
    (cross i (by omega) y (by omega) (by omega))
    (cross j (by omega) x (by omega) (by omega))
    (cross j (by omega) y (by omega) (by omega))

/-- `n` steps of the given size. See `width_mul` for the closed form. -/
def width (step : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => width step n + step

theorem smallest (n : Nat) (c : Nat → Rat) :
    ∃ k < n+1, ∀ i < n+1, c k ≤ c i := by
  induction n with
  | zero => exact ⟨0,by omega,by intro i hi; rw [show i = 0 by omega]; grind⟩
  | succ n ih =>
    obtain ⟨k,hk,p⟩ := ih
    by_cases h : c k ≤ c (n+1)
    · refine ⟨k,by omega,?_⟩
      intro i hi
      by_cases e : i = n+1
      · subst i; exact h
      · exact p i (by omega)
    · refine ⟨n+1,by omega,?_⟩
      intro i hi
      by_cases e : i = n+1
      · subst i; grind
      · have := p i (by omega); grind

/-- `n+2` points that are pairwise more than `step` apart span more than `n+1` steps. -/
theorem packing (n : Nat) (c : Nat → Rat) (step base top : Rat)
    (bounds : ∀ i < n+2, base ≤ c i ∧ c i ≤ top)
    (sep : ∀ i < n+2, ∀ j < n+2, i ≠ j → c i ≤ c j → c i + step < c j) :
    base + width step (n+1) < top := by
  induction n generalizing c base with
  | zero =>
    obtain ⟨a,b⟩ := bounds 0 (by omega)
    obtain ⟨d,e⟩ := bounds 1 (by omega)
    simp only [width]
    by_cases h : c 0 ≤ c 1
    · have := sep 0 (by omega) 1 (by omega) (by omega) h; grind
    · have := sep 1 (by omega) 0 (by omega) (by omega) (by grind); grind
  | succ n ih =>
    obtain ⟨k,hk,p⟩ := smallest (n+2) c
    let skip := fun i => if i = k then n+2 else i
    have good (i : Nat) (hi : i < n+2) : skip i < n+3 ∧ skip i ≠ k := by
      unfold skip; split <;> omega
    have sub : ∀ i < n+2, base + step ≤ c (skip i) ∧ c (skip i) ≤ top := by
      intro i hi
      obtain ⟨h,e⟩ := good i hi
      have lo := (bounds k hk).1
      have s := sep k hk _ h (Ne.symm e) (p _ h)
      exact ⟨by grind,(bounds _ h).2⟩
    have small := ih (fun i => c (skip i)) (base+step) sub (by
      intro i hi j hj ne
      apply sep _ (good i hi).1 _ (good j hj).1
      unfold skip; split <;> split <;> omega)
    rw [width]
    grind

/-- Each band contains the interval of radius `e` around some centre in `[0,D]`. -/
def Sensor (m : Nat) (f : Nat → Band) (e D : Rat) :=
  ∃ c : Nat → Rat, ∀ i < m, 0 ≤ c i ∧ c i ≤ D ∧
    (f i).lo ≤ c i - e ∧ c i + e ≤ (f i).hi

/-- Pairwise disjoint sensor bands need more than `2*e` of range per gap. -/
theorem capacity (n : Nat) (f : Nat → Band) (e D : Rat) (he : 0 ≤ e)
    (s : Sensor (n+2) f e D) (h : Disjoint (n+2) f) : width (e+e) (n+1) < D := by
  obtain ⟨c,b⟩ := s
  have a := packing n c (e+e) 0 D (fun i hi => ⟨(b i hi).1,(b i hi).2.1⟩) (by
    intro i hi j hj ne le
    obtain ⟨_,_,l,u⟩ := b i hi
    obtain ⟨_,_,l',u'⟩ := b j hj
    apply Classical.byContradiction
    intro no
    exact h i hi j hj ne ⟨c i+e,by unfold Inside; grind⟩)
  grind

theorem range_bound (k : Nat) (f g : Nat → Band) (e D : Rat) (he : 0 ≤ e)
    (sf : Sensor (k+4) f e D) (sg : Sensor (k+4) g e D)
    (cross : ∀ i < k+4, ∀ j < k+4, i ≠ 0 ∨ j ≠ 0 → Meet (f i) (g j))
    (a : Excludes (k+4) f g) (b : Excludes (k+4) g f) :
    width (e+e) (k+3) < D := by
  rcases dichotomy (k+4) (by omega) f g cross a b with h|h
  · exact capacity (k+2) f e D he sf h
  · exact capacity (k+2) g e D he sg h

end BlindSpots
