import AdaptiveInference.Digits
import AdaptiveInference.BlindSpots.Game

/-!
# Codes on the sensor range

A code is a list of centres in `[0,D]` whose bands of radius `e` are pairwise disjoint. We
show that `b` centres fit when `2*e*(b-1) < D`, and then use them to read one base `b` digit
of a hidden index per query.

## Main results

* `make_code`: the code exists above the threshold.
* `digit_upper`: with `b` centres, `2*k+1` queries solve a game on `m ≤ b^k` hypotheses.
-/

namespace BlindSpots
open AdaptiveInference Game

/-- The recursive width is a product. -/
theorem width_mul (s : Rat) (n : Nat) : width s n = (n : Rat)*s := by
  induction n with
  | zero => rw [width]; grind
  | succ n ih => rw [width,ih]; grind

theorem room (n : Nat) (s D : Rat) (h : width s (n+1) < D) :
    ∃ t : Rat, s < t ∧ width t (n+1) ≤ D := by
  rw [width_mul] at h
  have nn : (0 : Rat) ≤ (n : Rat) := by
    clear h
    induction n <;> grind
  have pos : (0 : Rat) < ((n+1 : Nat) : Rat) := by grind
  refine ⟨D / ((n+1 : Nat) : Rat), ?_, ?_⟩
  · apply (Rat.lt_div_iff pos).2
    grind
  · rw [width_mul]
    have nz : ((n+1 : Nat) : Rat) ≠ 0 := by grind
    have eq : ((n+1 : Nat) : Rat) * (D / ((n+1 : Nat) : Rat)) = D := by grind
    grind

theorem mono_width {s : Rat} (hs : 0 ≤ s) {i j : Nat} (h : i ≤ j) :
    width s i ≤ width s j := by
  induction h with
  | refl => grind
  | step _ ih => rw [width]; grind

/-- `m` centres in `[0,D]` whose bands of radius `e` are pairwise disjoint. -/
structure Code (m : Nat) where
  e : Rat
  D : Rat
  nonneg : 0 ≤ e
  c : Nat → Rat
  bounded : ∀ i < m, 0 ≤ c i ∧ c i ≤ D
  spacing : ∀ i < m, ∀ j < m, i < j → c i + e + e < c j

/-- Range strictly above the threshold leaves room for `b` centres. -/
theorem make_code {b : Nat} (hb : 2 ≤ b) {e D : Rat} (he : 0 ≤ e)
    (h : 2*e*((b : Rat)-1) < D) : ∃ C : Code b, C.e = e ∧ C.D = D := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n+2 := ⟨b-2, by omega⟩
  obtain ⟨s, sep, cap⟩ := room n (e+e) D (by rw [width_mul]; grind)
  have hs : 0 ≤ s := by grind
  refine ⟨⟨e, D, he, width s, ?_, ?_⟩, rfl, rfl⟩
  · intro i hi
    have l := mono_width hs (Nat.zero_le i)
    rw [width] at l
    have u := mono_width hs (show i ≤ n+1 by omega)
    exact ⟨l, by grind⟩
  · intro i hi j hj ij
    have u := mono_width hs (show i+1 ≤ j by omega)
    rw [width] at u
    grind

/-- The queries of the construction: digit `t` of the index on one side, or a single pair. -/
inductive Site where
  | row (t : Nat)
  | col (t : Nat)
  | cell (i j : Nat)

variable {b : Nat} (C : Code b)

/-- The band of radius `e` around `v`. -/
def point (v : Rat) : Band :=
  ⟨v-C.e, v+C.e, by have := C.nonneg; grind⟩

/-- The band that contains every reply. -/
def wide (hb : 2 ≤ b) : Band :=
  ⟨-C.e, C.D+C.e, by have := C.nonneg; have := C.bounded 0 (by omega); grind⟩

theorem point_meet_wide (hb : 2 ≤ b) {i : Nat} (hi : i < b) :
    Meet (point C (C.c i)) (wide C hb) := by
  have := C.nonneg
  have := C.bounded i hi
  exact ⟨C.c i, by unfold Inside point wide; grind⟩

theorem point_disjoint {i j : Nat} (hi : i < b) (hj : j < b) (h : i ≠ j) :
    ¬ Meet (point C (C.c i)) (point C (C.c j)) := by
  rintro ⟨v, p, q⟩
  simp only [Inside, point] at p q
  by_cases lt : i < j
  · have := C.spacing i hi j hj lt; grind
  · have := C.spacing j hj i hi (by omega); grind

def left (hb : 2 ≤ b) : Site → Side
  | .row t, i => point C (C.c (i / b^t % b))
  | .col _, _ => wide C hb
  | .cell r _, i => if i = r then point C (C.c 1) else wide C hb

def right (hb : 2 ≤ b) : Site → Side
  | .row _, _ => wide C hb
  | .col t, j => point C (C.c (j / b^t % b))
  | .cell _ s, j => if j = s then point C (C.c 0) else wide C hb

/-- Only the cell `(i,j)` separates the pair `(i,j)`. -/
theorem eq_cell_of_not_meet (hb : 2 ≤ b) {i j : Nat} {q : Site}
    (h : ¬ Meet (left C hb q i) (right C hb q j)) : q = .cell i j := by
  have digit (n t : Nat) : n / b^t % b < b := Nat.mod_lt _ (by omega)
  cases q with
  | row t => exact (h (point_meet_wide C hb (digit i t))).elim
  | col t => exact (h (meet_symm (point_meet_wide C hb (digit j t)))).elim
  | cell r s =>
    simp only [left, right] at h
    split at h <;> split at h
    · subst_vars; rfl
    · exact (h (point_meet_wide C hb (by omega))).elim
    · exact (h (meet_symm (point_meet_wide C hb (by omega)))).elim
    · exact (h (meet_self _)).elim

/-- The index whose band contains the reply `v`, if there is one. -/
noncomputable def pick (v : Rat) : Nat := by
  classical
  exact if h : ∃ i < b, Inside v (point C (C.c i)) then h.choose else 0

theorem pick_eq {v : Rat} {i : Nat} (hi : i < b) (h : Inside v (point C (C.c i))) :
    pick C v = i := by
  classical
  have ex : ∃ j < b, Inside v (point C (C.c j)) := ⟨i, hi, h⟩
  unfold pick
  rw [dif_pos ex]
  exact Classical.byContradiction fun ne =>
    point_disjoint C ex.choose_spec.1 hi ne ⟨v, ex.choose_spec.2, h⟩

def Realizes (e D : Rat) (b : Band) :=
  ∃ c : Rat, 0 ≤ c ∧ c ≤ D ∧ b.lo ≤ c-e ∧ c+e ≤ b.hi

theorem toSensor {m : Nat} {e D : Rat} (f : Side) (ok : ∀ i < m, Realizes e D (f i)) :
    Sensor m f e D := by
  classical
  refine ⟨fun i => if hi : i < m then (ok i hi).choose else 0, ?_⟩
  intro i hi
  simp only [dif_pos hi]
  exact (ok i hi).choose_spec

theorem point_realizes {i : Nat} (hi : i < b) : Realizes C.e C.D (point C (C.c i)) := by
  obtain ⟨l, u⟩ := C.bounded i hi
  exact ⟨C.c i, l, u, by unfold point; grind⟩

theorem wide_realizes (hb : 2 ≤ b) : Realizes C.e C.D (wide C hb) := by
  have := C.bounded 0 (by omega)
  exact ⟨0, by unfold wide; grind⟩

/-- The game with digit queries on both sides and one cell for each opposite pair. -/
def digitGame (hb : 2 ≤ b) (m : Nat) : Game Site m C.e C.D where
  left := left C hb
  right := right C hb
  leftOK q := toSensor _ fun i _ => by
    cases q with
    | row t => exact point_realizes C (Nat.mod_lt _ (by omega))
    | col t => exact wide_realizes C hb
    | cell r s =>
      simp only [left]; split
      · exact point_realizes C (by omega)
      · exact wide_realizes C hb
  rightOK q := toSensor _ fun j _ => by
    cases q with
    | row t => exact wide_realizes C hb
    | col t => exact point_realizes C (Nat.mod_lt _ (by omega))
    | cell r s =>
      simp only [right]; split
      · exact point_realizes C (by omega)
      · exact wide_realizes C hb
  sparse q := by
    intro i _ j _ r _ s _ p q'
    exact Site.cell.inj ((eq_cell_of_not_meet C hb p).symm.trans (eq_cell_of_not_meet C hb q'))

/-- Read `k` digits on each side and then query the cell they name. All digit queries can be sent
at once, so this uses two rounds. -/
noncomputable def digitStrategy (k : Nat) : Strategy Site :=
  readDigits b (pick C) .row k fun r => readDigits b (pick C) .col k fun s =>
    .ask (.cell r s) fun y => .stop (decide (y ≤ C.c 0 + C.e))

theorem digitStrategy_within (k : Nat) : Within (digitStrategy C k) (2*k+1) := by
  have h := readDigits_within (b := b) (read := pick C) (q := Site.row) (n := 1+k) k
    (next := fun r => readDigits b (pick C) .col k fun s =>
      .ask (.cell r s) fun y => .stop (decide (y ≤ C.c 0 + C.e)))
    fun r => readDigits_within k fun s => .node fun y => .leaf _ _
  exact h.mono (by omega)

theorem digitStrategy_solves (hb : 2 ≤ b) {m k : Nat} (hm : m ≤ b^k) :
    (digitGame C hb m).Solves (digitStrategy C k) := by
  have digit (n t : Nat) : n / b^t % b < b := Nat.mod_lt _ (by omega)
  constructor
  · intro i hi c r
    obtain ⟨s, r⟩ := run_readDigits_any k
      (run_readDigits (i := i) (fun t v hv => pick_eq C (digit i t) hv) k r)
    rw [Nat.mod_eq_of_lt (by omega)] at r
    cases r with
    | @step _ y _ _ hy r =>
      cases r
      simp only [leftReply, digitGame, left, if_true, Inside, point] at hy
      have := C.spacing 0 (by omega) 1 (by omega) (by omega)
      simp only [decide_eq_false_iff_not]
      grind
  · intro j hj c r
    obtain ⟨a, r⟩ := run_readDigits_any k r
    have r := run_readDigits (i := j) (fun t v hv => pick_eq C (digit j t) hv) k r
    rw [Nat.mod_eq_of_lt (by omega)] at r
    cases r with
    | @step _ y _ _ hy r =>
      cases r
      simp only [rightReply, digitGame, right, if_true, Inside, point] at hy
      simp only [decide_eq_true_eq]
      exact hy.2

/-- If `b` disjoint bands fit into the range, then some sparse game with `m ≤ b^k` hypotheses per
side is solvable in `2*k+1` queries. -/
theorem digit_upper {b m k : Nat} (hb : 2 ≤ b) (hm : m ≤ b^k) {e D : Rat} (he : 0 ≤ e)
    (h : 2*e*((b : Rat)-1) < D) : ∃ G : Game Site m e D, G.SolvableIn (2*k+1) := by
  obtain ⟨C, rfl, rfl⟩ := make_code hb he h
  exact ⟨digitGame C hb m, digitStrategy C k, digitStrategy_within C k,
    digitStrategy_solves C hb hm⟩

end BlindSpots
