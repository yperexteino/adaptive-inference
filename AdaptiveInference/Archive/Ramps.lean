import AdaptiveInference.Archive.NoiseLimit

/-!
# Parity of a hidden threshold

One of `n` ramps is hidden and the question is whether its index is odd. Binary search needs
`log₂ n` queries. A fixed list needs `n - 1`, wherever its queries are placed.
-/

namespace Archive
open AdaptiveInference

/-- Grid point `4*n`. -/
def grid : Nat → Rat
  | 0 => 0
  | n+1 => grid n + 4

/-- Zero up to `grid i`, then slope one up to 4. -/
def ramp (i : Nat) (x : Rat) : Rat :=
  if x ≤ grid i then 0 else if grid i + 4 ≤ x then 4 else x - grid i

/-- The question: is `i` odd? -/
def label (i : Nat) : Bool := decide (i % 2 = 1)

/-- `P` finds the parity of every ramp below `n` at error 1. -/
def Works (n : Nat) (P : Plan) :=
  ∀ i < n, ∀ b, Returns (ramp i) 1 P b → b = label i

/-- Binary search on the grid. -/
def search : Nat → Nat → Plan
  | 0, a => .stop (label a)
  | k+1, a =>
    let m := a + 2^k
    .ask (grid m) (fun y => if 2 < y then search k a else search k m)

/-- The adversary's reply for ramp `i`. -/
def reply (i : Nat) (t : Rat) : Rat := if t ≤ grid i + 2 then 1 else 3

/-- Reply lists allowed for ramp `i`. -/
def Reports (i : Nat) : List Rat → List Rat → Prop
  | [], [] => True
  | t::ts, y::ys => gap (ramp i t) y ≤ 1 ∧ Reports i ts ys
  | _, _ => False

/-- One decoder finds the parity from a fixed query list. -/
def Batch (n : Nat) (ts : List Rat) :=
  ∃ decode : List Rat → Bool, ∀ i < n, ∀ ys, Reports i ts ys → decode ys = label i

theorem grid_mono {i j : Nat} (h : i ≤ j) : grid i ≤ grid j := by
  induction h with
  | refl => grind
  | step _ ih => rw [grid]; grind

theorem ramp_valid (i : Nat) : Lip (ramp i) ∧ ramp i 0 = 0 := by
  have a := grid_mono (Nat.zero_le i)
  rw [grid] at a
  constructor
  · intro x y
    unfold ramp gap
    repeat' split
    all_goals grind
  · simp [ramp,a]

theorem reply_ok (i : Nat) (t : Rat) : gap (ramp i t) (reply i t) ≤ 1 := by
  unfold ramp reply
  repeat' split
  all_goals unfold gap; split <;> grind

theorem search_depth (k a : Nat) : Within (search k a) k := by
  induction k generalizing a with
  | zero => exact .leaf _ _
  | succ k ih =>
    simp only [search]
    apply Within.node
    intro y; split <;> apply ih

theorem search_ok (k a i : Nat) (lo : a ≤ i) (hi : i < a + 2^k) (b : Bool)
    (h : Returns (ramp i) 1 (search k a) b) : b = label i := by
  induction k generalizing a with
  | zero =>
    simp only [Nat.pow_zero] at hi
    have eq : a = i := by omega
    subst a
    cases h; rfl
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    simp only [search] at h
    cases h with
    | @step _ y _ _ herr tail =>
      by_cases l : i < a + 2^k
      · have e := grid_mono (show i+1 ≤ a + 2^k by omega)
        rw [grid] at e
        have v : ramp i (grid (a + 2^k)) = 4 := by unfold ramp; split <;> grind
        rw [v] at herr
        have z : 2 < y := by unfold gap at herr; split at herr <;> grind
        simp only [if_pos z] at tail
        exact ih a lo l tail
      · have e := grid_mono (show a + 2^k ≤ i by omega)
        have v : ramp i (grid (a + 2^k)) = 0 := by simp [ramp,e]
        rw [v] at herr
        have z : ¬ 2 < y := by unfold gap at herr; split at herr <;> grind
        simp only [if_neg z] at tail
        exact ih (a + 2^k) (by omega) (by omega) tail

theorem adaptive_upper (k : Nat) : Works (2^k) (search k 0) ∧ Within (search k 0) k := by
  exact ⟨fun i hi b h => search_ok k 0 i (by omega) (by simpa using hi) b h,search_depth _ _⟩

def Cuts (i : Nat) (t : Rat) := reply i t ≠ reply (i+1) t

/-- A query distinguishes at most one adjacent pair of ramps. -/
theorem disjoint_cuts {i j : Nat} (h : i < j) (t : Rat) (a : Cuts i t) (b : Cuts j t) :
    False := by
  have x := grid_mono (show i+1 ≤ j by omega)
  have y := grid_mono (Nat.le_succ i)
  have z := grid_mono (Nat.le_succ j)
  unfold Cuts reply at a b
  split at a <;> split at a <;> split at b <;> split at b <;> grind

theorem count_cuts (n : Nat) (ts : List Rat) (h : ∀ i < n, ∃ t ∈ ts, Cuts i t) :
    n ≤ ts.length := by
  induction n generalizing ts with
  | zero => omega
  | succ n ih =>
    obtain ⟨t,ht,c⟩ := h n (by omega)
    have bound := ih (ts.erase t) (by
      intro i hi
      obtain ⟨s,hs,d⟩ := h i (by omega)
      have ne : s ≠ t := by intro e; subst s; exact disjoint_cuts hi t d c
      exact ⟨s,(List.mem_erase_of_ne ne).2 hs,d⟩)
    rw [List.length_erase, if_pos ht] at bound
    have pos : 0 < ts.length := List.length_pos_of_mem ht
    omega

theorem alternate (i : Nat) : label i ≠ label (i+1) := by
  unfold label
  by_cases h : i%2 = 1
  · simp [h, show (i+1)%2 ≠ 1 by omega]
  · simp [h, show (i+1)%2 = 1 by omega]

theorem force_cut (i : Nat) (ts : List Rat)
    (h : (∀ t ∈ ts, reply i t = reply (i+1) t) → False) :
    ∃ t ∈ ts, Cuts i t := by
  apply Classical.byContradiction
  intro no
  exact h (fun t ht => Classical.byContradiction (fun ne => no ⟨t,ht,ne⟩))

/-- A fixed list for `n` ramps has at least `n - 1` queries, at any rational inputs. -/
theorem batch_lower (n : Nat) (ts : List Rat) (h : Batch n ts) :
    n ≤ ts.length + 1 := by
  obtain ⟨decode,ok⟩ := h
  have witness (i : Nat) (xs : List Rat) : Reports i xs (xs.map (reply i)) := by
    induction xs with
    | nil => trivial
    | cons t ts ih => exact ⟨reply_ok i t,ih⟩
  suffices n-1 ≤ ts.length by omega
  apply count_cuts
  intro i hi
  apply force_cut
  intro same
  have x := ok i (by omega) _ (witness i ts)
  have y := ok (i+1) (by omega) _ (witness (i+1) ts)
  rw [List.map_congr_left same] at x
  exact alternate i (x.symm.trans y)

def sites : Nat → Nat → List Rat
  | 0, _ => []
  | n+1, a => grid (a+1) :: sites n (a+1)

def readout (a : Nat) : List Rat → Bool
  | [] => label a
  | y::ys => if 2 < y then label a else readout (a+1) ys

theorem batch_upper (n : Nat) : Batch (n+1) (sites n 0) ∧ (sites n 0).length = n := by
  have ok (k a i : Nat) (lo : a ≤ i) (hi : i ≤ a+k) (ys : List Rat)
      (h : Reports i (sites k a) ys) : readout a ys = label i := by
    induction k generalizing a ys with
    | zero =>
      have eq : a = i := by omega
      subst a
      cases ys with
      | nil => rfl
      | cons => contradiction
    | succ k ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        simp only [sites, Reports] at h
        obtain ⟨err,rest⟩ := h
        rw [readout]
        by_cases eq : a = i
        · subst a
          have v : ramp i (grid (i+1)) = 4 := by rw [grid]; unfold ramp; split <;> grind
          rw [v] at err
          rw [if_pos (show 2 < y by unfold gap at err; split at err <;> grind)]
        · have v := grid_mono (show a+1 ≤ i by omega)
          rw [show ramp i (grid (a+1)) = 0 by simp [ramp,v]] at err
          rw [if_neg (show ¬ 2 < y by unfold gap at err; split at err <;> grind)]
          exact ih (a+1) (by omega) (by omega) ys rest
  have len (k a : Nat) : (sites k a).length = k := by
    induction k generalizing a <;> simp_all [sites]
  exact ⟨⟨readout 0,fun i hi ys h => ok n 0 i (by omega) (by omega) ys h⟩,len _ _⟩

/-- The answer when every reply is the canonical one. Only the replies 1 and 3 occur, so this
follows finitely many of the infinitely many branches. -/
def transcript (i : Nat) : Plan → Bool
  | .stop b => b
  | .ask t f => transcript i (f (reply i t))

theorem follows (i : Nat) (P : Plan) : Returns (ramp i) 1 P (transcript i P) := by
  induction P with
  | stop b => exact .done b
  | ask t f ih => exact .step (reply_ok i t) (ih _)

/-- A tree of depth `k` probes at most `2^k - 1` places under canonical replies. -/
theorem flatten {P : Plan} {k : Nat} (h : Within P k) :
    ∃ ts : List Rat, ts.length + 1 ≤ 2^k ∧
      ∀ i j, (∀ t ∈ ts, reply i t = reply j t) → transcript i P = transcript j P := by
  induction h with
  | leaf b k =>
    exact ⟨[],Nat.two_pow_pos k,fun _ _ _ => rfl⟩
  | @node t f k _ ih =>
    obtain ⟨l,a,hl⟩ := ih 1
    obtain ⟨r,b,hr⟩ := ih 3
    refine ⟨t::(l++r), ?_, ?_⟩
    · rw [List.length_cons,List.length_append,Nat.pow_succ]; omega
    intro i j same
    have z := same t (by simp)
    rw [transcript,transcript,z]
    have cases' : reply j t = 1 ∨ reply j t = 3 := by unfold reply; split <;> simp
    rcases cases' with eq|eq
    · rw [eq]; exact hl i j (fun u hu => same u (by simp [hu]))
    · rw [eq]; exact hr i j (fun u hu => same u (by simp [hu]))

/-- A strategy of depth `k` handles at most `2^k` ramps. -/
theorem adaptive_lower (n k : Nat) (P : Plan) (h : Works n P) (d : Within P k) :
    n ≤ 2^k := by
  obtain ⟨ts,bound,same⟩ := flatten d
  have c : n-1 ≤ ts.length := by
    apply count_cuts
    intro i hi
    apply force_cut
    intro s
    have x := h i (by omega) _ (follows i P)
    have y := h (i+1) (by omega) _ (follows (i+1) P)
    exact alternate i (x.symm.trans ((same i (i+1) s).trans y))
  omega

end Archive
