import AdaptiveInference.BlindSpots.Threshold

/-!
# The hypotheses of the range threshold

We look at what happens to `range_threshold` when the number of queries, the number of
hypotheses or the sparsity assumption is changed.

## Main results

* `solvable_iff`: with any number of queries allowed, the range needed falls to `2*e < D`.
* `small_threshold`: for `1 ≤ m ≤ 3` three queries need only `2*e < D`, so `4 ≤ m` is needed.
* `halving_upper`: below the threshold, about `2*log₂ m` queries still suffice.
* `dense_query`: without sparsity, one query is enough for every `m`.

## TODO

Find the least number of queries for a given range between `2*e` and `2*e*(m-1)`. We only know
that it is at least four and at most the bounds in `halving_upper` and `digit_upper`.
-/

namespace BlindSpots
open AdaptiveInference Game

/-! ### Any number of queries -/

/-- Up to `D = 2*e`, all bands share a point, so no query separates anything. -/
theorem meet_of_small_range {m : Nat} {x y : Side} {e D : Rat} (h : D ≤ 2*e)
    (sx : Sensor m x e D) (sy : Sensor m y e D) {i j : Nat} (hi : i < m) (hj : j < m) :
    Meet (x i) (y j) := by
  obtain ⟨c, hc⟩ := sx
  obtain ⟨d, hd⟩ := sy
  have a := hc i hi
  have b := hd j hj
  exact ⟨e, by unfold Inside; grind⟩

section Pairs
variable (m : Nat) {e D : Rat}

/-- The low band when `hit` holds, and otherwise the uninformative full band. -/
def lowBand (he : 0 ≤ e) (h : 2*e < D) (hit : Prop) [Decidable hit] : Band :=
  if hit then ⟨-e, e, by grind⟩ else ⟨-e, D+e, by grind⟩

/-- The high band when `hit` holds, and otherwise the uninformative full band. -/
def highBand (he : 0 ≤ e) (h : 2*e < D) (hit : Prop) [Decidable hit] : Band :=
  if hit then ⟨D-e, D+e, by grind⟩ else ⟨-e, D+e, by grind⟩

theorem pair_iff (he : 0 ≤ e) (h : 2*e < D) (p q : Prop) [Decidable p] [Decidable q] :
    ¬ Meet (lowBand he h p) (highBand he h q) ↔ p ∧ q := by
  unfold lowBand highBand Meet Inside
  constructor
  · intro no
    apply Classical.byContradiction
    intro bad
    apply no
    by_cases hp : p
    · have hq : ¬ q := fun hq => bad ⟨hp, hq⟩
      exact ⟨0, by simp only [hp, hq, if_true, if_false]; grind⟩
    · by_cases hq : q
      · exact ⟨D, by simp only [hp, hq, if_true, if_false]; grind⟩
      · exact ⟨0, by simp only [hp, hq, if_false]; grind⟩
  · rintro ⟨hp, hq⟩ ⟨y, a, b⟩
    simp only [hp, hq, if_true] at a b
    grind

/-- One query for each opposite pair and no digit queries. -/
def pairGame (he : 0 ≤ e) (h : 2*e < D) : Game (Nat × Nat) m e D where
  left q i := lowBand he h (i = q.1)
  right q j := highBand he h (j = q.2)
  leftOK q := toSensor _ fun i _ => ⟨0, by unfold lowBand; split <;> grind⟩
  rightOK q := toSensor _ fun j _ => ⟨D, by unfold highBand; split <;> grind⟩
  sparse q := by
    intro i _ j _ r _ s _ a b
    have a := (pair_iff he h _ _).1 a
    have b := (pair_iff he h _ _).1 b
    exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

end Pairs

/-- Some sparse game is solvable, in any number of queries, exactly when `2*e < D`. This holds for
every `m ≥ 1`. -/
theorem solvable_iff {m : Nat} (hm : 1 ≤ m) {e D : Rat} (he : 0 ≤ e) :
    (∃ (Q : Type) (G : Game Q m e D) (n : Nat), G.SolvableIn n) ↔ 2*e < D := by
  constructor
  · rintro ⟨Q, G, n, T, _, s⟩
    apply Classical.byContradiction
    intro small
    obtain ⟨q, no⟩ := s.separates (i := 0) (j := 0) hm hm
    exact no (meet_of_small_range (by grind) (G.leftOK q) (G.rightOK q) hm hm)
  · intro h
    refine ⟨_, pairGame m he h, _, FixedSolves.solvableIn
      (qs := (List.range m).flatMap fun i => (List.range m).map fun j => (i, j)) ?_⟩
    rw [fixedSolves_iff]
    intro i hi j hj
    refine ⟨(i, j), ?_, (pair_iff he h _ _).2 ⟨rfl, rfl⟩⟩
    simp [hi, hj]

/-- For `2*e < D ≤ 2*e*(m-1)` solvable games exist, and each one needs at least four queries. -/
theorem middle_regime {m : Nat} (hm : 4 ≤ m) {e D : Rat} (he : 0 ≤ e)
    (lo : 2*e < D) (hi : D ≤ 2*e*((m : Rat)-1)) :
    (∃ (Q : Type) (G : Game Q m e D) (n : Nat), G.SolvableIn n) ∧
    ∀ (Q : Type) (G : Game Q m e D) (n : Nat), G.SolvableIn n → 4 ≤ n := by
  refine ⟨(solvable_iff (by omega) he).2 lo, ?_⟩
  rintro Q G n ⟨T, w, s⟩
  apply Classical.byContradiction
  intro lt
  have := range_of_three hm he G ⟨T, w.mono (by omega), s⟩
  grind

/-! ### Up to three hypotheses per side

For `1 ≤ m ≤ 3` three queries already suffice at the floor `2*e < D`. The game below has range
`2*e + 6*s` with any `s > 0`. Its bands overlap in a zigzag instead of being disjoint,
so that each reply leaves at most two hypotheses on either side. -/

namespace Zigzag

inductive Query where
  | first
  | rowBit (t : Nat)
  | colBit (t : Nat)
  | zig (r r' c c' : Nat)
  | cell (r c : Nat)

/-- An error radius and a positive amount of slack. -/
structure Slack where
  e : Rat
  s : Rat
  he : 0 ≤ e
  hs : 0 < s

variable (p : Slack)

/-- The interval from `e + a` up to the top of the range, for `a ≤ 6*s`. -/
def from' (a : Rat) (h : a ≤ 6*p.s) : Band :=
  ⟨p.e + a, 3*p.e + 6*p.s, by have := p.he; grind⟩

def full : Band := ⟨-p.e, 3*p.e + 6*p.s, by have := p.he; have := p.hs; grind⟩
def low : Band := ⟨-p.e, p.e, by have := p.he; grind⟩
def lowPlus (a : Rat) (h : 0 ≤ a) : Band := ⟨-p.e, p.e + a, by have := p.he; grind⟩
def high : Band := from' p (6*p.s) (by grind)

def left : Query → Side
  | .first, i => if i = 0 then low p
      else if i = 1 then lowPlus p (6*p.s) (by have := p.hs; grind)
      else from' p (3*p.s) (by have := p.hs; grind)
  | .rowBit t, i => if i / 2^t % 2 = 0 then low p else high p
  | .colBit _, _ => full p
  | .zig r r' _ _, i => if i = r then low p
      else if i = r' then from' p (2*p.s) (by have := p.hs; grind) else full p
  | .cell r _, i => if i = r then low p else full p

def right : Query → Side
  | .first, j => if j = 2 then high p else lowPlus p (3*p.s) (by have := p.hs; grind)
  | .rowBit _, _ => full p
  | .colBit t, j => if j / 2^t % 2 = 0 then low p else high p
  | .zig _ _ c c', j => if j = c then lowPlus p (4*p.s) (by have := p.hs; grind)
      else if j = c' then high p else full p
  | .cell _ c, j => if j = c then high p else full p

theorem meet_iff (a b : Band) : Meet a b ↔ a.lo ≤ b.hi ∧ b.lo ≤ a.hi := by
  have := a.ordered
  have := b.ordered
  constructor
  · rintro ⟨y, h, k⟩
    unfold Inside at h k
    grind
  · intro h
    by_cases l : a.lo ≤ b.lo
    · exact ⟨b.lo, by unfold Inside; grind⟩
    · exact ⟨a.lo, by unfold Inside; grind⟩

theorem realizes_of {b : Band}
    (h : (b.lo ≤ -p.e ∧ p.e ≤ b.hi) ∨ (b.lo ≤ p.e + 6*p.s ∧ 3*p.e + 6*p.s ≤ b.hi)) :
    Realizes p.e (2*p.e + 6*p.s) b := by
  have := p.he
  have := p.hs
  rcases h with h | h
  · exact ⟨0, by grind⟩
  · exact ⟨2*p.e + 6*p.s, by grind⟩

theorem left_realizes (q : Query) (i : Nat) :
    Realizes p.e (2*p.e + 6*p.s) (left p q i) := by
  have := p.he
  have := p.hs
  apply realizes_of
  cases q <;> simp only [left] <;> repeat' split
  all_goals simp only [low, lowPlus, high, from', full]; grind

theorem right_realizes (q : Query) (j : Nat) :
    Realizes p.e (2*p.e + 6*p.s) (right p q j) := by
  have := p.he
  have := p.hs
  apply realizes_of
  cases q <;> simp only [right] <;> repeat' split
  all_goals simp only [low, high, lowPlus, from', full]; grind

/-- The only pair a query can separate. -/
def target : Query → Nat × Nat
  | .first | .rowBit _ | .colBit _ => (0, 2)
  | .zig r _ _ c' => (r, c')
  | .cell r c => (r, c)

theorem separates_target (q : Query) (i j : Nat)
    (h : ¬ Meet (left p q i) (right p q j)) : (i, j) = target q := by
  have := p.he
  have := p.hs
  rw [meet_iff] at h
  cases q <;> simp only [left, right] at h <;> simp only [target]
  all_goals
    repeat' split at h
    all_goals first
      | (subst_vars; rfl)
      | (exfalso; apply h; simp only [low, lowPlus, high, from', full]; grind)

def game (m : Nat) : Game Query m p.e (2*p.e + 6*p.s) where
  left := left p
  right := right p
  leftOK q := toSensor _ fun i _ => left_realizes p q i
  rightOK q := toSensor _ fun j _ => right_realizes p q j
  sparse q := by
    intro i _ j _ r _ s _ a b
    have := (separates_target p q i j a).trans (separates_target p q r s b).symm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- Decide between two rows and two columns with two queries. -/
def finish (r r' c c' : Nat) : Strategy Query :=
  .ask (.zig r r' c c') fun z =>
    .ask (if z ≤ p.e then .cell r c else if z < p.e + 6*p.s then .cell r' c else .cell r' c')
      fun y => .stop (decide (p.e < y))

/-- What to ask after the first reply. -/
def next (v : Rat) : Strategy Query :=
  if v < p.e + 3*p.s then finish p 0 1 0 1
  else if v < p.e + 6*p.s then finish p 1 2 0 1
  else finish p 1 2 2 0

def strategy : Strategy Query := .ask .first (next p)

theorem finish_within (r r' c c' : Nat) : Within (finish p r r' c c') 2 :=
  .node fun _ => .node fun _ => .leaf _ _

theorem strategy_within : Within (strategy p) 3 :=
  .node fun v => by
    unfold next
    split
    · exact finish_within ..
    · split <;> exact finish_within ..

theorem finish_left {r r' c c' i : Nat} (hi : i = r ∨ i = r') {b : Bool} {m : Nat}
    (h : Run ((game p m).leftReply i) (finish p r r' c c') b) : b = false := by
  have := p.he
  have := p.hs
  cases h with
  | @step _ z _ _ hz h => cases h with
    | @step _ y _ _ hy h =>
      cases h
      simp only [leftReply, game, left, Inside] at hz
      simp only [decide_eq_false_iff_not]
      simp only [leftReply, game] at hy
      repeat' split at hy
      all_goals
        simp only [left, Inside] at hy
        repeat' split at hy
        all_goals
          repeat' split at hz
          all_goals simp only [low, from', full] at hy hz; grind

theorem finish_right {r r' c c' j : Nat} (hj : j = c ∨ j = c') {b : Bool} {m : Nat}
    (h : Run ((game p m).rightReply j) (finish p r r' c c') b) : b = true := by
  have := p.he
  have := p.hs
  cases h with
  | @step _ z _ _ hz h => cases h with
    | @step _ y _ _ hy h =>
      cases h
      simp only [rightReply, game, right, Inside] at hz
      simp only [decide_eq_true_eq]
      simp only [rightReply, game] at hy
      repeat' split at hy
      all_goals
        simp only [right, Inside] at hy
        repeat' split at hy
        all_goals
          repeat' split at hz
          all_goals simp only [lowPlus, high, from', full] at hy hz; grind

theorem strategy_solves : (game p 3).Solves (strategy p) := by
  have := p.he
  have := p.hs
  constructor
  · intro i hi b h
    cases h with
    | @step _ v _ _ hv h =>
      simp only [leftReply, game, left, Inside] at hv
      unfold next at h
      repeat' split at h
      all_goals
        refine finish_left p ?_ h
        repeat' split at hv
        all_goals simp only [low, lowPlus, from'] at hv; grind
  · intro j hj b h
    cases h with
    | @step _ v _ _ hv h =>
      simp only [rightReply, game, right, Inside] at hv
      unfold next at h
      repeat' split at h
      all_goals
        refine finish_right p ?_ h
        repeat' split at hv
        all_goals simp only [lowPlus, high, from'] at hv; grind

end Zigzag

/-- The floor in terms of slack. -/
theorem Zigzag.exists_slack {e D : Rat} (he : 0 ≤ e) (h : 2*e < D) :
    ∃ p : Zigzag.Slack, p.e = e ∧ 2*p.e + 6*p.s = D :=
  ⟨⟨e, (D-2*e)/6, he, (Rat.lt_div_iff (by decide +kernel)).2 (by grind)⟩, rfl, by grind⟩

/-- With one, two or three hypotheses per side, a game solvable in three queries exists exactly when
`2*e < D`. For `m = 3` this is half of what the formula `2*e*(m-1)` would ask, so the hypothesis
`4 ≤ m` in `range_threshold` is needed. -/
theorem small_threshold {m : Nat} (h₁ : 1 ≤ m) (h₃ : m ≤ 3) {e D : Rat} (he : 0 ≤ e) :
    (∃ (Q : Type) (G : Game Q m e D), G.SolvableIn 3) ↔ 2*e < D := by
  constructor
  · rintro ⟨Q, G, h⟩
    exact (solvable_iff h₁ he).1 ⟨Q, G, 3, h⟩
  · intro h
    obtain ⟨p, rfl, rfl⟩ := Zigzag.exists_slack he h
    have s := Zigzag.strategy_solves p
    exact ⟨_, Zigzag.game p m, _, Zigzag.strategy_within p,
      fun i hi => s.1 i (by omega), fun j hj => s.2 j (by omega)⟩

/-- The formula `2*e*(m-1) < D` is wrong at `m = 3`: here `e = 1`, `D = 3`, and it asks for more
than `4`. -/
theorem formula_fails_at_three :
    (∃ (Q : Type) (G : Game Q 3 1 3), G.SolvableIn 3) ∧ ¬ (2*1*(((3 : Nat) : Rat)-1) < 3) :=
  ⟨(small_threshold (by decide) (by decide) (by decide +kernel)).2 (by decide +kernel),
    by decide +kernel⟩

/-! ### Logarithmic cost at the floor -/

namespace Zigzag

variable (p : Slack)

/-- Decode a bit. -/
def bit (v : Rat) : Nat := if v ≤ p.e then 0 else 1

/-- Read the low `k` bits of both indices. Two candidates remain on each side, and the zigzag
finishes in two queries. -/
def halving (k : Nat) : Strategy Query :=
  readDigits 2 (bit p) .rowBit k fun r => readDigits 2 (bit p) .colBit k fun c =>
    finish p r (r + 2^k) c (c + 2^k)

theorem halving_within (k : Nat) : Within (halving p k) (2*k+2) := by
  have h := readDigits_within (b := 2) (read := bit p) (q := Query.rowBit) (n := 2+k) k
    (next := fun r => readDigits 2 (bit p) .colBit k fun c => finish p r (r + 2^k) c (c + 2^k))
    fun r => readDigits_within k fun c => finish_within ..
  exact h.mono (by omega)

theorem bit_eq {n t : Nat} {v : Rat}
    (h : Inside v (if n / 2^t % 2 = 0 then low p else high p)) : bit p v = n / 2^t % 2 := by
  have := p.hs
  unfold bit
  split at h <;> simp only [Inside, low, high, from'] at h <;> split <;> first | omega | grind

theorem top_bit {n k : Nat} (h : n < 2^(k+1)) : n = n % 2^k ∨ n = n % 2^k + 2^k := by
  have pos := Nat.two_pow_pos k
  rw [Nat.pow_succ] at h
  by_cases lt : n < 2^k
  · left; rw [Nat.mod_eq_of_lt lt]
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem halving_solves {m k : Nat} (hm : m ≤ 2^(k+1)) :
    (game p m).Solves (halving p k) := by
  constructor
  · intro i hi b r
    obtain ⟨c, r⟩ := run_readDigits_any k
      (run_readDigits (i := i) (fun t v hv => bit_eq p hv) k r)
    exact finish_left p (top_bit (by omega)) r
  · intro j hj b r
    obtain ⟨a, r⟩ := run_readDigits_any k r
    exact finish_right p (top_bit (by omega))
      (run_readDigits (i := j) (fun t v hv => bit_eq p hv) k r)

end Zigzag

/-- Any range above `2*e` allows a sparse game with `m ≤ 2^(k+1)` hypotheses per side that is
solvable in `2*k+2` queries. By `Game.Solves.fixed_cost` its best fixed schedule still has `m*m`
queries. -/
theorem halving_upper {m k : Nat} (hm : m ≤ 2^(k+1)) {e D : Rat} (he : 0 ≤ e) (h : 2*e < D) :
    ∃ G : Game Zigzag.Query m e D, G.SolvableIn (2*k+2) := by
  obtain ⟨p, rfl, rfl⟩ := Zigzag.exists_slack he h
  exact ⟨Zigzag.game p m, _, Zigzag.halving_within p k, Zigzag.halving_solves p hm⟩

/-- For four hypotheses per side and `2*e < D ≤ 6*e` the least possible cost is four. -/
theorem four_hypotheses {e D : Rat} (he : 0 ≤ e) (lo : 2*e < D) (hi : D ≤ 6*e) :
    (∃ (Q : Type) (G : Game Q 4 e D), G.SolvableIn 4) ∧
    ∀ (Q : Type) (G : Game Q 4 e D) (n : Nat), G.SolvableIn n → 4 ≤ n :=
  ⟨⟨_, halving_upper (k := 1) (by decide) he lo⟩,
    (middle_regime (by decide) he lo (by grind)).2⟩

/-! ### Without sparsity -/

/-- Give every left hypothesis the low band and every right hypothesis the high band. One query
then answers correctly for every number of hypotheses. -/
theorem dense_query {e D : Rat} (he : 0 ≤ e) (h : 2*e < D) :
    ∃ x y : Side, (∀ m, Sensor m x e D ∧ Sensor m y e D) ∧
      ∃ T : Strategy Unit, Within T 1 ∧
        (∀ i b, Run (fun _ v => Inside v (x i)) T b → b = false) ∧
        (∀ j b, Run (fun _ v => Inside v (y j)) T b → b = true) := by
  refine ⟨fun _ => ⟨-e, e, by grind⟩, fun _ => ⟨D-e, D+e, by grind⟩, fun m => ⟨?_, ?_⟩,
    .ask () (fun v => .stop (decide (e < v))), .node fun _ => .leaf _ _, ?_, ?_⟩
  · exact ⟨fun _ => 0, fun i _ => by grind⟩
  · exact ⟨fun _ => D, fun i _ => by grind⟩
  · intro i b r
    cases r with
    | step hv r => cases r; simp only [Inside] at hv; simp only [decide_eq_false_iff_not]; grind
  · intro j b r
    cases r with
    | step hv r => cases r; simp only [Inside] at hv; simp only [decide_eq_true_eq]; grind

end BlindSpots
