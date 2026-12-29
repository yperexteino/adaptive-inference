import AdaptiveInference.Strategy
import AdaptiveInference.BlindSpots.Routing

/-!
# The sensor game

Each side of a binary question has `m` hypotheses. A query returns one rational reply, and
each hypothesis allows the replies in a closed band. The sensor has a range `D` and an error
radius `e`. It is *sparse*: one query can rule out at most one pair of opposite hypotheses.

A solution is a strategy that answers correctly on every permitted run (`Game.Solves`). For
fixed schedules the corresponding notion is `Game.FixedSolves`, where a single decoder has to
read every permitted list of replies.

## Main results

* `Game.fixedSolves_iff`: a fixed schedule works iff it separates every opposite pair.
* `Game.Solves.fixed_cost`: a solvable sparse game has fixed cost `m*m`.
-/

namespace BlindSpots
open AdaptiveInference

universe u

/-- A sparse game with query type `Q` and `m` hypotheses on each side. -/
structure Game (Q : Type u) (m : Nat) (e D : Rat) where
  left : Q → Side
  right : Q → Side
  leftOK : ∀ q, Sensor m (left q) e D
  rightOK : ∀ q, Sensor m (right q) e D
  sparse : ∀ q, Sparse m (left q) (right q)

namespace Game

variable {Q : Type u} {m : Nat} {e D : Rat} (G : Game Q m e D)

/-- Replies permitted when hypothesis `i` on the left is true. -/
def leftReply (i : Nat) (q : Q) (y : Rat) : Prop := Inside y (G.left q i)

/-- Replies permitted when hypothesis `j` on the right is true. -/
def rightReply (j : Nat) (q : Q) (y : Rat) : Prop := Inside y (G.right q j)

/-- `T` names the correct side on every permitted run: `false` for left, `true` for right. -/
def Solves (T : Strategy Q) : Prop :=
  (∀ i < m, ∀ b, Run (G.leftReply i) T b → b = false) ∧
  (∀ j < m, ∀ b, Run (G.rightReply j) T b → b = true)

/-- Some adaptive strategy solves the game with at most `n` queries. -/
def SolvableIn (n : Nat) : Prop := ∃ T, Within T n ∧ G.Solves T

/-- A schedule fixed in advance solves the game if one decoder reads every permitted reply list
correctly. -/
def FixedSolves (qs : List Q) : Prop :=
  ∃ decode : List Rat → Bool,
    (∀ i < m, ∀ ys, Replies (G.leftReply i) qs ys → decode ys = false) ∧
    (∀ j < m, ∀ ys, Replies (G.rightReply j) qs ys → decode ys = true)

variable {G}

theorem Solves.splits {T : Strategy Q} (h : G.Solves T) {i j : Nat} (hi : i < m)
    (hj : j < m) : Splits (G.leftReply i) (G.rightReply j) T := by
  rintro ⟨b, l, r⟩
  exact Bool.false_ne_true ((h.1 i hi b l).symm.trans (h.2 j hj b r))

/-- A solvable game has, for each opposite pair, a query that separates it. -/
theorem Solves.separates {T : Strategy Q} (h : G.Solves T) {i j : Nat} (hi : i < m)
    (hj : j < m) : ∃ q, ¬ Meet (G.left q i) (G.right q j) := by
  apply Classical.byContradiction
  intro no
  exact h.splits hi hj (common_run
    (fun q => Classical.byContradiction fun e => no ⟨q, e⟩) T)

/-- If one query remains, it must separate every surviving pair. -/
theorem last_query {T : Strategy Q} (d : Q) (w : Within T 1) {i j : Nat}
    (h : Splits (G.leftReply i) (G.rightReply j) T) :
    ¬ Meet (G.left (T.query d) i) (G.right (T.query d) j) := by
  rintro ⟨y, a, b⟩
  exact not_splits_zero (w.after y) (h.after a b)

/-! ### Fixed schedules -/

theorem common_replies {ok₁ ok₂ : Q → Rat → Prop} (qs : List Q)
    (h : ∀ q ∈ qs, ∃ y, ok₁ q y ∧ ok₂ q y) :
    ∃ ys, Replies ok₁ qs ys ∧ Replies ok₂ qs ys := by
  induction qs with
  | nil => exact ⟨[], trivial, trivial⟩
  | cons q qs ih =>
    obtain ⟨y, a, b⟩ := h q (by simp)
    obtain ⟨ys, c, d⟩ := ih fun p hp => h p (by simp [hp])
    exact ⟨y::ys, ⟨a, c⟩, ⟨b, d⟩⟩

theorem meet_of_replies {ok₁ ok₂ : Q → Rat → Prop} (qs : List Q) (ys : List Rat)
    (a : Replies ok₁ qs ys) (b : Replies ok₂ qs ys) :
    ∀ q ∈ qs, ∃ y, ok₁ q y ∧ ok₂ q y := by
  induction qs generalizing ys with
  | nil => simp
  | cons q qs ih =>
    cases ys with
    | nil => exact a.elim
    | cons y ys =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨y, a.1, b.1⟩
      · exact ih ys a.2 b.2 p hp

/-- A fixed schedule works exactly when it separates every opposite pair somewhere. -/
theorem fixedSolves_iff (qs : List Q) :
    G.FixedSolves qs ↔ ∀ i < m, ∀ j < m, ∃ q ∈ qs, ¬ Meet (G.left q i) (G.right q j) := by
  classical
  constructor
  · rintro ⟨decode, l, r⟩ i hi j hj
    apply Classical.byContradiction
    intro no
    obtain ⟨ys, a, b⟩ := common_replies (ok₁ := G.leftReply i) (ok₂ := G.rightReply j) qs
      fun q hq => Classical.byContradiction fun e => no ⟨q, hq, e⟩
    exact Bool.false_ne_true ((l i hi ys a).symm.trans (r j hj ys b))
  · intro h
    refine ⟨fun ys => decide (∃ j < m, Replies (G.rightReply j) qs ys), ?_, ?_⟩
    · intro i hi ys a
      simp only [decide_eq_false_iff_not]
      rintro ⟨j, hj, b⟩
      obtain ⟨q, hq, no⟩ := h i hi j hj
      exact no (meet_of_replies qs ys a b q hq)
    · intro j hj ys b
      simpa using ⟨j, hj, b⟩

theorem distinct_witnesses (P : Nat → Q → Prop)
    (inj : ∀ a b q, P a q → P b q → a = b) (n : Nat) (qs : List Q)
    (h : ∀ k < n, ∃ q ∈ qs, P k q) : n ≤ qs.length := by
  classical
  induction n generalizing qs with
  | zero => omega
  | succ n ih =>
    obtain ⟨q, hq, p⟩ := h n (by omega)
    have sub := ih (qs.erase q) (by
      intro k hk
      obtain ⟨r, hr, s⟩ := h k (by omega)
      have ne : r ≠ q := by
        rintro rfl
        have := inj _ _ _ s p
        omega
      exact ⟨r, (List.mem_erase_of_ne ne).2 hr, s⟩)
    rw [List.length_erase, if_pos hq] at sub
    have := List.length_pos_of_mem hq
    omega

/-- Every solvable sparse game has fixed cost exactly `m * m`. This follows from sparsity alone
and does not depend on `e` or `D`. -/
theorem Solves.fixed_cost {T : Strategy Q} (h : G.Solves T) :
    (∃ qs, G.FixedSolves qs ∧ qs.length = m*m) ∧
    ∀ qs, G.FixedSolves qs → m*m ≤ qs.length := by
  classical
  constructor
  · have pos (k : Nat) (hk : k < m*m) : k/m < m ∧ k%m < m := by
      have : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      exact ⟨(Nat.div_lt_iff_lt_mul this).2 hk, Nat.mod_lt _ this⟩
    let choice := fun k : Fin (m*m) =>
      (h.separates (pos k k.2).1 (pos k k.2).2).choose
    refine ⟨List.ofFn choice, (fixedSolves_iff _).2 ?_, by simp⟩
    intro i hi j hj
    have lt : j + m*i < m*m := by
      have := Nat.mul_le_mul_left m (show i+1 ≤ m by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have hm : 0 < m := by omega
    have spec := (h.separates (pos _ lt).1 (pos _ lt).2).choose_spec
    refine ⟨choice ⟨_, lt⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
    have d : (j + m*i)/m = i := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hj, Nat.zero_add]
    have r : (j + m*i)%m = j := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have spec' : ¬ Meet (G.left (choice ⟨_, lt⟩) ((j + m*i)/m))
      (G.right (choice ⟨_, lt⟩) ((j + m*i)%m)) := spec
    rwa [d, r] at spec'
  · intro qs hq
    rw [fixedSolves_iff] at hq
    refine distinct_witnesses
      (fun k q => k < m*m ∧ ¬ Meet (G.left q (k/m)) (G.right q (k%m))) ?_ _ qs ?_
    · rintro a b q ⟨ha, p⟩ ⟨hb, r⟩
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
      obtain ⟨d, s⟩ := G.sparse q _ ((Nat.div_lt_iff_lt_mul hm).2 ha) _ (Nat.mod_lt a hm)
        _ ((Nat.div_lt_iff_lt_mul hm).2 hb) _ (Nat.mod_lt b hm) p r
      have x := Nat.mod_add_div a m
      rw [d, s, Nat.mod_add_div] at x
      exact x.symm
    · intro k hk
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      obtain ⟨q, hq, no⟩ := hq _ ((Nat.div_lt_iff_lt_mul hm).2 hk) _ (Nat.mod_lt k hm)
      exact ⟨q, hq, hk, no⟩

/-- Ask a fixed list in order, then decode. -/
def replay : List Q → (List Rat → Bool) → Strategy Q
  | [], decode => .stop (decode [])
  | q::qs, decode => .ask q fun y => replay qs fun ys => decode (y::ys)

theorem replay_within (qs : List Q) (decode) : Within (replay qs decode) qs.length := by
  induction qs generalizing decode with
  | nil => exact .leaf _ _
  | cons q qs ih => exact .node fun y => ih _

theorem replay_run {ok : Q → Rat → Prop} (qs : List Q) (decode) (b : Bool)
    (r : Run ok (replay qs decode) b) : ∃ ys, Replies ok qs ys ∧ decode ys = b := by
  induction qs generalizing decode with
  | nil => cases r; exact ⟨[], trivial, rfl⟩
  | cons q qs ih =>
    cases r with
    | @step _ y _ _ hy tail =>
      obtain ⟨ys, a, e⟩ := ih _ tail
      exact ⟨y::ys, ⟨hy, a⟩, e⟩

/-- A fixed schedule is a special case of a strategy. -/
theorem FixedSolves.solvableIn {qs : List Q} (h : G.FixedSolves qs) :
    G.SolvableIn qs.length := by
  obtain ⟨decode, l, r⟩ := h
  refine ⟨replay qs decode, replay_within qs decode, ?_, ?_⟩
  · intro i hi b run
    obtain ⟨ys, a, e⟩ := replay_run qs decode b run
    exact e.symm.trans (l i hi ys a)
  · intro j hj b run
    obtain ⟨ys, a, e⟩ := replay_run qs decode b run
    exact e.symm.trans (r j hj ys a)

end Game
end BlindSpots
