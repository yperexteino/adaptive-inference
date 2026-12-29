import AdaptiveInference.BlindSpots.Codes

/-!
# The range threshold

How much sensor range does it take to solve a sparse game in three queries? For `4 ≤ m` the
answer is `2*e*(m-1) < D`, and the inequality is strict.
-/

namespace BlindSpots
open AdaptiveInference Game

universe u

variable {Q : Type u} {m : Nat} {e D : Rat}

/-! ### Relabeling

The interval argument allows one exceptional pair at the first query and expects it at index
`(0,0)`. Swapping two labels on each side brings any pair there. -/

/-- Exchange the labels `0` and `a`. -/
def swap (a i : Nat) : Nat := if i = 0 then a else if i = a then 0 else i

theorem swap_lt {a i : Nat} (ha : a < m) (hi : i < m) : swap a i < m := by
  unfold swap; split <;> (try split) <;> omega

theorem swap_inj {a i j : Nat} (h : swap a i = swap a j) : i = j := by
  unfold swap at h; split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

theorem swap_zero {a i : Nat} (h : swap a i = a) : i = 0 := by
  unfold swap at h; split at h <;> (try split at h) <;> omega

theorem Sensor.swap {x : Side} (h : Sensor m x e D) {a : Nat} (ha : a < m) :
    Sensor m (fun i => x (swap a i)) e D := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun i => c (BlindSpots.swap a i), fun i hi => hc _ (swap_lt ha hi)⟩

theorem Sparse.swap {x y : Side} (h : Sparse m x y) {a b : Nat} (ha : a < m) (hb : b < m) :
    Sparse m (fun i => x (swap a i)) (fun j => y (swap b j)) := by
  intro i hi j hj r hr s hs p q
  obtain ⟨u, v⟩ := h _ (swap_lt ha hi) _ (swap_lt hb hj) _ (swap_lt ha hr) _ (swap_lt hb hs) p q
  exact ⟨swap_inj u, swap_inj v⟩

/-! ### Necessity -/

theorem survivors {G : Game Q m e D} {T : Strategy Q} (d : Q) (w : Within T 3)
    (s : G.Solves T) (v z : Rat) {i j : Nat} (hi : i < m) (hj : j < m)
    (a : Inside v (G.left (T.query d) i)) (b : Inside v (G.right (T.query d) j))
    (a' : Inside z (G.left ((T.after v).query d) i))
    (b' : Inside z (G.right ((T.after v).query d) j)) :
    ¬ Meet (G.left (((T.after v).after z).query d) i)
      (G.right (((T.after v).after z).query d) j) :=
  last_query d ((w.after v).after z)
    (Splits.after (d := d) (Splits.after (d := d) (s.splits hi hj) a b) a' b')

/-- A solvable game with hypotheses on both sides has a query. -/
theorem Game.Solves.query_exists {G : Game Q m e D} {T : Strategy Q} (hm : 0 < m)
    (s : G.Solves T) : Nonempty Q :=
  let ⟨q, _⟩ := s.separates hm hm
  ⟨q⟩

/-- The range needed for three queries. The strategy and its first query are arbitrary. -/
theorem range_of_three (hm : 4 ≤ m) (he : 0 ≤ e) (G : Game Q m e D)
    (h : G.SolvableIn 3) : 2*e*((m : Rat)-1) < D := by
  obtain ⟨T, w, s⟩ := h
  obtain ⟨d⟩ := s.query_exists (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, m = k+4 := ⟨m-4, by omega⟩
  suffices goal : width (e+e) (k+3) < D by
    rw [width_mul] at goal
    grind
  -- Bring the exceptional pair of the first query, if there is one, to `(0,0)`.
  have ⟨a, b, ha, hb, only⟩ : ∃ a b, a < k+4 ∧ b < k+4 ∧ ∀ i < k+4, ∀ j < k+4,
      ¬ Meet (G.left (T.query d) i) (G.right (T.query d) j) → i = a ∧ j = b := by
    by_cases ex : ∃ a < k+4, ∃ b < k+4, ¬ Meet (G.left (T.query d) a) (G.right (T.query d) b)
    · obtain ⟨a, ha, b, hb, no⟩ := ex
      exact ⟨a, b, ha, hb, fun i hi j hj h => G.sparse _ i hi j hj a ha b hb h no⟩
    · exact ⟨0, 0, by omega, by omega, fun i hi j hj h => (ex ⟨i, hi, j, hj, h⟩).elim⟩
  refine routing_range k
    (fun i => G.left (T.query d) (swap a i)) (fun j => G.right (T.query d) (swap b j))
    (fun v i => G.left ((T.after v).query d) (swap a i))
    (fun v j => G.right ((T.after v).query d) (swap b j))
    (fun v z i => G.left (((T.after v).after z).query d) (swap a i))
    (fun v z j => G.right (((T.after v).after z).query d) (swap b j)) e D he
    ((G.leftOK _).swap ha) ((G.rightOK _).swap hb) ?_
    (fun v => (G.sparse _).swap ha hb) (fun v z => (G.sparse _).swap ha hb) ?_
  · intro i hi j hj ne
    apply Classical.byContradiction
    intro no
    obtain ⟨p, q⟩ := only _ (swap_lt ha hi) _ (swap_lt hb hj) no
    rcases ne with ne | ne
    · exact ne (swap_zero p)
    · exact ne (swap_zero q)
  · intro v z i hi j hj p q p' q'
    exact survivors d w s v z (swap_lt ha hi) (swap_lt hb hj) p q p' q'

/-- With four or more hypotheses per side, two queries never suffice, whatever the range. -/
theorem not_two (hm : 4 ≤ m) (G : Game Q m e D) : ¬ G.SolvableIn 2 := by
  rintro ⟨T, w, s⟩
  obtain ⟨d⟩ := s.query_exists (by omega)
  let all : Side := fun _ => ⟨0, 0, by grind⟩
  have h (i : Nat) : Inside 0 (all i) := by unfold Inside all; grind
  refine exclude_six m hm all all
    (fun _ => G.left (T.query d)) (fun _ => G.right (T.query d))
    (fun _ z => G.left ((T.after z).query d)) (fun _ z => G.right ((T.after z).query d))
    (fun _ => G.sparse _) (fun _ z => G.sparse _) ?_
    0 (by omega) 1 (by omega) (by omega) ⟨0, h 0, h 1, h 1, h 2, h 3⟩
  intro _ z i hi j hj _ _ a b
  exact last_query d (w.after z) (Splits.after (d := d) (s.splits hi hj) a b)

/-! ### Main results -/

/-- Take `4 ≤ m` hypotheses per side. A sparse game solvable in three queries exists exactly when
`2*e*(m-1) < D`. -/
theorem range_threshold (hm : 4 ≤ m) (he : 0 ≤ e) :
    (∃ (Q : Type) (G : Game Q m e D), G.SolvableIn 3) ↔ 2*e*((m : Rat)-1) < D :=
  ⟨fun ⟨_, G, h⟩ => range_of_three hm he G h,
    fun h => ⟨_, digit_upper (k := 1) (by omega) (by simp) he h⟩⟩

/-- Any game solvable in three queries needs all three, and its best fixed schedule has exactly `m
* m` queries. -/
theorem three_versus_square (hm : 4 ≤ m) (G : Game Q m e D) (h : G.SolvableIn 3) :
    (∀ n, G.SolvableIn n → 3 ≤ n) ∧
    (∃ qs, G.FixedSolves qs ∧ qs.length = m*m) ∧
    ∀ qs, G.FixedSolves qs → m*m ≤ qs.length := by
  obtain ⟨T, _, s⟩ := h
  refine ⟨?_, s.fixed_cost⟩
  rintro n ⟨T', w', s'⟩
  apply Classical.byContradiction
  intro lt
  exact not_two hm G ⟨T', w'.mono (by omega), s'⟩

end BlindSpots
