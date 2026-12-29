import AdaptiveInference.BlindSpots.Intervals

/-!
# The two-query obstruction

What can still be decided when two sparse queries remain.
-/

namespace BlindSpots

/-- The bands of one side, indexed by hypothesis. Only indices below `m` matter. -/
abbrev Side := Nat → Band

/-- At most one opposite pair is distinguished by this query. -/
def Sparse (m : Nat) (x y : Side) :=
  ∀ i < m, ∀ j < m, ∀ r < m, ∀ s < m,
    ¬ Meet (x i) (y j) → ¬ Meet (x r) (y s) → i = r ∧ j = s

theorem transpose {m : Nat} {x y : Side} (h : Sparse m x y) : Sparse m y x := by
  intro i hi j hj r hr s hs p q
  exact (h j hj i hi s hs r hr (fun e => p (meet_symm e)) (fun e => q (meet_symm e))).symm

/-- For each second reply, the final test separates all surviving opposite pairs. -/
def Finish (m : Nat) (a b x y : Side) (lastX lastY : Rat → Side) (v : Rat) :=
  ∀ z, ∀ i < m, ∀ j < m, Inside v (a i) → Inside v (b j) →
    Inside z (x i) → Inside z (y j) → ¬ Meet (lastX z i) (lastY z j)

theorem common_of_three {a b c : Band} (p : Meet a b) (q : Meet a c) (r : Meet b c) :
    ∃ z, Inside z a ∧ Inside z b ∧ Inside z c := by
  have h : ∀ u ∈ [a,b,c], ∀ v ∈ [a,b,c], Meet u v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    repeat' first | apply And.intro | apply meet_self | assumption | (apply meet_symm; assumption)
  obtain ⟨z,t⟩ := helly _ h
  exact ⟨z,t _ (by simp),t _ (by simp),t _ (by simp)⟩

/-- If two queries remain and both are sparse, no reply to the first query leaves two hypotheses
on one side and three on the other. -/
theorem exclude_six (m : Nat) (hm : 4 ≤ m) (a b : Side)
    (x y : Rat → Side) (u w : Rat → Rat → Side)
    (s : ∀ v, Sparse m (x v) (y v)) (t : ∀ v z, Sparse m (u v z) (w v z))
    (win : ∀ v, Finish m a b (x v) (y v) (u v) (w v) v) : Excludes m a b := by
  rintro i hi j hj ne ⟨v,ai,aj,b1,b2,b3⟩
  let good := fun k => Meet (x v i) (y v k) ∧ Meet (x v j) (y v k)
  have repair (k l : Nat) (hk : k < m) (hl : l < m) (diff : k ≠ l)
      (bad : ¬ good k) : good l := by
    have h (r : Nat) (hr : r < m) : Meet (x v r) (y v l) := by
      apply Classical.byContradiction
      intro no
      apply bad
      exact ⟨Classical.byContradiction (fun e => diff (s v i hi k hk r hr l hl e no).2),
             Classical.byContradiction (fun e => diff (s v j hj k hk r hr l hl e no).2)⟩
    exact ⟨h _ hi,h _ hj⟩
  have impossible (k l : Nat) (hk : k < m) (hl : l < m) (diff : k ≠ l)
      (bk : Inside v (b k)) (bl : Inside v (b l)) (gk : good k) (gl : good l) : False := by
    by_cases h : Meet (x v i) (x v j)
    · obtain ⟨z,p,q,r⟩ := common_of_three h gk.1 gk.2
      exact ne (t v z i hi k hk j hj k hk (win v z i hi k hk ai bk p r)
        (win v z j hj k hk aj bk q r)).1
    · have both := bridge _ _ _ _ h gk.1 gl.1 gk.2 gl.2
      obtain ⟨z,p,q,r⟩ := common_of_three gk.1 gl.1 both
      exact diff (t v z i hi k hk i hi l hl (win v z i hi k hk ai bk p q)
        (win v z i hi l hl ai bl p r)).2
  by_cases one : good 1
  · by_cases two : good 2
    · exact impossible 1 2 (by omega) (by omega) (by omega) b1 b2 one two
    · exact impossible 1 3 (by omega) (by omega) (by omega) b1 b3 one
        (repair 2 3 (by omega) (by omega) (by omega) two)
  · exact impossible 2 3 (by omega) (by omega) (by omega) b2 b3
      (repair 1 2 (by omega) (by omega) (by omega) one)
      (repair 1 3 (by omega) (by omega) (by omega) one)

/-- The first exceptional pair, if present, has index `(0,0)`. The arguments are a strategy with
three queries, where the replies `v` and `z` index its continuations. -/
theorem routing_range (k : Nat) (a b : Side) (x y : Rat → Side)
    (u w : Rat → Rat → Side) (e D : Rat) (he : 0 ≤ e)
    (sa : Sensor (k+4) a e D) (sb : Sensor (k+4) b e D)
    (cross : ∀ i < k+4, ∀ j < k+4, i ≠ 0 ∨ j ≠ 0 → Meet (a i) (b j))
    (s : ∀ v, Sparse (k+4) (x v) (y v))
    (t : ∀ v z, Sparse (k+4) (u v z) (w v z))
    (win : ∀ v, Finish (k+4) a b (x v) (y v) (u v) (w v) v) :
    width (e+e) (k+3) < D := by
  apply range_bound k a b e D he sa sb cross
  · exact exclude_six _ (by omega) a b x y u w s t win
  · apply exclude_six (k+4) (by omega) b a y x w u (fun v => transpose (s v))
      (fun v z => transpose (t v z))
    intro v z i hi j hj bi aj yi xj h
    exact win v z j hj i hi aj bi xj yi (meet_symm h)

end BlindSpots
