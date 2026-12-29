import Std

/-!
# Adaptive strategies

A strategy is a decision tree which may continue differently after every reply. Queries,
replies and answers can have any type. In the sensor game and in the part on recorded values
the replies are rational and the answer is a Boolean, which is the abbreviation `Strategy`.
The package in `optimization/` uses the same trees with vectors as queries, replies and answers.

A hidden state is described by the relation "`y` is a permitted reply to the query `q`".
-/

namespace AdaptiveInference

universe u v w

/-- A decision tree with queries `Q`, replies `Y` and answers `A`. -/
inductive Tree (Q : Type u) (Y : Type v) (A : Type w) where
  | stop (answer : A)
  | ask (query : Q) (next : Y → Tree Q Y A)

/-- Trees with rational replies and a yes or no answer. -/
abbrev Strategy (Q : Type u) := Tree Q Rat Bool

variable {Q : Type u} {Y : Type v} {A : Type w}

/-- `Run ok T b`: some sequence of permitted replies leads `T` to answer `b`. `ok q y` says that
`y` is a permitted reply to query `q`. -/
inductive Run (ok : Q → Y → Prop) : Tree Q Y A → A → Prop where
  | done (b : A) : Run ok (.stop b) b
  | step {t : Q} {y : Y} {k : Y → Tree Q Y A} {b : A} :
      ok t y → Run ok (k y) b → Run ok (.ask t k) b

/-- `Within T n`: every branch of `T` asks at most `n` queries. -/
inductive Within : Tree Q Y A → Nat → Prop where
  | leaf (b k) : Within (.stop b) k
  | node {t : Q} {f : Y → Tree Q Y A} {k : Nat} :
      (∀ y, Within (f y) k) → Within (.ask t f) (k+1)

/-- If two hidden states share a permitted reply to every query, no strategy tells them apart:
some run ends with the same answer under both. -/
theorem common_run {ok₁ ok₂ : Q → Y → Prop}
    (overlap : ∀ q, ∃ y, ok₁ q y ∧ ok₂ q y) (T : Tree Q Y A) :
    ∃ b, Run ok₁ T b ∧ Run ok₂ T b := by
  induction T with
  | stop b => exact ⟨b, .done b, .done b⟩
  | ask q k ih =>
    obtain ⟨y, h₁, h₂⟩ := overlap q
    obtain ⟨b, r₁, r₂⟩ := ih y
    exact ⟨b, .step h₁ r₁, .step h₂ r₂⟩

/-- A strategy always finishes when every query has a permitted reply. -/
theorem exists_run {ok : Q → Y → Prop} (total : ∀ q, ∃ y, ok q y) (T : Tree Q Y A) :
    ∃ b, Run ok T b := by
  obtain ⟨b, r, _⟩ := common_run (ok₁ := ok) (ok₂ := ok)
    (fun q => (total q).imp fun _ h => ⟨h, h⟩) T
  exact ⟨b, r⟩

/-- Reply lists that a fixed schedule may produce. -/
def Replies (ok : Q → Y → Prop) : List Q → List Y → Prop
  | [], [] => True
  | q::qs, y::ys => ok q y ∧ Replies ok qs ys
  | _, _ => False

/-- The first query of a strategy, or `d` if it has already stopped. -/
def Tree.query (d : Q) : Tree Q Y A → Q
  | .stop _ => d
  | .ask q _ => q

/-- What remains of a strategy after the reply `y`. -/
def Tree.after : Tree Q Y A → Y → Tree Q Y A
  | .stop b, _ => .stop b
  | .ask _ k, y => k y

/-- No run gives both hidden states the same answer. -/
def Splits (ok₁ ok₂ : Q → Y → Prop) (T : Tree Q Y A) : Prop :=
  ¬ ∃ b, Run ok₁ T b ∧ Run ok₂ T b

theorem Within.mono {T : Tree Q Y A} {n k : Nat} (h : Within T n) (le : n ≤ k) :
    Within T k := by
  induction h generalizing k with
  | leaf b => exact .leaf b k
  | node _ ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    exact .node fun y => ih y (by omega)

theorem Within.after {T : Tree Q Y A} {n : Nat} (h : Within T (n+1)) (y : Y) :
    Within (T.after y) n := by
  cases h with
  | leaf b => exact .leaf b n
  | node h => exact h y

theorem Splits.after {ok₁ ok₂ : Q → Y → Prop} {T : Tree Q Y A} (h : Splits ok₁ ok₂ T)
    {d : Q} {y : Y} (h₁ : ok₁ (T.query d) y) (h₂ : ok₂ (T.query d) y) :
    Splits ok₁ ok₂ (T.after y) := by
  rintro ⟨b, r₁, r₂⟩
  cases T with
  | stop c => exact h ⟨b, r₁, r₂⟩
  | ask q k => exact h ⟨b, .step h₁ r₁, .step h₂ r₂⟩

theorem not_splits_zero {ok₁ ok₂ : Q → Y → Prop} {T : Tree Q Y A} (h : Within T 0) :
    ¬ Splits ok₁ ok₂ T := by
  cases h with
  | leaf b => exact fun no => no ⟨b, .done b, .done b⟩

end AdaptiveInference
