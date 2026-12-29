import Std

/-!
# Adaptive strategies

A strategy is a decision tree that may branch on every rational reply. Both models in this
library use the same tree. They differ only in which replies a hidden state allows.
-/

namespace AdaptiveInference

universe u

/-- A decision tree over queries `Q`. Each node may continue differently for each reply. -/
inductive Strategy (Q : Type u) where
  | stop (decision : Bool)
  | ask (query : Q) (next : Rat → Strategy Q)

variable {Q : Type u}

/-- `Run ok T b`: some sequence of permitted replies leads `T` to answer `b`. `ok q y` says that
`y` is a permitted reply to query `q`. -/
inductive Run (ok : Q → Rat → Prop) : Strategy Q → Bool → Prop where
  | done (b : Bool) : Run ok (.stop b) b
  | step {t : Q} {y : Rat} {k : Rat → Strategy Q} {b : Bool} :
      ok t y → Run ok (k y) b → Run ok (.ask t k) b

/-- `Within T n`: every branch of `T` asks at most `n` queries. -/
inductive Within : Strategy Q → Nat → Prop where
  | leaf (b k) : Within (.stop b) k
  | node {t : Q} {f : Rat → Strategy Q} {k : Nat} :
      (∀ y, Within (f y) k) → Within (.ask t f) (k+1)

/-- If two hidden states share a permitted reply to every query, no strategy tells them apart:
some run ends with the same answer under both. -/
theorem common_run {ok₁ ok₂ : Q → Rat → Prop}
    (overlap : ∀ q, ∃ y, ok₁ q y ∧ ok₂ q y) (T : Strategy Q) :
    ∃ b, Run ok₁ T b ∧ Run ok₂ T b := by
  induction T with
  | stop b => exact ⟨b, .done b, .done b⟩
  | ask q k ih =>
    obtain ⟨y, h₁, h₂⟩ := overlap q
    obtain ⟨b, r₁, r₂⟩ := ih y
    exact ⟨b, .step h₁ r₁, .step h₂ r₂⟩

/-- A strategy always finishes when every query has a permitted reply. -/
theorem exists_run {ok : Q → Rat → Prop} (total : ∀ q, ∃ y, ok q y) (T : Strategy Q) :
    ∃ b, Run ok T b := by
  obtain ⟨b, r, _⟩ := common_run (ok₁ := ok) (ok₂ := ok)
    (fun q => (total q).imp fun _ h => ⟨h, h⟩) T
  exact ⟨b, r⟩

/-- Reply lists that a fixed schedule may produce. -/
def Replies (ok : Q → Rat → Prop) : List Q → List Rat → Prop
  | [], [] => True
  | q::qs, y::ys => ok q y ∧ Replies ok qs ys
  | _, _ => False

/-- The first query of a strategy, or `d` if it has already stopped. -/
def Strategy.query (d : Q) : Strategy Q → Q
  | .stop _ => d
  | .ask q _ => q

/-- What remains of a strategy after the reply `y`. -/
def Strategy.after : Strategy Q → Rat → Strategy Q
  | .stop b, _ => .stop b
  | .ask _ k, y => k y

/-- No run gives both hidden states the same answer. -/
def Splits (ok₁ ok₂ : Q → Rat → Prop) (T : Strategy Q) : Prop :=
  ¬ ∃ b, Run ok₁ T b ∧ Run ok₂ T b

theorem Within.mono {T : Strategy Q} {n k : Nat} (h : Within T n) (le : n ≤ k) :
    Within T k := by
  induction h generalizing k with
  | leaf b => exact .leaf b k
  | node _ ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    exact .node fun y => ih y (by omega)

theorem Within.after {T : Strategy Q} {n : Nat} (h : Within T (n+1)) (y : Rat) :
    Within (T.after y) n := by
  cases h with
  | leaf b => exact .leaf b n
  | node h => exact h y

theorem Splits.after {ok₁ ok₂ : Q → Rat → Prop} {T : Strategy Q} (h : Splits ok₁ ok₂ T)
    {d : Q} {y : Rat} (h₁ : ok₁ (T.query d) y) (h₂ : ok₂ (T.query d) y) :
    Splits ok₁ ok₂ (T.after y) := by
  rintro ⟨b, r₁, r₂⟩
  cases T with
  | stop c => exact h ⟨b, r₁, r₂⟩
  | ask q k => exact h ⟨b, .step h₁ r₁, .step h₂ r₂⟩

theorem not_splits_zero {ok₁ ok₂ : Q → Rat → Prop} {T : Strategy Q} (h : Within T 0) :
    ¬ Splits ok₁ ok₂ T := by
  cases h with
  | leaf b => exact fun no => no ⟨b, .done b, .done b⟩

end AdaptiveInference
