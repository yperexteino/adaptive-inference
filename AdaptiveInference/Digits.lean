import AdaptiveInference.Strategy

/-!
# Reading an index digit by digit

If each reply reveals one base `b` digit of a hidden index, then `k` queries recover the index
modulo `b^k`. The queries do not depend on earlier replies.
-/

namespace AdaptiveInference

universe u

variable {Q : Type u}

/-- Ask `q (k-1), ..., q 0`, decode each reply with `read`, and continue with the number whose
base `b` digits were read. -/
def readDigits (b : Nat) (read : Rat → Nat) (q : Nat → Q) :
    Nat → (Nat → Strategy Q) → Strategy Q
  | 0, next => next 0
  | k+1, next => .ask (q k) fun v =>
      readDigits b read q k fun a => next (a + b^k * read v)

theorem readDigits_within {b : Nat} {read : Rat → Nat} {q : Nat → Q} {n : Nat} (k : Nat)
    {next : Nat → Strategy Q} (h : ∀ a, Within (next a) n) :
    Within (readDigits b read q k next) (n+k) := by
  induction k generalizing next with
  | zero => exact h 0
  | succ k ih => exact .node fun v => ih fun a => h _

/-- When every reply decodes to the right digit of `i`, the continuation receives `i % b^k`. -/
theorem run_readDigits {ok : Q → Rat → Prop} {b : Nat} {read : Rat → Nat} {q : Nat → Q}
    {i : Nat} (good : ∀ t v, ok (q t) v → read v = i / b^t % b) (k : Nat)
    {next : Nat → Strategy Q} {c : Bool} (r : Run ok (readDigits b read q k next) c) :
    Run ok (next (i % b^k)) c := by
  induction k generalizing next with
  | zero => simpa [Nat.mod_one, readDigits] using r
  | succ k ih =>
    cases r with
    | @step _ v _ _ hv tail =>
      have := ih tail
      rwa [good k v hv, ← Nat.mod_pow_succ] at this

/-- Whatever the replies are, the continuation runs on some number. -/
theorem run_readDigits_any {ok : Q → Rat → Prop} {b : Nat} {read : Rat → Nat} {q : Nat → Q}
    (k : Nat) {next : Nat → Strategy Q} {c : Bool}
    (r : Run ok (readDigits b read q k next) c) : ∃ a, Run ok (next a) c := by
  induction k generalizing next with
  | zero => exact ⟨0, r⟩
  | succ k ih =>
    cases r with
    | step _ tail =>
      obtain ⟨a, h⟩ := ih tail
      exact ⟨_, h⟩

end AdaptiveInference
