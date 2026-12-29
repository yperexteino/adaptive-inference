import AdaptiveInference.Archive.TwoLogs
import AdaptiveInference.Archive.Ramps

/-!
# From ramps to records

The ramp bounds hold for every map that fits the corresponding record, including maps that
behave differently between grid points.
-/

namespace Archive
open AdaptiveInference

/-- Row `j` of record `i` fixes the value of ramp `i` at grid point `j`. -/
def record (i j : Nat) : Row := ⟨grid j, ramp i (grid j), ramp i (grid j)⟩
def archive (n i : Nat) := (List.range n).map (record i)

/-- `P` finds the parity of the record index for every map that fits the record. -/
def ArchiveWorks (n : Nat) (P : Plan) :=
  ∀ i < n, ∀ f, Model (archive n i) f → ∀ b, Returns f 1 P b → b = label i

def SensorReports (f : Rat → Rat) : List Rat → List Rat → Prop
  | [], [] => True
  | t::ts, y::ys => gap (f t) y ≤ 1 ∧ SensorReports f ts ys
  | _, _ => False

def ArchiveBatch (n : Nat) (ts : List Rat) :=
  ∃ decode : List Rat → Bool, ∀ i < n, ∀ f, Model (archive n i) f →
    ∀ ys, SensorReports f ts ys → decode ys = label i

theorem ramp_model (n i : Nat) : Model (archive n i) (ramp i) := by
  refine ⟨(ramp_valid i).1,?_,0,?_⟩
  · intro r hr
    obtain ⟨j,_,eq⟩ := List.mem_map.mp hr
    subst r
    simp only [record]; grind
  · rw [(ramp_valid i).2]; grind

theorem match_grid {n i : Nat} {f : Rat → Rat} (h : Model (archive n i) f)
    (j : Nat) (hj : j < n) : f (grid j) = ramp i (grid j) := by
  have v := h.2.1 (record i j) (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  simp only [record] at v
  grind

theorem transport {n i : Nat} {f : Rat → Rat} (h : Model (archive n i) f)
    (k a : Nat) (bound : a + 2^k ≤ n) (b : Bool)
    (r : Returns f 1 (search k a) b) : Returns (ramp i) 1 (search k a) b := by
  induction k generalizing a with
  | zero => cases r; exact .done _
  | succ k ih =>
    have pos := Nat.two_pow_pos k
    rw [Nat.pow_succ] at bound
    simp only [search] at r ⊢
    cases r with
    | @step _ y _ _ err tail =>
      rw [match_grid h _ (by omega)] at err
      refine Run.step (y := y) err ?_
      by_cases test : 2 < y
      · simp only [if_pos test] at tail ⊢
        exact ih a (by omega) tail
      · simp only [if_neg test] at tail ⊢
        exact ih (a+2^k) (by omega) tail

/-- For `2^k` records, depth `k` suffices and no smaller depth does. -/
theorem parity_adaptive (k : Nat) :
    (ArchiveWorks (2^k) (search k 0) ∧ Within (search k 0) k) ∧
    ∀ P d, ArchiveWorks (2^k) P → Within P d → k ≤ d := by
  refine ⟨⟨?_,search_depth _ _⟩,?_⟩
  · intro i hi f h b r
    exact (adaptive_upper k).1 i hi b (transport h k 0 (by omega) b r)
  · intro P d w dep
    exact (Nat.pow_le_pow_iff_right (by omega)).1
      (adaptive_lower _ _ P (fun i hi => w i hi _ (ramp_model _ i)) dep)

/-- For `n+1` records, `n` fixed queries suffice and no shorter list does. -/
theorem parity_fixed (n : Nat) :
    (ArchiveBatch (n+1) (sites n 0) ∧ (sites n 0).length = n) ∧
    ∀ ts, ArchiveBatch (n+1) ts → n ≤ ts.length := by
  obtain ⟨⟨dec,ok⟩,len⟩ := batch_upper n
  refine ⟨⟨⟨dec,?_⟩,len⟩,?_⟩
  · intro i hi f h ys reports
    apply ok i hi
    have transfer (m a : Nat) (b : a+m ≤ n) (zs : List Rat)
        (v : SensorReports f (sites m a) zs) : Reports i (sites m a) zs := by
      induction m generalizing a zs with
      | zero => cases zs <;> exact v
      | succ m ih =>
        cases zs with
        | nil => contradiction
        | cons z zs =>
          simp only [sites,SensorReports] at v
          rw [match_grid h _ (by omega)] at v
          exact ⟨v.1,ih (a+1) (by omega) zs v.2⟩
    exact transfer n 0 (by omega) ys reports
  · rintro ts ⟨decode,good⟩
    have incl (i : Nat) (xs ys : List Rat) (r : Reports i xs ys) :
        SensorReports (ramp i) xs ys := by
      induction xs generalizing ys with
      | nil => cases ys <;> exact r
      | cons t xs ih =>
        cases ys with
        | nil => contradiction
        | cons y ys => exact ⟨r.1,ih ys r.2⟩
    have lower := batch_lower (n+1) ts ⟨decode,fun i hi ys r =>
      good i hi _ (ramp_model _ _) ys (incl i ts ys r)⟩
    omega

end Archive
