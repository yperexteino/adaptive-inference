import AdaptiveInference.Archive.NoiseLimit

/-!
# Telling two records apart

Two arbitrary finite records describe two competing systems. A finite check decides whether
any adaptive strategy can tell them apart. When one can, a single query is enough.
-/

namespace Archive
open AdaptiveInference

/-- A map that fits the record and has a rational fixed point. -/
def Model (rs : List Row) (f : Rat → Rat) :=
  Lip f ∧ Fits rs f ∧ ∃ p, f p = p+p

/-- Rows of `xs` and `ys` are compatible up to slack `d`. -/
def Cross (xs ys : List Row) (d : Rat) :=
  ∀ r ∈ xs, ∀ s ∈ ys, r.lo - s.hi ≤ gap r.x s.x + d

/-- The two maps differ by at most `d` everywhere. -/
def Close (f g : Rat → Rat) (d : Rat) :=
  ∀ t, f t - g t ≤ d ∧ g t - f t ≤ d

/-- `P` names the right record on every run, for every map that fits it. -/
def Solves (xs ys : List Row) (e : Rat) (P : Plan) :=
  (∀ f, Model xs f → ∀ b, Returns f e P b → b = false) ∧
  (∀ g, Model ys g → ∀ b, Returns g e P b → b = true)

def Valid (f : Rat → Rat) := Lip f ∧ ∃ p, f p = p+p

/-- Raise `f` to reach `b` at `a`. -/
def bump (a b : Rat) (f : Rat → Rat) (t : Rat) := join (b - gap a t) (f t)

theorem cone_root (a b : Rat) : ∃ p, b - gap a p = p+p := by
  by_cases h : b ≤ a+a
  · refine ⟨b-a, ?_⟩
    unfold gap; split <;> grind
  · have ex : ∃ p : Rat, p+p+p = a+b := by exact ⟨(a+b)/3, by grind⟩
    obtain ⟨p,hp⟩ := ex
    exact ⟨p, by unfold gap; split <;> grind⟩

theorem raised (a b : Rat) {f : Rat → Rat} (hf : Valid f) : Valid (bump a b f) := by
  constructor
  · intro x y
    apply join_bound
    · have := triangle a x y
      grind
    · exact hf.1 x y
  obtain ⟨p,hp⟩ := cone_root a b
  obtain ⟨q,hq⟩ := hf.2
  by_cases h : p ≤ q
  · refine ⟨q, ?_⟩
    have k := triangle a q p
    have z : gap q p = q-p := by unfold gap; split <;> grind
    rw [z] at k
    unfold bump join; split <;> grind
  · refine ⟨p, ?_⟩
    have k := hf.1 p q
    unfold gap at k
    unfold bump join; split at k <;> split <;> grind

def UpperOK (xs : List Row) (f : Rat → Rat) := ∀ r ∈ xs, f r.x ≤ r.hi
def LowerOK (xs : List Row) (f : Rat → Rat) := ∀ r ∈ xs, r.lo ≤ f r.x

/-- Raise both maps together, one row at a time, keeping them within `d` of each other. -/
theorem lift_rows (xs ys todo : List Row) (d : Rat) (hd : 0 ≤ d)
    (cx : Compatible xs) (cy : Cross xs ys d) (sub : ∀ r ∈ todo, r ∈ xs)
    (f g : Rat → Rat) (vf : Valid f) (vg : Valid g)
    (uf : UpperOK xs f) (ug : UpperOK ys g) (c : Close f g d) :
    ∃ F G, Valid F ∧ Valid G ∧ UpperOK xs F ∧ UpperOK ys G ∧ Close F G d ∧
      LowerOK todo F ∧ (∀ t, g t ≤ G t) := by
  induction todo with
  | nil => exact ⟨f,g,vf,vg,uf,ug,c,by simp [LowerOK],by intro t; grind⟩
  | cons r rs ih =>
    obtain ⟨F,G,vF,vG,uF,uG,h,k,l⟩ := ih (fun s hs => sub s (by simp [hs]))
    have hr := sub r (by simp)
    refine ⟨bump r.x r.lo F, bump r.x (r.lo-d) G, raised _ _ vF, raised _ _ vG, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      have a := cx r hr s hs
      have b := uF s hs
      unfold bump join; split <;> grind
    · intro s hs
      have a := cy r hr s hs
      have b := uG s hs
      unfold bump join; split <;> grind
    · intro t
      obtain ⟨i,j⟩ := h t
      exact ⟨join_bound _ _ _ _ _ (by grind) i,join_bound _ _ _ _ _ (by grind) j⟩
    · intro s hs
      rcases List.mem_cons.mp hs with eq|mem
      · subst s
        have z : gap r.x r.x = 0 := by unfold gap; split <;> grind
        unfold bump join; split <;> grind
      · have a := k s mem
        unfold bump join; split <;> grind
    · intro t
      have a := l t
      unfold bump join; split <;> grind

theorem floor_exists (rs : List Row) : ∃ b : Rat, ∀ r ∈ rs, b ≤ r.hi := by
  induction rs with
  | nil => exact ⟨0,by simp⟩
  | cons r rs ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨if b ≤ r.hi then b else r.hi, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with eq|mem
    · subst s; split <;> grind
    · have := h s mem
      split <;> grind

theorem cross_needed {xs ys : List Row} {d : Rat} {f g : Rat → Rat}
    (a : Model xs f) (b : Model ys g) (h : Close f g d) : Cross xs ys d := by
  intro r hr s hs
  have i := (a.2.1 r hr).1
  have j := (b.2.1 s hs).2
  have k := a.1 r.x s.x
  have l := (h s.x).1
  grind

/-- Two records have fitting maps within `d` of each other everywhere exactly when their rows are
compatible up to `d`. -/
theorem close_models_iff (xs ys : List Row) (d : Rat) (hd : 0 ≤ d)
    (cx : Compatible xs) (cy : Compatible ys) :
    (∃ f g, Model xs f ∧ Model ys g ∧ Close f g d) ↔ Cross xs ys d ∧ Cross ys xs d := by
  constructor
  · rintro ⟨f,g,a,b,h⟩
    exact ⟨cross_needed a b h,cross_needed b a (fun t => (h t).symm)⟩
  rintro ⟨xy,yx⟩
  obtain ⟨b,hb⟩ := floor_exists (xs ++ ys)
  let w := fun t => b - gap 0 t
  have valid : Valid w := by
    refine ⟨?_, cone_root 0 b⟩
    intro x y
    have := triangle 0 x y
    unfold w; grind
  have h : UpperOK (xs ++ ys) w := by
    intro r hr
    have := hb r hr
    unfold w gap; split <;> grind
  obtain ⟨f,g,vf,vg,uf,ug,cl,lx,_⟩ := lift_rows xs ys xs d hd cx xy
    (fun _ z => z) w w valid valid (fun r hr => h r (by simp [hr]))
    (fun r hr => h r (by simp [hr])) (by intro t; grind)
  obtain ⟨G,F,vG,vF,uG,uF,c,ly,k⟩ := lift_rows ys xs ys d hd cy yx
    (fun _ z => z) g f vg vf ug uf (fun t => (cl t).symm)
  refine ⟨F,G,⟨vF.1,?_,vF.2⟩,⟨vG.1,fun r hr => ⟨ly r hr,uG r hr⟩,vG.2⟩,fun t => (c t).symm⟩
  intro r hr
  have i := lx r hr
  have j := k r.x
  exact ⟨by grind,uF r hr⟩

/-- One query and one comparison. -/
def Probe (x cut : Rat) (high : Bool) : Plan :=
  .ask x (fun y => .stop (if cut < y then high else !high))

theorem witness_probe {xs ys : List Row} {e : Rat} (bad : ¬ Cross xs ys (e+e)) :
    ∃ x cut, (∀ f, Model xs f → ∀ y, gap (f x) y ≤ e → cut < y) ∧
      (∀ g, Model ys g → ∀ y, gap (g x) y ≤ e → y ≤ cut) := by
  classical
  have ex : ∃ r ∈ xs, ∃ s ∈ ys, ¬ r.lo - s.hi ≤ gap r.x s.x + (e+e) := by
    apply Classical.byContradiction
    intro h
    apply bad
    intro r hr s hs
    exact Classical.byContradiction (fun no => h ⟨r,hr,s,hs,no⟩)
  obtain ⟨r,hr,s,hs,h⟩ := ex
  refine ⟨r.x,s.hi + gap r.x s.x + e,?_,?_⟩
  · intro f hf y hy
    have := (hf.2.1 r hr).1
    unfold gap at hy; split at hy <;> grind
  · intro g hg y hy
    have a := (hg.2.1 s hs).2
    have b := hg.1 r.x s.x
    unfold gap at hy; split at hy <;> grind

theorem probe_within (x cut : Rat) (high : Bool) : Within (Probe x cut high) 1 :=
  .node fun _ => .leaf _ _

/-- If a pair of rows violates the slack, there is a strategy with one query. -/
theorem one_query (xs ys : List Row) (e : Rat)
    (h : ¬ (Cross xs ys (e+e) ∧ Cross ys xs (e+e))) :
    ∃ P, Within P 1 ∧ Solves xs ys e P := by
  by_cases hh : Cross xs ys (e+e)
  · obtain ⟨x,z,a,b⟩ := witness_probe (xs:=ys) (ys:=xs) (e:=e) (fun q => h ⟨hh,q⟩)
    refine ⟨Probe x z true,probe_within _ _ _,?_,?_⟩
    · intro f hf v r
      cases r with
      | step err tail =>
        have := b f hf _ err
        cases tail; split <;> grind
    · intro f hf v r
      cases r with
      | step err tail =>
        have := a f hf _ err
        cases tail; split <;> grind
  · obtain ⟨x,z,a,b⟩ := witness_probe hh
    refine ⟨Probe x z false,probe_within _ _ _,?_,?_⟩
    · intro f hf v r
      cases r with
      | step err tail =>
        have := a f hf _ err
        cases tail; split <;> grind
    · intro f hf v r
      cases r with
      | step err tail =>
        have := b f hf _ err
        cases tail; split <;> grind

/-- Some strategy tells the records apart exactly when a pair of rows violates the slack `2*e`.
One query is then enough (`one_query`). -/
theorem solvable_iff_not_cross (xs ys : List Row) (e : Rat) (he : 0 ≤ e)
    (cx : Compatible xs) (cy : Compatible ys) :
    (∃ P, Solves xs ys e P) ↔ ¬ (Cross xs ys (e+e) ∧ Cross ys xs (e+e)) := by
  constructor
  · rintro ⟨P,a,b⟩ h
    obtain ⟨f,g,hf,hg,c⟩ := (close_models_iff xs ys (e+e) (by grind) cx cy).2 h
    have ov : ∀ t, ∃ y, gap (f t) y ≤ e ∧ gap (g t) y ≤ e := by
      intro t
      obtain ⟨l,r⟩ := c t
      by_cases hh : f t ≤ g t
      · refine ⟨f t+e,?_,?_⟩ <;> unfold gap <;> split <;> grind
      · refine ⟨g t+e,?_,?_⟩ <;> unfold gap <;> split <;> grind
    obtain ⟨v,i,j⟩ := common_run ov P
    exact Bool.false_ne_true ((a f hf v i).symm.trans (b g hg v j))
  · intro h
    obtain ⟨P,_,s⟩ := one_query xs ys e h
    exact ⟨P,s⟩

/-- `Cross` as a computation. -/
def checkCross (xs ys : List Row) (d : Rat) : Bool :=
  xs.all fun r => ys.all fun s => decide (r.lo - s.hi ≤ gap r.x s.x + d)

theorem reflects (xs ys : List Row) (d : Rat) :
    checkCross xs ys d = true ↔ Cross xs ys d := by
  simp [checkCross, List.all_eq_true, Cross]

/-- Decide whether two compatible records can be told apart at error `e`. -/
def canSolve (xs ys : List Row) (e : Rat) : Bool :=
  !(checkCross xs ys (e+e) && checkCross ys xs (e+e))

/-- The computation agrees with the existence of a strategy. -/
theorem canSolve_iff (xs ys : List Row) (e : Rat) (he : 0 ≤ e)
    (cx : Compatible xs) (cy : Compatible ys) :
    canSolve xs ys e = true ↔ ∃ P, Solves xs ys e P := by
  rw [solvable_iff_not_cross xs ys e he cx cy, ← reflects, ← reflects]
  unfold canSolve
  cases checkCross xs ys (e+e) <;> cases checkCross ys xs (e+e) <;> decide

/-- A record passes the check against itself exactly when some map fits it. -/
theorem checkCross_self_iff (xs : List Row) :
    checkCross xs xs 0 = true ↔ ∃ f, Model xs f := by
  rw [reflects]
  constructor
  · intro h
    have cx : Compatible xs := by
      intro r hr s hs
      have := h r hr s hs
      grind
    obtain ⟨f,_,hf,_⟩ := (close_models_iff xs xs 0 (by grind) cx cx).2 ⟨h,h⟩
    exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    exact cross_needed hf hf (by intro t; grind)

end Archive
