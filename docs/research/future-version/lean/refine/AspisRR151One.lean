import AspisRR151Reuse

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151.One
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection AspisGeneric
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Round150.FragmentOne.A
abbrev I := Round150.FragmentOne.I
abbrev X := (I → A) × A
open Round150.FragmentOne (source frame S windows)

/-- Round150 fixture (i) at arbitrary externally known payload. Its seed and
t are sampled once; payload is a parameter in rest. The publication is the
same stop/continue bit. Quantifying over payload also permits averaging it. -/
def honest (payload : A) (c : Unit → A) : Round146.Code I A Bool :=
  Round150.FragmentOne.honest ![c (),payload]
def pre : Program I A Unit := .done ()
def post (payload : A) (pi : Option Bool) (_ : Unit) : Program I A Unit :=
  if pi = some true then .ask (frame 1 payload) (fun _ => .done ()) else .done ()
def det := Round150.FragmentOne.det

def e : (X × (Fin 2 → A)) ≃ Round149.Space I A Unit A 2 where
  toFun z := ((fun _ => z.2 0),z.1.1,![z.2 1,z.1.2])
  invFun z := ((z.2.1,z.2.2 1),![z.1 (),z.2.2 0])
  left_inv z := by apply Prod.ext; rfl; funext j; fin_cases j <;> rfl
  right_inv z := by apply Prod.ext; rfl; apply Prod.ext; rfl; funext j; fin_cases j <;> rfl

def ci (_ : X) (v : Fin 2 → A) : Unit → A := fun _ => v 0
def ti (x : X) (v : Fin 2 → A) : Nat → A := Round141.extend 0 (![v 1,x.2] : Fin 2 → A)
def g (_ : X) (v : Fin 2 → A) : Bool := decide (v 1 = 0)
def coins (_ : X) (_ : Fin 2 → A) : Set Unit := {()}
def slots (_ : X) (_ : Fin 2 → A) : Set Nat := {0}

theorem run_formula (payload : A) (H : I → A) (c : Unit → A) (u : Nat → A) :
    run S H u (honest payload c) = if u 0 = 0 then ([(source (c ()),u 0)],some false) else
      ([(source (c ()),u 0),(frame (u 0) payload,u 1)],some true) := by
  by_cases h : u 0 = 0 <;>
    simp [run,Round146.direct_fresh,Round146.run,honest,Round150.FragmentOne.honest,S,h]

theorem shape_formula (payload : A) (H : I → A) (c : Unit → A) (u : Nat → A) :
    Round150.pathShape S H u (honest payload c) = if u 0 = 0 then (1,[Round146.Mode.renew]) else
      (2,[.renew,.renew]) := by
  simp only [Round150.pathShape,run_formula]
  by_cases h : u 0 = 0 <;> simp [trace,honest,Round150.FragmentOne.honest,S,h]

theorem safe (payload : A) (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬Round146.Alias S H u (honest payload c) := by
  by_cases h : u 0 = 0 <;> simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,
    Round146.lower,honest,Round150.FragmentOne.honest,S,h,put,source,frame]
theorem no_pre (payload : A) (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u (honest payload c) := by
  by_cases h : u 0 = 0 <;> simp [Round146.PreAny,Round146.Core.PreAny,Round146.Core.event,
    Round146.lower,honest,Round150.FragmentOne.honest,S,h,pre,eval,Round139.cache]

theorem address_only (payload : A) : AddressOnly coins slots ci ti g S Prod.fst (honest payload) := by
  constructor
  · intro x u v hg _ _ _
    have guard : (u 1 = 0 ↔ v 1 = 0) := by simpa [g] using hg
    by_cases h : u 1 = 0
    · have hv := guard.mp h
      refine ⟨by simp [run_formula,ci,ti,Round141.extend,h,hv],?_,?_,?_⟩
      · simp [shape_formula,ti,Round141.extend,h,hv]
      · simp [run_formula,ci,ti,Round141.extend,h,hv,S] <;> repeat' constructor
      · intro j hj; cases j
        · simp [slots] at hj
        · simp [run_formula,ci,ti,Round141.extend,h,hv]
    · have hv : v 1 ≠ 0 := fun hh => h (guard.mpr hh)
      refine ⟨by simp [run_formula,ci,ti,Round141.extend,h,hv],?_,?_,?_⟩
      · simp [shape_formula,ti,Round141.extend,h,hv]
      · simp [run_formula,ci,ti,Round141.extend,h,hv,S] <;> repeat' constructor
      · intro j hj
        match j with
        | 0 => simp [slots] at hj
        | 1 => simp [run_formula,ci,ti,Round141.extend,h,hv]
        | j+2 => simp [run_formula,ci,ti,Round141.extend,h,hv]
  · intro x u j hj
    have eq : j = 0 := by simpa [slots] using hj
    subst j
    simp [trace,honest,Round150.FragmentOne.honest,ci,S]

theorem map_carrier (payload : A) (x : X) (v : Fin 2 → A) (i : I)
    (hi : Round139.Hidden S det (run S x.1 (ti x v) (honest payload (ci x v))).2
      (Round139.freshCache S (run S x.1 (ti x v) (honest payload (ci x v))).1) i) :
    ∃ j ∈ (Finset.univ : Finset (Fin 2)), v j ∈ windows i := by
  have read : ∃ a, (i,a) ∈ (run S x.1 (ti x v) (honest payload (ci x v))).1 := by
    apply (cache_domain _ i).mp
    simpa [Round139.freshCache,S] using hi.2.1
  obtain ⟨a,read⟩ := read
  by_cases h : v 1 = 0 <;> simp [run_formula,ci,ti,Round141.extend,h] at read
  · obtain ⟨rfl,_⟩ := read
    exact ⟨0,Finset.mem_univ _,by simp [windows,source]⟩
  · rcases read with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨0,Finset.mem_univ _,by simp [windows,source]⟩
    · exact ⟨1,Finset.mem_univ _,by simp [windows,frame]⟩

theorem certificate (payload : A) : PathCertificate S (0:A) 2 2 pre (honest payload) (post payload) det e Prod.fst
    g (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ) coins slots (fun _ => windows) (fun _ => 1) := by
  refine ⟨?_,?_,?_,(fun _ _ => rfl),?_,?_,(by intros; rfl),?_,address_only payload,map_carrier payload,?_,?_⟩
  · intro c; exact Round150.FragmentOne.bounded _
  · intro c; exact Round150.FragmentOne.valid _
  · intro c H u; simp [det,Round150.FragmentOne.det]
  · intro x; exact (Finset.card_le_univ _).trans (by decide)
  · intro x l u j hj a; rfl
  · intro x u v _
    constructor
    · intro j hj; cases j; simp [coins] at hj
    · intro j hj
      cases j
      · simp [slots] at hj
      · cases ‹Nat› <;> simp [e,ti,Round141.extend]
  · intro x u j
    by_cases h : u 1 = 0 <;> simp [e,run_formula,ti,Round141.extend,h,post,eval,windows,frame]
  · intro j; norm_num

def emptyAnswers : Fin 0 → Round149.AnswerGraph I A Unit A 2 := Fin.elim0
def emptyCoins : Fin 0 → Round149.CoinGraph I A Unit A 2 := Fin.elim0

theorem addressing (payload : A) : Round149.Addressing S (0:A) pre (honest payload)
    emptyAnswers emptyAnswers emptyCoins emptyCoins := by
  refine ⟨(fun t => Fin.elim0 t),(fun t => Fin.elim0 t),(fun t => Fin.elim0 t),(fun t => Fin.elim0 t),?_,?_⟩
  · intro x hx; exact False.elim (safe payload x.2.1 x.1 _ hx)
  · intro x hx; exact False.elim (no_pre payload x.2.1 x.1 _ hx)

theorem bound_instance (payload : A) : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest payload c) (post payload)))) ≤ 4/7 := by
  have b := Round151.actual_hidden_bound S (0:A) 2 2 pre (honest payload) (post payload) det e Prod.fst g
    (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ) coins slots (fun _ => windows) (fun _ => 1)
    (certificate payload) (2/7) (by norm_num) (by intro x u; norm_num)
  have ub := Round149.bad_bound S (0:A) pre (honest payload) emptyAnswers emptyAnswers emptyCoins emptyCoins (addressing payload)
  norm_num at b ub
  exact (b.trans (add_le_add (le_refl _) ub)).trans (by norm_num)

theorem cached_score (payload : A) (H : I → A) (c : Unit → A) (u : Nat → A) :
    Round146.score (HiddenEvent S det) (Round146.cachedGame S H u pre (honest payload c) (post payload)) =
      if u 0 = 1 then (1:ℚ) else 0 := by
  have off : Round146.cachedGame S H u pre (honest payload c) (post payload) =
      Round146.freshGame S H u pre (honest payload c) (post payload) :=
    Round146.Core.off_bad S H u pre (Round146.emptyCode (honest payload c)) (post payload)
      (not_or.mpr ⟨safe payload H c u,no_pre payload H c u⟩)
  rw [off]
  change Round146.score (HiddenEvent S det) (([],()),run S H u (honest payload c),
    eval (complete (Round139.freshCache S (run S H u (honest payload c)).1) H)
      (post payload (run S H u (honest payload c)).2 ())) = _
  by_cases h : u 0 = 0 <;>
    simp [Round146.score,Round146.Core.score,HiddenEvent,run_formula,h,post,eval,
      Round139.Hidden,Round139.freshCache,Round139.cache,put,S,det,Round150.FragmentOne.det,source,frame,eq_comm]

theorem actual_mass (payload : A) : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest payload c) (post payload)))) = 1/8 := by
  have tm (H : I → A) (c : Unit → A) : mean (fun u : Fin 2 → A =>
      Round146.score (HiddenEvent S det) (Round146.cachedGame S H (Round141.extend 0 u) pre (honest payload c) (post payload))) = 1/8 := by
    calc
      _ = mean (fun u : Fin 2 → A => if u 0 = 1 then (1:ℚ) else 0) := by
        apply mean_congr; intro u; simp [cached_score,Round141.extend] <;> rfl
      _ = mean (fun a : A => if a = 1 then (1:ℚ) else 0) := by
        convert coordinate_mean (A := fun _ : Fin 2 => A) (0 : Fin 2)
          (fun a : A => if a = 1 then (1:ℚ) else 0) using 1
        apply mean_congr; intro u; split_ifs <;> rfl
      _ = 1/8 := by norm_num [mean]

  have one (c : Unit → A) := Round146.retained_sampling S (0:A) 2 pre (honest payload c) (post payload)
    (Round150.FragmentOne.bounded _) (Round150.FragmentOne.valid _) (Round146.score (HiddenEvent S det))
  simp only [tm,mean_const] at one
  exact (mean_congr one).trans (mean_const _)

#print axioms run_formula
#print axioms shape_formula
#print axioms safe
#print axioms no_pre
#print axioms address_only
#print axioms map_carrier
#print axioms certificate
#print axioms addressing
#print axioms bound_instance
#print axioms cached_score
#print axioms actual_mass
end AspisRR.Round151.One
