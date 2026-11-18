import AspisRR153Labels

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round153.Bare
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round151 Round150.StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Fin 8
abbrev I := Bool × A
abbrev U := (j : Unit ⊕ Unit) → Alphabet A A Unit Unit j
abbrev X := I → A
def source (salt : A) : I := (false,salt)
def bare (label : A) : I := (true,label)
def S (_ : I) : Prop := False
def pre : Program I A Unit := .done ()
def honest (c : Unit → A) : Round146.Code I A Unit :=
  .ask .renew (source (c ())) (fun _ => .done ())
def post (_ : Option Unit) (_ : Unit) : Program I A Unit := .ask (bare 0) (fun _ => .done ())
def det (_ : Option Unit) (_ : I) : Option A := none
def candidates (i : I) : List A := [i.2]
def windows := kindWindows (J₁ := Unit) (J₂ := Unit) candidates candidates

def E : Round146.CompleteView I A Unit Unit Unit → Prop :=
  LabelWindow candidates (fun v _ => v.2.1.1.map Prod.snd) (fun _ _ => [])

def e : (X × U) ≃ Round149.Space I A Unit A 1 where
  toFun z := ((fun _ => z.2 (.inr ())),z.1,fun _ => z.2 (.inl ()))
  invFun z := (z.2.1,fun j => match j with | .inl _ => z.2.2 0 | .inr _ => z.1 ())
  left_inv z := by apply Prod.ext; rfl; funext j; cases j <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext j; cases j; rfl
    · apply Prod.ext; rfl; funext j; fin_cases j; rfl

def coins (_ : X) (_ : U) : Set Unit := {()}
def slots (_ : X) (_ : U) : Set Nat := {0}
def ci (_ : X) (u : U) : Unit → A := fun _ => u (.inr ())
def ti (_ : X) (u : U) : Nat → A := Round141.extend 0 (fun _ : Fin 1 => u (.inl ()))

theorem run_formula (H : I → A) (c : Unit → A) (u : Nat → A) :
    run S H u (honest c) = ([(source (c ()),u 0)],some ()) := by
  simp [run,Round146.direct_fresh,Round146.run,honest,S]

theorem bounded (c : Unit → A) : Round146.Bounded 1 (honest c) := by
  simp [Round146.Bounded,Round146.Core.Bounded,Round146.lower,honest]
theorem valid (c : Unit → A) : Round146.Valid (honest c) (fun _ => False) := by simp [honest]
theorem coverage (c : Unit → A) (H : I → A) : Coverage S det (honest c) H := by
  intro u; simp [det]
theorem safe (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬Round146.Bad S H u pre (honest c) := by
  simp [Round146.Bad,Round146.Alias,Round146.PreAny,Round146.Core.Alias,
    Round146.Core.PreAny,Round146.Core.event,Round146.lower,honest,pre,eval,Round139.cache]

theorem address_only : Round151.AddressOnly coins slots ci ti (fun _ _ => ()) S id honest := by
  constructor
  · intro x u v _ _ _ _
    refine ⟨by simp [run_formula],?_,?_,?_⟩
    · simp only [Round150.pathShape,run_formula]; simp [trace,honest,S] <;> rfl
    · simp [run_formula,S] <;> rfl
    · intro j hj
      cases j
      · simp [slots] at hj
      · simp [run_formula]
  · intro x u j hj
    have eq : j = 0 := by simpa [slots] using hj
    subst j
    simp [trace,honest,S]

theorem map_carrier (x : X) (u : U) (i : I)
    (hidden : Round139.Hidden S det (run S x (ti x u) (honest (ci x u))).2
      (Round139.freshCache S (run S x (ti x u) (honest (ci x u))).1) i) :
    ∃ j ∈ (Finset.univ : Finset (Unit ⊕ Unit)), u j ∈ windows j i := by
  have read : ∃ a, (i,a) ∈ (run S x (ti x u) (honest (ci x u))).1 := by
    apply (cache_domain _ i).mp
    simpa [Round139.freshCache,S] using hidden.2.1
  obtain ⟨a,read⟩ := read
  simp only [run_formula,List.mem_singleton,Prod.mk.injEq] at read
  have eq : i = source (u (.inr ())) := by simpa [ci] using read.1
  subst i
  exact ⟨.inr (),Finset.mem_univ _,by simp [windows,kindWindows,candidates,source]⟩

theorem certificate : Round151.PathCertificate S (0:A) 1 1 pre honest post det e id
    (fun _ _ => ()) (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ)
    coins slots windows (widths 1 1) := by
  refine ⟨bounded,valid,coverage,(by intros; rfl),?_,?_,(by intros; rfl),?_,address_only,map_carrier,?_,?_⟩
  · intro x; exact (Finset.card_le_univ _).trans (by decide)
  · intro x l u j hj a; rfl
  · intro x u v _
    constructor
    · intro j hj; cases j; simp [coins] at hj
    · intro j hj; cases j
      · simp [slots] at hj
      · simp [e,Round141.extend]
  · intro x u j
    cases j <;> simp [run_formula,post,eval,windows,kindWindows,candidates,widths]
  · intro j; cases j <;> norm_num [widths]

theorem event_cover (x : X) (u : U)
    (event : E (freshView S x (ti x u) pre (honest (ci x u)) post)) :
    ∃ i a, (i,a) ∈ (freshView S x (ti x u) pre (honest (ci x u)) post).2.2.1 ∧
      ∃ j ∈ (Finset.univ : Finset (Unit ⊕ Unit)), u j ∈ windows j i := by
  obtain ⟨k,i,a,label,read,owned,_,window⟩ := event
  have eq : label = u (.inl ()) := by simpa [freshView,run_formula,ti,Round141.extend] using owned
  exact ⟨i,a,List.mem_of_getElem? read,.inl (),Finset.mem_univ _,by simpa [windows,kindWindows,eq] using window⟩

def emptyAnswers : Fin 0 → Round149.AnswerGraph I A Unit A 1 := Fin.elim0
def emptyCoins : Fin 0 → Round149.CoinGraph I A Unit A 1 := Fin.elim0

theorem addressing : Round149.Addressing S (0:A) pre honest
    emptyAnswers emptyAnswers emptyCoins emptyCoins := by
  refine ⟨(fun t => Fin.elim0 t),(fun t => Fin.elim0 t),(fun t => Fin.elim0 t),(fun t => Fin.elim0 t),?_,?_⟩
  · intro x hx; exact False.elim (safe x.2.1 x.1 _ (Or.inl hx))
  · intro x hx; exact False.elim (safe x.2.1 x.1 _ (Or.inr hx))

theorem bound_instance : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score E (Round146.actual H pre (honest c) post))) ≤ 2/7 := by
  have b := composed_event_two_kind_bound S (0:A) 1 1 1 1 1 1 pre honest post det e id
    (fun _ _ => ()) (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ) coins slots windows E
    certificate event_cover (by intro x u; exact (by decide : leftCount (Finset.univ : Finset (Unit ⊕ Unit)) ≤ 1))
    (by intro x u; exact (by decide : rightCount (Finset.univ : Finset (Unit ⊕ Unit)) ≤ 1))
    (by norm_num) (by norm_num) emptyAnswers emptyAnswers emptyCoins emptyCoins addressing
  norm_num at b
  exact b

theorem event_iff (v : Round146.CompleteView I A Unit Unit Unit) :
    E v ↔ ∃ i a label, (i,a) ∈ v.2.2.1 ∧ label ∈ v.2.1.1.map Prod.snd ∧ label ∈ candidates i := by
  constructor
  · rintro ⟨k,i,a,l,h,ho,_,hw⟩; exact ⟨i,a,l,List.mem_of_getElem? h,ho,hw⟩
  · rintro ⟨i,a,l,h,ho,hw⟩
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp h
    exact ⟨k,i,a,l,hk,ho,by simp,hw⟩

theorem cached_score (H : I → A) (c : Unit → A) (u : Nat → A) :
    Round146.score E (Round146.cachedGame S H u pre (honest c) post) =
      if u 0 = 0 then (1:ℚ) else 0 := by
  rw [off_bad_view S H u pre (honest c) post (safe H c u)]
  simp [Round146.score,Round146.Core.score,event_iff,freshView,run_formula,pre,post,eval,candidates,bare,eq_comm]

theorem actual_mass : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score E (Round146.actual H pre (honest c) post))) = 1/8 := by
  have one (c : Unit → A) := Round146.retained_sampling S (0:A) 1 pre (honest c) post
    (bounded c) (valid c) (Round146.score E)
  have tape (H : I → A) (c : Unit → A) : mean (fun u : Fin 1 → A =>
      Round146.score E (Round146.cachedGame S H (Round141.extend 0 u) pre (honest c) post)) = 1/8 := by
    simp only [cached_score]
    have coord := coordinate_mean (A := fun _ : Fin 1 => A) (0 : Fin 1)
      (fun a : A => if a = 0 then (1:ℚ) else 0)
    calc
      _ = mean (fun u : Fin 1 → A => if u 0 = 0 then (1:ℚ) else 0) := by
        apply mean_congr; intro u; simp [Round141.extend] <;> rfl
      _ = mean (fun a : A => if a = 0 then (1:ℚ) else 0) := coord
      _ = 1/8 := by norm_num [mean]
  simp only [tape,mean_const] at one
  exact (mean_congr one).trans (mean_const _)

theorem no_hidden_address (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬ HiddenEvent S det (freshView S H u pre (honest c) post) := by
  simp [HiddenEvent,freshView,run_formula,pre,post,eval,Round139.Hidden,
    Round139.freshCache,Round139.cache,put,S,source,bare,det]

theorem evaluated :
    mean (fun c : Unit → A => mean (fun H : I → A => Round146.score E (Round146.actual H pre (honest c) post))) = 1/8 ∧
    (1*(1*1/(8-1)+1*1/(8-1)):ℚ) = 2/7 ∧ ((0+0)/8:ℚ) = 0 ∧
    ((0+0)/8:ℚ) = 0 ∧ (1/8:ℚ) > 0 ∧ (1/8:ℚ) ≤ 2/7 :=
  ⟨actual_mass,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

#print axioms certificate
#print axioms event_cover
#print axioms addressing
#print axioms bound_instance
#print axioms cached_score
#print axioms actual_mass
#print axioms no_hidden_address
#print axioms evaluated
end AspisRR.Round153.Bare
