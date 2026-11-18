import AspisRR153Labels

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection Round151
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O R Z C K X L J : Type} [DecidableEq I]
variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
variable [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
variable {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)] [∀ j, DecidableEq (Alph j)]


/-- The requested replacement, verbatim at the level of structural clauses.
This predicate is insufficient: the counterexample below satisfies it. -/
def EventOnlyCertificate (S : I → Prop) (default : A) (n P : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (E : Round146.CompleteView I A R O Z → Prop)
    (e : (X × ((j : J) → Alph j)) ≃ Round149.Space I A C K n) (H : X → I → A)
    (g : X → ((j : J) → Alph j) → L)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat) : Prop :=
  (∀ c, Round146.Bounded n (p c)) ∧
  (∀ c, Round146.Valid (p c) (fun _ => False)) ∧
  (∀ c h, Coverage S det (p c) h) ∧
  (∀ x u, (e (x,u)).2.1 = H x) ∧
  (∀ x, (Round150.classes (g x)).card ≤ P) ∧
  (∀ x l, Stable (ext x l)) ∧
  (∀ x u, ext x (g x u) u = actual x u) ∧
  (∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
    Round141.SameRest (coins x u) (slots x u) (e (x,u)).1 (e (x,v)).1
      (Round141.extend default (e (x,u)).2.2) (Round141.extend default (e (x,v)).2.2)) ∧
  AddressOnly coins slots (fun x u => (e (x,u)).1)
    (fun x u => Round141.extend default (e (x,u)).2.2) g S H p ∧
  (∀ x u, E (freshView S (H x) (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post) →
    ∃ i a, (i,a) ∈ (freshView S (H x) (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post).2.2.1 ∧
      ∃ j ∈ actual x u, u j ∈ windows j i) ∧
  (∀ x u j, ((eval (Round139.programmed det
    (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2 (H x))
    (post (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2
      (eval (H x) pre).2)).1.flatMap (fun r => windows j r.1)).length ≤ W j) ∧
  (∀ j, W j < Fintype.card (Alph j))

end AspisRR.Round153

namespace AspisRR.Round153.Obstruction
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round151 Round150.StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Fin 8
abbrev I := Option A
abbrev X := (Fin 0 → A) × (I → A)
def S (_ : I) : Prop := False
def pre : Program I A Unit := .done ()
def honest (_ : Fin 0 → A) : Round146.Code I A Unit := .ask .renew none (fun _ => .done ())
def post (_ : Option Unit) (_ : Unit) : Program I A Unit :=
  .ask none (fun label => .ask (some label) (fun _ => .done ()))
def det (_ : Option Unit) (_ : I) : Option A := none
def candidates : I → List A | none => [] | some label => [label]
def E : Round146.CompleteView I A Unit Unit Unit → Prop :=
  LabelWindow candidates (fun v _ => v.2.1.1.map Prod.snd) (fun _ _ => [])
def e : (X × (Fin 1 → A)) ≃ Round149.Space I A (Fin 0) A 1 where
  toFun z := (z.1.1,z.1.2,z.2)
  invFun z := ((z.1,z.2.1),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
def coins (_ : X) (_ : Fin 1 → A) : Set (Fin 0) := ∅
def slots (_ : X) (_ : Fin 1 → A) : Set Nat := {0}
def ti (_ : X) (u : Fin 1 → A) : Nat → A := Round141.extend 0 u

theorem run_formula (H : I → A) (c : Fin 0 → A) (u : Nat → A) :
    run S H u (honest c) = ([(none,u 0)],some ()) := by
  simp [run,Round146.direct_fresh,Round146.run,honest,S]

theorem event_iff (v : Round146.CompleteView I A Unit Unit Unit) :
    E v ↔ ∃ i a label, (i,a) ∈ v.2.2.1 ∧ label ∈ v.2.1.1.map Prod.snd ∧ label ∈ candidates i := by
  constructor
  · rintro ⟨k,i,a,l,h,ho,_,hw⟩; exact ⟨i,a,l,List.mem_of_getElem? h,ho,hw⟩
  · rintro ⟨i,a,l,h,ho,hw⟩
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp h
    exact ⟨k,i,a,l,hk,ho,by simp,hw⟩

theorem safe (H : I → A) (c : Fin 0 → A) (u : Nat → A) :
    ¬Round146.Bad S H u pre (honest c) := by
  simp [Round146.Bad,Round146.Alias,Round146.PreAny,Round146.Core.Alias,
    Round146.Core.PreAny,Round146.Core.event,Round146.lower,honest,pre,eval,Round139.cache]

theorem fresh_event (H : I → A) (c : Fin 0 → A) (u : Nat → A) :
    E (freshView S H u pre (honest c) post) := by
  rw [event_iff]
  refine ⟨some (u 0),H (some (u 0)),u 0,?_,?_,by simp [candidates]⟩
  · simp [freshView,run_formula,post,pre,eval,complete,Round139.freshCache,
      Round139.cache,put,S]
  · simp [freshView,run_formula]

theorem requested_certificate : EventOnlyCertificate S (0:A) 1 1 pre honest post det E e Prod.snd
    (fun _ _ => ()) (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ)
    coins slots (fun _ => candidates) (fun _ => 1) := by
  refine ⟨?_,?_,?_,(by intros; rfl),?_,?_,(by intros; rfl),?_,?_,?_,?_,?_⟩
  · intro c; simp [Round146.Bounded,Round146.Core.Bounded,Round146.lower,honest]
  · intro c; simp [honest]
  · intro c H u; simp [det]
  · intro x; exact (Finset.card_le_univ _).trans (by decide)
  · intro x l u j hj a; rfl
  · intro x u v _
    constructor
    · intro j; exact Fin.elim0 j
    · intro j hj; cases j
      · simp [slots] at hj
      · simp [e,Round141.extend]
  · constructor
    · intro x u v _ _ _ _
      refine ⟨by simp [run_formula],?_,?_,?_⟩
      · simp only [Round150.pathShape,run_formula]; simp [trace,honest,S] <;> rfl
      · simp [run_formula,S] <;> rfl
      · intro j hj; cases j
        · simp [slots] at hj
        · simp [run_formula]
    · intro x u j hj
      have eq : j = 0 := by simpa [slots] using hj
      subst j
      simp [trace,honest,S]
  · intro x u event
    obtain ⟨k,i,a,l,read,owned,_,window⟩ := event
    have eq : l = u 0 := by simpa [freshView,run_formula,e,Round141.extend] using owned
    exact ⟨i,a,List.mem_of_getElem? read,0,Finset.mem_univ _,by simpa only [eq] using window⟩
  · intro x u j
    simp [run_formula,det,Round139.programmed,post,pre,eval,candidates]
  · intro j; norm_num

theorem uncovered_first_touch (H : I → A) (c : Fin 0 → A) (u : Nat → A) :
    Round139.Hidden S det (run S H u (honest c)).2
      (Round139.freshCache S (run S H u (honest c)).1) none ∧
    ¬ ∃ j : Fin 1, u 0 ∈ candidates none := by
  simp [run_formula,Round139.Hidden,Round139.freshCache,Round139.cache,put,S,det,candidates]

theorem actual_event (H : I → A) (c : Fin 0 → A) :
    E (Round146.actual H pre (honest c) post) := by
  rw [event_iff,Round146.actual_plain]
  refine ⟨some (H none),H (some (H none)),H none,?_,?_,by simp [candidates]⟩
  · simp [Round143.actual,Round146.erase,honest,pre,post,eval]
  · simp [Round143.actual,Round146.erase,honest,pre,post,eval]

theorem numerical_failure :
    mean (fun c : Fin 0 → A => mean (fun H : I → A => Round146.score E (Round146.actual H pre (honest c) post))) = 1 ∧
    Round149.mass (fun q : Round149.Space I A (Fin 0) A 1 =>
      Round146.Bad S q.2.1 (Round141.extend 0 q.2.2) pre (honest q.1)) = 0 ∧
    (1*(1*1/(8-1))+0:ℚ) = 1/7 ∧ ¬((1:ℚ) ≤ 1/7) := by
  refine ⟨?_,?_,by norm_num,by norm_num⟩
  · simp only [Round146.score,Round146.Core.score,if_pos (actual_event _ _),mean_const]
  · unfold Round149.mass
    simp only [safe,Round146.score,Round146.Core.score,ite_false,mean_const]

#print axioms fresh_event
#print axioms requested_certificate
#print axioms uncovered_first_touch
#print axioms actual_event
#print axioms numerical_failure
end AspisRR.Round153.Obstruction
