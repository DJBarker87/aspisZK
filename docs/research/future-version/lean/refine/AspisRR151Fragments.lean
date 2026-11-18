import AspisRR151Bounds
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151.Fragments
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Fin 4
abbrev I := A ⊕ (A ⊕ (A × A))
def source (seed : A) : I := .inl seed
def saltSource (seed : A) : I := .inr (.inl seed)
def leaf (payload salt : A) : I := .inr (.inr (payload,salt))
def S (_ : I) : Prop := False
/-- false is fixture (ii); true is fixture (iii), comparing t to rest. -/
def target (joint : Bool) (payload : A) : A := if joint then payload else 0

def honest (joint : Bool) (c : Fin 2 → A) : Round146.Code I A (Bool × A) :=
  .ask .renew (source (c 0)) (fun t => if t = target joint (c 1) then .done (false,c 1) else
    .ask .renew (saltSource (c 0)) (fun s =>
    .ask .renew (leaf (c 1) s) (fun _ => .done (true,c 1))))
def pre : Program I A Unit := .done ()
def post (pi : Option (Bool × A)) (_ : Unit) : Program I A Unit :=
  match pi with
  | some (true,payload) => .ask (leaf payload 0) (fun _ => .done ())
  | _ => .done ()
def det (_ : Option (Bool × A)) (_ : I) : Option A := none

theorem run_formula (joint : Bool) (H : I → A) (c : Fin 2 → A) (u : Nat → A) :
    run S H u (honest joint c) = if u 0 = target joint (c 1) then
      ([(source (c 0),u 0)],some (false,c 1)) else
      ([(source (c 0),u 0),(saltSource (c 0),u 1),(leaf (c 1) (u 1),u 2)],some (true,c 1)) := by
  by_cases h : u 0 = target joint (c 1) <;>
    simp [run,Round146.direct_fresh,Round146.run,honest,S,h]

theorem safe (joint : Bool) (H : I → A) (c : Fin 2 → A) (u : Nat → A) :
    ¬Round146.Alias S H u (honest joint c) := by
  by_cases h : u 0 = target joint (c 1) <;>
    simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,Round146.lower,
      honest,S,h,put,source,saltSource,leaf]
theorem no_pre (joint : Bool) (H : I → A) (c : Fin 2 → A) (u : Nat → A) :
    ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u (honest joint c) := by
  by_cases h : u 0 = target joint (c 1) <;>
    simp [Round146.PreAny,Round146.Core.PreAny,Round146.Core.event,Round146.lower,
      honest,S,h,pre,eval,Round139.cache]
theorem valid (joint : Bool) (c : Fin 2 → A) : Round146.Valid (honest joint c) (fun _ => False) := by
  simp [Round146.Valid,Round146.Core.Valid,Round146.lower,honest]
  intro t; split_ifs <;> simp [Round146.lower,Round146.Core.Valid]
theorem bounded (joint : Bool) (c : Fin 2 → A) : Round146.Bounded 3 (honest joint c) := by
  simp [Round146.Bounded,Round146.Core.Bounded,Round146.lower,honest]
  intro t; split_ifs <;> simp [Round146.lower,Round146.Core.Bounded]
theorem coverage (joint : Bool) (c : Fin 2 → A) (H : I → A) : Coverage S det (honest joint c) H := by
  intro u; simp [det]

abbrev J := Fin 3 ⊕ Unit
abbrev Sample := (j : J) → Alphabet A A (Fin 3) Unit j
abbrev X := (I → A) × A

def e : (X × Sample) ≃ Round149.Space I A (Fin 2) A 3 where
  toFun z := (![z.2 (.inr ()),z.1.2],z.1.1,fun j => z.2 (.inl j))
  invFun z := ((z.2.1,z.1 1),fun j => match j with | .inl j => z.2.2 j | .inr _ => z.1 0)
  left_inv z := by apply Prod.ext; apply Prod.ext <;> rfl; funext j; cases j <;> rfl
  right_inv z := by apply Prod.ext; funext j; fin_cases j <;> rfl; rfl

def ci (x : X) (u : Sample) : Fin 2 → A := ![u (.inr ()),x.2]
def ti (_ : X) (u : Sample) : Nat → A := Round141.extend 0 (fun j => u (.inl j))
def g (joint : Bool) (x : X) (u : Sample) : Bool := decide (u (.inl 0) = target joint x.2)
def actual (joint : Bool) (x : X) (u : Sample) : Finset J :=
  {.inr (),if u (.inl 0) = target joint x.2 then .inl 0 else .inl 1}
def ext (_ : X) (stop : Bool) (_ : Sample) : Finset J := {.inr (),if stop then .inl 0 else .inl 1}
def coins (_ : X) (_ : Sample) : Set (Fin 2) := {0}
def slots (joint : Bool) (x : X) (u : Sample) : Set Nat := {if u (.inl 0) = target joint x.2 then 0 else 1}
def wa : I → List A | .inr (.inr (_,s)) => [s] | _ => []
def wk : I → List A | .inl s => [s] | .inr (.inl s) => [s] | _ => []
def windows (j : J) : I → List (Alphabet A A (Fin 3) Unit j) :=
  match j with | .inl _ => wa | .inr _ => wk

theorem stable (x : X) (l : Bool) : Stable (ext x l) := by intro u j hj a; rfl
theorem agree (joint : Bool) (x : X) (u : Sample) : ext x (g joint x u) u = actual joint x u := by
  by_cases h : u (.inl 0) = target joint x.2 <;> simp [ext,g,actual,h]
theorem sizes (joint : Bool) (x : X) (u : Sample) :
    leftCount (actual joint x u) = 1 ∧ rightCount (actual joint x u) = 1 := by
  by_cases h : u (.inl 0) = target joint x.2 <;> simp [actual,h,leftCount,rightCount] <;> decide
theorem count (joint : Bool) (x : X) : (Round150.classes (g joint x)).card ≤ 2 :=
  (Finset.card_le_univ _).trans (by decide)

theorem split (joint : Bool) (x : X) (u v : Sample)
    (rest : ∀ j, j ∉ actual joint x u → v j = u j) :
    Round141.SameRest (coins x u) (slots joint x u) (ci x u) (ci x v) (ti x u) (ti x v) := by
  constructor
  · intro j hj; fin_cases j
    · simp [coins] at hj
    · rfl
  · intro j hj
    match j with
    | 0 =>
      have ne : (.inl 0 : J) ∉ actual joint x u := by
        by_cases h : u (.inl 0) = target joint x.2 <;> simpa [actual,slots,h] using hj
      simpa [ti,Round141.extend] using (rest _ ne).symm
    | 1 =>
      have ne : (.inl 1 : J) ∉ actual joint x u := by
        by_cases h : u (.inl 0) = target joint x.2 <;> simpa [actual,slots,h] using hj
      simpa [ti,Round141.extend] using (rest _ ne).symm
    | 2 =>
      have ne : (.inl 2 : J) ∉ actual joint x u := by
        by_cases h : u (.inl 0) = target joint x.2 <;> simp [actual,h]
      simpa [ti,Round141.extend] using (rest _ ne).symm
    | j+3 => simp [ti,Round141.extend]

theorem shape_formula (joint : Bool) (H : I → A) (c : Fin 2 → A) (u : Nat → A) :
    Round150.pathShape S H u (honest joint c) = if u 0 = target joint (c 1) then
      (1,[Round146.Mode.renew]) else (3,[.renew,.renew,.renew]) := by
  simp only [Round150.pathShape,run_formula]
  by_cases h : u 0 = target joint (c 1) <;> simp [h,trace,honest,S]

theorem address_only (joint : Bool) : AddressOnly coins (slots joint) ci ti (g joint) S Prod.fst (honest joint) := by
  constructor
  · intro x u v hg rest _ _
    have guard : (u (.inl 0) = target joint x.2 ↔ v (.inl 0) = target joint x.2) := by simpa [g] using hg
    by_cases h : u (.inl 0) = target joint x.2
    · have hv := guard.mp h
      refine ⟨by simp [run_formula,ci,ti,Round141.extend,h,hv],?_,?_,?_⟩
      · simp [shape_formula,ci,ti,Round141.extend,h,hv]
      · simp [run_formula,ci,ti,Round141.extend,h,hv,S] <;> repeat' constructor
      · intro j hj; cases j
        · simp [slots,h] at hj
        · simp [run_formula,ci,ti,Round141.extend,h,hv]
    · have hv : v (.inl 0) ≠ target joint x.2 := fun hh => h (guard.mpr hh)
      have h0 := rest.2 0 (by simp [slots,h])
      have h2 := rest.2 2 (by simp [slots,h])
      refine ⟨by simp [run_formula,ci,ti,Round141.extend,h,hv],?_,?_,?_⟩
      · simp [shape_formula,ci,ti,Round141.extend,h,hv]
      · simp [run_formula,ci,ti,Round141.extend,h,hv,S] <;> repeat' constructor
      · intro j hj
        match j with
        | 0 => simpa [run_formula,ci,ti,Round141.extend,h,hv] using h0
        | 1 => simp [slots,h] at hj
        | 2 => simpa [run_formula,ci,ti,Round141.extend,h,hv] using h2
        | j+3 => simp [run_formula,ci,ti,Round141.extend,h,hv]
  · intro x u j hj
    by_cases h : u (.inl 0) = target joint x.2 <;>
      simp [slots,h] at hj <;> subst j <;> simp [trace,honest,ci,ti,Round141.extend,S,h]

theorem window_map (joint : Bool) (x : X) (u : Sample) (i : I)
    (hi : Round139.Hidden S det (run S x.1 (ti x u) (honest joint (ci x u))).2
      (Round139.freshCache S (run S x.1 (ti x u) (honest joint (ci x u))).1) i) :
    ∃ j ∈ actual joint x u, u j ∈ windows j i := by
  have read : ∃ a, (i,a) ∈ (run S x.1 (ti x u) (honest joint (ci x u))).1 := by
    apply (cache_domain _ i).mp
    simpa [Round139.freshCache,S] using hi.2.1
  obtain ⟨a,read⟩ := read
  by_cases h : u (.inl 0) = target joint x.2
  · simp [run_formula,ci,ti,Round141.extend,h] at read
    obtain ⟨rfl,_⟩ := read
    exact ⟨.inr (),by simp [actual],by simp [windows,wk,source]⟩
  · simp [run_formula,ci,ti,Round141.extend,h] at read
    rcases read with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨.inr (),by simp [actual],by simp [windows,wk,source]⟩
    · exact ⟨.inr (),by simp [actual],by simp [windows,wk,saltSource]⟩
    · exact ⟨.inl 1,by simp [actual,h],by simp [windows,wa,leaf]⟩

theorem budget (joint : Bool) (x : X) (u : Sample) (j : J) :
    ((eval (Round139.programmed det (run S x.1 (ti x u) (honest joint (ci x u))).2 x.1)
      (post (run S x.1 (ti x u) (honest joint (ci x u))).2 (eval x.1 pre).2)).1.flatMap
      (fun r => windows j r.1)).length ≤ widths 1 0 j := by
  by_cases h : u (.inl 0) = target joint x.2 <;> cases j <;>
    simp [run_formula,ci,ti,Round141.extend,h,post,pre,eval,windows,wa,wk,leaf,widths]

def emptyAnswers : Fin 0 → Round149.AnswerGraph I A (Fin 2) A 3 := Fin.elim0
def emptyCoins : Fin 0 → Round149.CoinGraph I A (Fin 2) A 3 := Fin.elim0

theorem addressing (joint : Bool) : Round149.Addressing S (0:A) pre (honest joint)
    emptyAnswers emptyAnswers emptyCoins emptyCoins := by
  refine ⟨(fun t => Fin.elim0 t),(fun t => Fin.elim0 t),(fun t => Fin.elim0 t),(fun t => Fin.elim0 t),?_,?_⟩
  · intro x hx; exact False.elim (safe joint x.2.1 x.1 _ hx)
  · intro x hx; exact False.elim (no_pre joint x.2.1 x.1 _ hx)

theorem joint_satisfier (joint : Bool) : PathCertificate S (0:A) 3 2 pre (honest joint) post det e Prod.fst
    (g joint) (actual joint) ext coins (slots joint) windows (widths 1 0) := by
  refine ⟨bounded joint,valid joint,coverage joint,(fun _ _ => rfl),count joint,stable,agree joint,
    split joint,address_only joint,window_map joint,budget joint,?_⟩
  intro j; cases j <;> norm_num [widths,Alphabet,alphabetFinite]

theorem bound_instance (joint : Bool) : mean (fun c : Fin 2 → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest joint c) post))) ≤ 2/3 := by
  have b := composed_hidden_two_kind_bound S (0:A) 3 2 1 1 1 0 pre (honest joint) post det e Prod.fst
    (g joint) (actual joint) ext coins (slots joint) windows (joint_satisfier joint)
    (fun x u => (sizes joint x u).1.le) (fun x u => (sizes joint x u).2.le)
    (by norm_num) (by norm_num) emptyAnswers emptyAnswers emptyCoins emptyCoins (addressing joint)
  norm_num at b ⊢
  exact b

/-- Neither rest-only nor block-only: the stopping guard changes with each. -/
theorem jointly_dependent :
    g true ((fun _ => 0),0) (e.symm (![0,0],(fun _ => 0),fun _ => 0)).2 ≠
      g true ((fun _ => 0),1) (e.symm (![0,0],(fun _ => 0),fun _ => 0)).2 ∧
    g true ((fun _ => 0),0) (e.symm (![0,0],(fun _ => 0),fun _ => 0)).2 ≠
      g true ((fun _ => 0),0) (e.symm (![0,0],(fun _ => 0),fun _ => 1)).2 := by
  norm_num [g,e,target]

#print axioms run_formula
#print axioms safe
#print axioms no_pre
#print axioms valid
#print axioms bounded
#print axioms coverage
#print axioms e
#print axioms stable
#print axioms agree
#print axioms sizes
#print axioms count
#print axioms split
#print axioms shape_formula
#print axioms address_only
#print axioms window_map
#print axioms budget
#print axioms addressing
#print axioms joint_satisfier
#print axioms bound_instance
#print axioms jointly_dependent
end AspisRR.Round151.Fragments
