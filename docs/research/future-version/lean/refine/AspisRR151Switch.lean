import AspisRR150SelectionEvidence
import AspisRR151Bounds
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151.Switch
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Fin 4
abbrev I := A ⊕ ((Bool × A) ⊕ (Bool × A))
inductive Public where
  | stop
  | go (t salt answer : A)
  deriving DecidableEq

def source (seed : A) : I := .inl seed
def saltSource (b : Bool) (seed : A) : I := .inr (.inl (b,seed))
def leaf (b : Bool) (s : A) : I := .inr (.inr (b,s))
def q (t : A) : Bool := decide (t ≠ 1)
def S (_ : I) : Prop := False

def honest (c : Unit → A) : Round146.Code I A Public :=
  .ask .renew (source (c ())) (fun t => if t = 0 then .done .stop else
    .ask .renew (saltSource false (c ())) (fun s₀ =>
    .ask .renew (saltSource true (c ())) (fun s₁ =>
    .ask .renew (leaf false s₀) (fun a₀ =>
    .ask .renew (leaf true s₁) (fun a₁ =>
      .done (.go t (if q t then s₁ else s₀) (if q t then a₁ else a₀))))))
def pre : Program I A Unit := .done ()
def post (pi : Option Public) (_ : Unit) : Program I A Unit :=
  match pi with
  | some (.go t _ _) => .ask (leaf (!(q t)) 0) (fun _ => .done ())
  | _ => .done ()
def det (pi : Option Public) (i : I) : Option A :=
  match pi with
  | some (.go t s a) => if i = leaf (q t) s then some a else none
  | _ => none

theorem run_formula (H : I → A) (c : Unit → A) (u : Nat → A) :
    run S H u (honest c) = if u 0 = 0 then ([(source (c ()),u 0)],some Public.stop) else
      ([(source (c ()),u 0),(saltSource false (c ()),u 1),(saltSource true (c ()),u 2),
        (leaf false (u 1),u 3),(leaf true (u 2),u 4)],
        some (.go (u 0) (if q (u 0) then u 2 else u 1) (if q (u 0) then u 4 else u 3))) := by
  by_cases h : u 0 = 0 <;>
    simp [run,Round146.direct_fresh,Round146.run,honest,S,h]

theorem safe (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬Round146.Alias S H u (honest c) := by
  by_cases h : u 0 = 0 <;>
    simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,
      Round146.lower,honest,S,source,saltSource,leaf,put,h]

theorem no_pre (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u (honest c) := by
  by_cases h : u 0 = 0 <;>
    simp [Round146.PreAny,Round146.Core.PreAny,Round146.Core.event,
      Round146.lower,honest,S,source,saltSource,leaf,put,h,pre,eval,Round139.cache]

theorem bounded (c : Unit → A) : Round146.Bounded 5 (honest c) := by
  simp [Round146.Bounded,Round146.Core.Bounded,Round146.lower,honest]
  intro t; split_ifs <;> simp [Round146.lower,Round146.Core.Bounded]
theorem valid (c : Unit → A) : Round146.Valid (honest c) (fun _ => False) := by
  simp [Round146.Valid,Round146.Core.Valid,Round146.lower,honest]
  intro t; split_ifs <;> simp [Round146.lower,Round146.Core.Valid]

theorem coverage (c : Unit → A) (H : I → A) : Coverage S det (honest c) H := by
  intro u
  change (∀ i a, det (run S H u (honest c)).2 i = some a →
    ¬S i ∧ (i,a) ∈ (run S H u (honest c)).1) ∧ _
  by_cases h : u 0 = 0
  · simp [run_formula,h,det]
  · cases hq : q (u 0) <;> simp [run_formula,h,det,hq,S]
    all_goals constructor
    all_goals intro i
    all_goals simp only [leaf,Sum.inr.injEq,Prod.mk.injEq]
    all_goals aesop

def emptyAnswers : Fin 0 → Round149.AnswerGraph I A Unit A 5 := Fin.elim0
def emptyCoins : Fin 0 → Round149.CoinGraph I A Unit A 5 := Fin.elim0

theorem addressing : Round149.Addressing S (0:A) pre honest
    emptyAnswers emptyAnswers emptyCoins emptyCoins := by
  refine ⟨(fun t => Fin.elim0 t),(fun t => Fin.elim0 t),
    (fun t => Fin.elim0 t),(fun t => Fin.elim0 t),?_,?_⟩
  · intro x hx; exact False.elim (safe x.2.1 x.1 _ hx)
  · intro x hx; exact False.elim (no_pre x.2.1 x.1 _ hx)

theorem bad_mass : Round149.mass (fun x : Round149.Space I A Unit A 5 =>
    Round146.Bad S x.2.1 (Round141.extend 0 x.2.2) pre (honest x.1)) = 0 := by
  have off (x : Round149.Space I A Unit A 5) :
      ¬Round146.Bad S x.2.1 (Round141.extend 0 x.2.2) pre (honest x.1) := by
    exact not_or.mpr ⟨safe _ _ _,no_pre _ _ _⟩
  simp [Round149.mass,off,mean_const]

#print axioms run_formula
#print axioms safe
#print axioms no_pre
#print axioms bounded
#print axioms valid
#print axioms coverage
#print axioms addressing
#print axioms bad_mass
end AspisRR.Round151.Switch
