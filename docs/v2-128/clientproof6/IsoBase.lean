import SplitEquiv

noncomputable section
namespace V2.ClientProof.Iso
open Aeneas Aeneas.Std Result

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

universe u v w z u1 u2

/-! ## Core Relational Combinators -/

def RelResult {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (x : Result A1) (y : Result A2) : Prop :=
  match x.match, y.match with
  | .ok a1, .ok a2 => R a1 a2
  | .vis e1 _, .vis e2 _ => e1 = e2
  | .div, .div => True
  | _, _ => False

def Refines {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (x : Result A1) (y : Result A2) : Prop :=
  match x.match, y.match with
  | .div, _ => True
  | .ok a1, .ok a2 => R a1 a2
  | .vis e1 _, .vis e2 _ => e1 = e2
  | _, _ => False

theorem relResult_iff_refines {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (x : Result A1) (y : Result A2) :
    RelResult R x y ↔ Refines R x y ∧ Refines (fun b a => R a b) y x := by
  unfold RelResult Refines
  cases x.match <;> cases y.match <;> simp [eq_comm]

theorem relResult_ok {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {a1 : A1} {a2 : A2} (h : R a1 a2) :
    RelResult R (.ok a1) (.ok a2) := by
  simp [RelResult, Result.match.ok, h]

theorem relResult_lift {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {a1 : A1} {a2 : A2} (h : R a1 a2) :
    RelResult R (lift a1) (lift a2) :=
  relResult_ok h

theorem relResult_bind {A1 : Type u} {A2 : Type v} {B1 : Type w} {B2 : Type z}
    {RA : A1 → A2 → Prop} {RB : B1 → B2 → Prop}
    {x1 : Result A1} {x2 : Result A2} (hx : RelResult RA x1 x2)
    {k1 : A1 → Result B1} {k2 : A2 → Result B2}
    (hk : ∀ a1 a2, RA a1 a2 → RelResult RB (k1 a1) (k2 a2)) :
    RelResult RB (Std.bind x1 k1) (Std.bind x2 k2) := by
  cases x1 with
  | div =>
    cases x2 with
    | div => simp [RelResult, bind_div, Result.match.div]
    | _ => simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hx
  | vis e1 f1 =>
    cases x2 with
    | vis e2 f2 =>
      simp only [RelResult, Result.match.vis] at hx
      subst hx
      simp [RelResult, bind_vis, Result.match.vis]
    | _ => simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hx
  | ret a1 =>
    cases x2 with
    | ret a2 =>
      simp only [RelResult, Result.match.ok] at hx
      simp only [bind_ok]
      exact hk a1 a2 hx
    | _ => simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hx

theorem relResult_massert (p1 p2 : Prop) (hp : p1 ↔ p2)
    (d1 : Decidable p1) (d2 : Decidable p2) (_ : p1 ↔ p2) :
    RelResult Eq (@massert p1 d1) (@massert p2 d2) := by
  unfold massert
  by_cases h1 : p1
  · have h2 : p2 := hp.mp h1
    simp [h1, h2, RelResult, Result.match.ok]
  · have h2 : ¬p2 := fun h => h1 (hp.mpr h)
    simp [h1, h2, RelResult, Result.fail, Result.match.vis]

def RelLoopCF {A1 : Type u} {A2 : Type v} {B1 : Type w} {B2 : Type z}
    (RA : A1 → A2 → Prop) (RB : B1 → B2 → Prop) :
    ControlFlow A1 B1 → ControlFlow A2 B2 → Prop
  | .cont a1, .cont a2 => RA a1 a2
  | .done b1, .done b2 => RB b1 b2
  | _, _ => False

private theorem admissible_refines {B1 : Type w} {B2 : Type z}
    (RB : B1 → B2 → Prop) (y : Result B2) :
    Lean.Order.admissible (fun (r : Result B1) => Refines RB r y) := by
  intro c hc hAll
  have h1 : ∀ (c : Aeneas.Data.Coinductive.ITree RustEffect B1 → Prop)
      (hc : Lean.Order.chain c),
      (∀ x, c x → Refines RB (by unfold Result; exact x) y) →
      Refines RB (by unfold Result; exact Lean.Order.CCPO.csup hc) y := by
    intro c' hc' hAll'
    generalize hEq : Lean.Order.CCPO.csup hc' = t
    cases t using Aeneas.Data.Coinductive.ITree.cases with
    | div =>
      have : (by unfold Result; exact Aeneas.Data.Coinductive.ITree.div : Result B1) = Result.div := by
        unfold Result Result.div; rfl
      rw [this]; simp [Refines, Result.match.div]
    | ret a1 =>
      exact hAll' _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc' hEq)
    | vis e1 k1 =>
      obtain ⟨k0, hmem⟩ := Aeneas.Data.Coinductive.ITree.csup_vis_mem hc' hEq
      have h0 := hAll' _ hmem
      unfold Refines at h0 ⊢
      have hvis : ∀ k : RustEffect.O e1 → Aeneas.Data.Coinductive.ITree RustEffect B1,
          (by unfold Result; exact Aeneas.Data.Coinductive.ITree.vis e1 k : Result B1) =
          Result.vis e1 (fun o => by unfold Result; exact k o) := by
        intro k; unfold Result Result.vis; rfl
      rw [hvis] at h0 ⊢
      simp only [Result.match.vis] at h0 ⊢
      cases hy : y.match <;> rw [hy] at h0 <;> exact h0
  unfold Result at c hc hAll ⊢
  exact h1 c hc hAll

private theorem refines_loop_left {A1 : Type u} {A2 : Type v} {B1 : Type w} {B2 : Type z}
    (RA : A1 → A2 → Prop) (RB : B1 → B2 → Prop)
    (b1 : A1 → Result (ControlFlow A1 B1))
    (b2 : A2 → Result (ControlFlow A2 B2))
    (hb : ∀ a1 a2, RA a1 a2 → RelResult (RelLoopCF RA RB) (b1 a1) (b2 a2)) :
    ∀ a1 a2, RA a1 a2 → Refines RB (loop b1 a1) (loop b2 a2) := by
  have hind := @loop.fixpoint_induct A1 B1 b1
    (fun f => ∀ a1 a2, RA a1 a2 → Refines RB (f a1) (loop b2 a2))
  apply hind
  · exact Lean.Order.admissible_pi_apply
      (fun a1 r => ∀ a2, RA a1 a2 → Refines RB r (loop b2 a2))
      (fun _ => Lean.Order.admissible_pi _ fun a2 =>
        Lean.Order.admissible_pi _ fun _ => admissible_refines RB (loop b2 a2))
  · intro f ih a1 a2 ha
    dsimp only
    rw [loop.eq_1]
    have hstep := hb a1 a2 ha
    cases h1 : b1 a1 with
    | div =>
      rw [h1] at hstep
      cases h2 : b2 a2 with
      | div => simp [Refines, bind_div, Result.match.div]
      | _ => rw [h2] at hstep; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hstep
    | vis e1 k1 =>
      rw [h1] at hstep
      cases h2 : b2 a2 with
      | vis e2 k2 =>
        rw [h2] at hstep
        simp only [RelResult, Result.match.vis] at hstep
        subst hstep
        simp [Refines, bind_vis, Result.match.vis]
      | _ => rw [h2] at hstep; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hstep
    | ret r1 =>
      rw [h1] at hstep
      cases h2 : b2 a2 with
      | ret r2 =>
        rw [h2] at hstep
        simp only [RelResult, Result.match.ok] at hstep
        simp only [bind_ok]
        cases r1 with
        | cont x1 =>
          cases r2 with
          | cont x2 => exact ih x1 x2 hstep
          | done _ => cases hstep
        | done y1 =>
          cases r2 with
          | done y2 => simp [Refines, Result.match.ok]; exact hstep
          | cont _ => cases hstep
      | _ => rw [h2] at hstep; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hstep

theorem relResult_loop {A1 : Type u} {A2 : Type v} {B1 : Type w} {B2 : Type z}
    (RA : A1 → A2 → Prop) (RB : B1 → B2 → Prop)
    (b1 : A1 → Result (ControlFlow A1 B1))
    (b2 : A2 → Result (ControlFlow A2 B2))
    (hb : ∀ a1 a2, RA a1 a2 → RelResult (RelLoopCF RA RB) (b1 a1) (b2 a2))
    {a1 : A1} {a2 : A2} (ha : RA a1 a2) :
    RelResult RB (loop b1 a1) (loop b2 a2) := by
  rw [relResult_iff_refines]
  constructor
  · exact refines_loop_left RA RB b1 b2 hb a1 a2 ha
  · apply refines_loop_left (fun x y => RA y x) (fun x y => RB y x) b2 b1
    · intro x2 x1 h
      have h' := hb x1 x2 h
      cases h1 : b1 x1 with
      | div =>
        rw [h1] at h'
        cases h2 : b2 x2 with
        | div => simp [RelResult, Result.match.div]
        | _ => rw [h2] at h'; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at h'
      | vis e1 k1 =>
        rw [h1] at h'
        cases h2 : b2 x2 with
        | vis e2 k2 =>
          rw [h2] at h'
          simp only [RelResult, Result.match.vis] at h' ⊢
          exact Eq.symm h'
        | _ => rw [h2] at h'; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at h'
      | ret r1 =>
        rw [h1] at h'
        cases h2 : b2 x2 with
        | ret r2 =>
          rw [h2] at h'
          simp only [RelResult, Result.match.ok] at h' ⊢
          cases r1 <;> cases r2 <;> simp [RelLoopCF] at h' ⊢ <;> exact h'
        | _ => rw [h2] at h'; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at h'
    · exact ha

/-! ## Container and Control-Flow Relations -/

def RelCoreResult {T1 : Type u} {T2 : Type v} {E1 : Type w} {E2 : Type z}
    (RT : T1 → T2 → Prop) (RE : E1 → E2 → Prop) :
    core.result.Result T1 E1 → core.result.Result T2 E2 → Prop
  | .Ok a1, .Ok a2 => RT a1 a2
  | .Err e1, .Err e2 => RE e1 e2
  | _, _ => False

def RelCoreCF {B1 : Type u} {B2 : Type v} {C1 : Type w} {C2 : Type z}
    (RB : B1 → B2 → Prop) (RC : C1 → C2 → Prop) :
    core.ops.control_flow.ControlFlow B1 C1 → core.ops.control_flow.ControlFlow B2 C2 → Prop
  | .Break b1, .Break b2 => RB b1 b2
  | .Continue c1, .Continue c2 => RC c1 c2
  | _, _ => False

def RelProd {A1 : Type u} {A2 : Type v} {B1 : Type w} {B2 : Type z}
    (RA : A1 → A2 → Prop) (RB : B1 → B2 → Prop) (p1 : A1 × B1) (p2 : A2 × B2) : Prop :=
  RA p1.1 p2.1 ∧ RB p1.2 p2.2

def RelSubtype {A1 : Type u} {A2 : Type v} {p1 : A1 → Prop} {p2 : A2 → Prop}
    (RA : A1 → A2 → Prop) (x1 : Subtype p1) (x2 : Subtype p2) : Prop :=
  RA x1.val x2.val

def RelOption {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop) :
    Option A1 → Option A2 → Prop
  | none, none => True
  | some a1, some a2 => R a1 a2
  | _, _ => False

def RelList {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop) :
    List A1 → List A2 → Prop :=
  List.Forall₂ R

def RelArray {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop) {n1 n2 : Usize}
    (a1 : Array A1 n1) (a2 : Array A2 n2) : Prop :=
  List.Forall₂ R a1.val a2.val

def RelSlice {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (a1 : Slice A1) (a2 : Slice A2) : Prop :=
  List.Forall₂ R a1.val a2.val

def RelVec {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (a1 : alloc.vec.Vec A1) (a2 : alloc.vec.Vec A2) : Prop :=
  List.Forall₂ R a1.val a2.val

def RelRange {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (a1 : core.ops.range.Range A1) (a2 : core.ops.range.Range A2) : Prop :=
  R a1.start a2.start ∧ R a1.«end» a2.«end»

def RelRangeFrom {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (a1 : core.ops.range.RangeFrom A1) (a2 : core.ops.range.RangeFrom A2) : Prop :=
  R a1.start a2.start

def RelRangeTo {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (a1 : core.ops.range.RangeTo A1) (a2 : core.ops.range.RangeTo A2) : Prop :=
  R a1.«end» a2.«end»

def RelRangeInclusive {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (a1 : core.ops.range.RangeInclusive A1) (a2 : core.ops.range.RangeInclusive A2) : Prop :=
  R a1.start a2.start ∧ R a1.«end» a2.«end» ∧ a1.exhausted = a2.exhausted

def RelChunksExact {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (a1 : core.slice.iter.ChunksExact A1) (a2 : core.slice.iter.ChunksExact A2) : Prop :=
  List.Forall₂ (RelSlice R) a1.chunks a2.chunks ∧ RelSlice R a1.remainder a2.remainder

def RelIter {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (a1 : core.slice.iter.Iter A1) (a2 : core.slice.iter.Iter A2) : Prop :=
  RelSlice R a1.slice a2.slice ∧ a1.i = a2.i

def RelIterMut {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (a1 : core.slice.iter.IterMut A1) (a2 : core.slice.iter.IterMut A2) : Prop :=
  RelSlice R a1.slice a2.slice ∧ a1.i = a2.i

def RelEnumerate {I1 : Type u} {I2 : Type v} (RI : I1 → I2 → Prop)
    (a1 : core.iter.adapters.enumerate.Enumerate I1)
    (a2 : core.iter.adapters.enumerate.Enumerate I2) : Prop :=
  RI a1.iter a2.iter ∧ a1.count = a2.count

def RelStepBy {I1 : Type u} {I2 : Type v} (RI : I1 → I2 → Prop)
    (a1 : core.iter.adapters.step_by.StepBy I1)
    (a2 : core.iter.adapters.step_by.StepBy I2) : Prop :=
  RI a1.iter a2.iter ∧ a1.step_by = a2.step_by

def RelTake {I1 : Type u} {I2 : Type v} (RI : I1 → I2 → Prop)
    (a1 : core.iter.adapters.take.Take I1)
    (a2 : core.iter.adapters.take.Take I2) : Prop :=
  RI a1.iter a2.iter ∧ a1.n = a2.n

def RelRawPtr {T1 : Type u} {T2 : Type v} {m : Mutability}
    (_ : T1 → T2 → Prop) (_ : RawPtr T1 m) (_ : RawPtr T2 m) : Prop := True

def RelDyn {T1 : Type u → Type w} {T2 : Type v → Type z}
    (RT : ∀ {A1 : Type u} {A2 : Type v}, (A1 → A2 → Prop) → T1 A1 → T2 A2 → Prop)
    (d1 : Dyn T1) (d2 : Dyn T2) : Prop :=
  ∃ R : d1.self → d2.self → Prop, RT R d1.inst d2.inst ∧ R d1.value d2.value

/-! ## Aeneas.Std Trait Dictionary Relations -/

def RelClone {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (i1 : core.clone.Clone A1) (i2 : core.clone.Clone A2) : Prop :=
  (∀ x1 x2, R x1 x2 → RelResult R (i1.clone x1) (i2.clone x2)) ∧
  (∀ x1 x2, R x1 x2 → ∀ y1 y2, R y1 y2 → RelResult R (i1.clone_from x1 y1) (i2.clone_from x2 y2))

def RelCopy {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (i1 : core.marker.Copy A1) (i2 : core.marker.Copy A2) : Prop :=
  RelClone R i1.cloneInst i2.cloneInst

def RelPartialEq {A1 : Type u} {A2 : Type v} {B1 : Type w} {B2 : Type z}
    (RA : A1 → A2 → Prop) (RB : B1 → B2 → Prop)
    (i1 : core.cmp.PartialEq A1 B1) (i2 : core.cmp.PartialEq A2 B2) : Prop :=
  (∀ x1 x2, RA x1 x2 → ∀ y1 y2, RB y1 y2 → RelResult Eq (i1.eq x1 y1) (i2.eq x2 y2)) ∧
  (∀ x1 x2, RA x1 x2 → ∀ y1 y2, RB y1 y2 → RelResult Eq (i1.ne x1 y1) (i2.ne x2 y2))

def RelEq {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (i1 : core.cmp.Eq A1) (i2 : core.cmp.Eq A2) : Prop :=
  RelPartialEq R R i1.partialEqInst i2.partialEqInst ∧
  (∀ x1 x2, R x1 x2 → RelResult Eq (i1.assert_fields_are_eq x1) (i2.assert_fields_are_eq x2))

def RelPartialOrd {A1 : Type u} {A2 : Type v} {B1 : Type w} {B2 : Type z}
    (RA : A1 → A2 → Prop) (RB : B1 → B2 → Prop)
    (i1 : core.cmp.PartialOrd A1 B1) (i2 : core.cmp.PartialOrd A2 B2) : Prop :=
  RelPartialEq RA RB i1.partialEqInst i2.partialEqInst ∧
  (∀ x1 x2, RA x1 x2 → ∀ y1 y2, RB y1 y2 → RelResult (RelOption Eq) (i1.partial_cmp x1 y1) (i2.partial_cmp x2 y2)) ∧
  (∀ x1 x2, RA x1 x2 → ∀ y1 y2, RB y1 y2 → RelResult Eq (i1.lt x1 y1) (i2.lt x2 y2)) ∧
  (∀ x1 x2, RA x1 x2 → ∀ y1 y2, RB y1 y2 → RelResult Eq (i1.le x1 y1) (i2.le x2 y2)) ∧
  (∀ x1 x2, RA x1 x2 → ∀ y1 y2, RB y1 y2 → RelResult Eq (i1.gt x1 y1) (i2.gt x2 y2)) ∧
  (∀ x1 x2, RA x1 x2 → ∀ y1 y2, RB y1 y2 → RelResult Eq (i1.ge x1 y1) (i2.ge x2 y2))

def RelOrd {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (i1 : core.cmp.Ord A1) (i2 : core.cmp.Ord A2) : Prop :=
  RelEq R i1.eqInst i2.eqInst ∧
  RelPartialOrd R R i1.partialOrdInst i2.partialOrdInst ∧
  (∀ x1 x2, R x1 x2 → ∀ y1 y2, R y1 y2 → RelResult Eq (i1.cmp x1 y1) (i2.cmp x2 y2)) ∧
  (∀ x1 x2, R x1 x2 → ∀ y1 y2, R y1 y2 → RelResult R (i1.max x1 y1) (i2.max x2 y2)) ∧
  (∀ x1 x2, R x1 x2 → ∀ y1 y2, R y1 y2 → RelResult R (i1.min x1 y1) (i2.min x2 y2)) ∧
  (∀ x1 x2, R x1 x2 → ∀ y1 y2, R y1 y2 → ∀ z1 z2, R z1 z2 → RelResult R (i1.clamp x1 y1 z1) (i2.clamp x2 y2 z2))

def RelDebug {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (i1 : core.fmt.Debug A1) (i2 : core.fmt.Debug A2) : Prop :=
  ∀ x1 x2, R x1 x2 → ∀ f1 f2, f1 = f2 →
    RelResult (RelProd (RelCoreResult Eq Eq) Eq) (i1.fmt x1 f1) (i2.fmt x2 f2)

def RelFnOnce {F1 : Type u} {F2 : Type v} {A1 : Type w} {A2 : Type z} {O1 : Type u1} {O2 : Type u2}
    (RF : F1 → F2 → Prop) (RA : A1 → A2 → Prop) (RO : O1 → O2 → Prop)
    (i1 : core.ops.function.FnOnce F1 A1 O1) (i2 : core.ops.function.FnOnce F2 A2 O2) : Prop :=
  ∀ f1 f2, RF f1 f2 → ∀ a1 a2, RA a1 a2 → RelResult RO (i1.call_once f1 a1) (i2.call_once f2 a2)

def RelFnMut {F1 : Type u} {F2 : Type v} {A1 : Type w} {A2 : Type z} {O1 : Type u1} {O2 : Type u2}
    (RF : F1 → F2 → Prop) (RA : A1 → A2 → Prop) (RO : O1 → O2 → Prop)
    (i1 : core.ops.function.FnMut F1 A1 O1) (i2 : core.ops.function.FnMut F2 A2 O2) : Prop :=
  RelFnOnce RF RA RO i1.FnOnceInst i2.FnOnceInst ∧
  (∀ f1 f2, RF f1 f2 → ∀ a1 a2, RA a1 a2 → RelResult (RelProd RO RF) (i1.call_mut f1 a1) (i2.call_mut f2 a2))

def RelFn {F1 : Type u} {F2 : Type v} {A1 : Type w} {A2 : Type z} {O1 : Type u1} {O2 : Type u2}
    (RF : F1 → F2 → Prop) (RA : A1 → A2 → Prop) (RO : O1 → O2 → Prop)
    (i1 : core.ops.function.Fn F1 A1 O1) (i2 : core.ops.function.Fn F2 A2 O2) : Prop :=
  RelFnMut RF RA RO i1.FnMutInst i2.FnMutInst ∧
  (∀ f1 f2, RF f1 f2 → ∀ a1 a2, RA a1 a2 → RelResult RO (i1.call f1 a1) (i2.call f2 a2))

def RelIterator {S1 : Type u} {S2 : Type v} {I1 : Type w} {I2 : Type z}
    (RS : S1 → S2 → Prop) (RI : I1 → I2 → Prop)
    (i1 : core.iter.traits.iterator.Iterator S1 I1)
    (i2 : core.iter.traits.iterator.Iterator S2 I2) : Prop :=
  (∀ s1 s2, RS s1 s2 → RelResult (RelProd (RelOption RI) RS) (i1.next s1) (i2.next s2)) ∧
  (∀ s1 s2, RS s1 s2 → ∀ n1 n2, n1 = n2 → RelResult (RelStepBy RS) (i1.step_by s1 n1) (i2.step_by s2 n2)) ∧
  (∀ s1 s2, RS s1 s2 → RelResult (RelEnumerate RS) (i1.enumerate s1) (i2.enumerate s2)) ∧
  (∀ s1 s2, RS s1 s2 → ∀ n1 n2, n1 = n2 → RelResult (RelTake RS) (i1.take s1 n1) (i2.take s2 n2))

def RelFrom {S1 : Type u} {S2 : Type v} {T1 : Type w} {T2 : Type z}
    (RS : S1 → S2 → Prop) (RT : T1 → T2 → Prop)
    (i1 : core.convert.From S1 T1) (i2 : core.convert.From S2 T2) : Prop :=
  ∀ x1 x2, RT x1 x2 → RelResult RS (i1.from x1) (i2.from x2)

def RelAsRef {S1 : Type u} {S2 : Type v} {T1 : Type w} {T2 : Type z}
    (RS : S1 → S2 → Prop) (RT : T1 → T2 → Prop)
    (i1 : core.convert.AsRef S1 T1) (i2 : core.convert.AsRef S2 T2) : Prop :=
  ∀ x1 x2, RS x1 x2 → RelResult RT (i1.as_ref x1) (i2.as_ref x2)

def RelIndex {S1 : Type u} {S2 : Type v} {I1 : Type w} {I2 : Type z} {O1 : Type u1} {O2 : Type u2}
    (RS : S1 → S2 → Prop) (RI : I1 → I2 → Prop) (RO : O1 → O2 → Prop)
    (i1 : core.ops.index.Index S1 I1 O1) (i2 : core.ops.index.Index S2 I2 O2) : Prop :=
  ∀ s1 s2, RS s1 s2 → ∀ idx1 idx2, RI idx1 idx2 → RelResult RO (i1.index s1 idx1) (i2.index s2 idx2)

def RelIndexMut {S1 : Type u} {S2 : Type v} {I1 : Type w} {I2 : Type z} {O1 : Type u1} {O2 : Type u2}
    (RS : S1 → S2 → Prop) (RI : I1 → I2 → Prop) (RO : O1 → O2 → Prop)
    (i1 : core.ops.index.IndexMut S1 I1 O1) (i2 : core.ops.index.IndexMut S2 I2 O2) : Prop :=
  RelIndex RS RI RO i1.indexInst i2.indexInst ∧
  (∀ s1 s2, RS s1 s2 → ∀ idx1 idx2, RI idx1 idx2 →
    RelResult (RelProd RO (fun b1 b2 => ∀ o1 o2, RO o1 o2 → RS (b1 o1) (b2 o2)))
      (i1.index_mut s1 idx1) (i2.index_mut s2 idx2))

def RelSliceIndex {S1 : Type u} {S2 : Type v} {T1 : Type w} {T2 : Type z} {O1 : Type u1} {O2 : Type u2}
    (RS : S1 → S2 → Prop) (RT : T1 → T2 → Prop) (RO : O1 → O2 → Prop)
    (i1 : core.slice.index.SliceIndex S1 T1 O1) (i2 : core.slice.index.SliceIndex S2 T2 O2) : Prop :=
  (∀ s1 s2, RS s1 s2 → ∀ t1 t2, RT t1 t2 → RelResult (RelOption RO) (i1.get s1 t1) (i2.get s2 t2)) ∧
  (∀ s1 s2, RS s1 s2 → ∀ t1 t2, RT t1 t2 →
    RelResult (RelProd (RelOption RO) (fun b1 b2 => ∀ o1 o2, RelOption RO o1 o2 → RT (b1 o1) (b2 o2)))
      (i1.get_mut s1 t1) (i2.get_mut s2 t2)) ∧
  (∀ s1 s2, RS s1 s2 → ∀ p1 p2, RelRawPtr RT p1 p2 → RelResult (RelRawPtr RO) (i1.get_unchecked s1 p1) (i2.get_unchecked s2 p2)) ∧
  (∀ s1 s2, RS s1 s2 → ∀ p1 p2, RelRawPtr RT p1 p2 → RelResult (RelRawPtr RO) (i1.get_unchecked_mut s1 p1) (i2.get_unchecked_mut s2 p2)) ∧
  (∀ s1 s2, RS s1 s2 → ∀ t1 t2, RT t1 t2 → RelResult RO (i1.index s1 t1) (i2.index s2 t2)) ∧
  (∀ s1 s2, RS s1 s2 → ∀ t1 t2, RT t1 t2 →
    RelResult (RelProd RO (fun b1 b2 => ∀ o1 o2, RO o1 o2 → RT (b1 o1) (b2 o2)))
      (i1.index_mut s1 t1) (i2.index_mut s2 t2))

def RelStep {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (i1 : core.iter.range.Step A1) (i2 : core.iter.range.Step A2) : Prop :=
  RelClone R i1.cloneInst i2.cloneInst ∧
  RelPartialOrd R R i1.partialOrdInst i2.partialOrdInst ∧
  (∀ x1 x2, R x1 x2 → ∀ y1 y2, R y1 y2 → RelResult (RelProd Eq (RelOption Eq)) (i1.steps_between x1 y1) (i2.steps_between x2 y2)) ∧
  (∀ x1 x2, R x1 x2 → ∀ n1 n2, n1 = n2 → RelResult (RelOption R) (i1.forward_checked x1 n1) (i2.forward_checked x2 n2)) ∧
  (∀ x1 x2, R x1 x2 → ∀ n1 n2, n1 = n2 → RelResult (RelOption R) (i1.backward_checked x1 n1) (i2.backward_checked x2 n2))

def RelDefault {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    (i1 : core.default.Default A1) (i2 : core.default.Default A2) : Prop :=
  RelResult R i1.default i2.default

/-! ## Relations for Opaque Translated Types & Cross-Translation External Agreement -/

def RelZeroize {Z1 : Type u} {Z2 : Type v} (RZ : Z1 → Z2 → Prop)
    (i1 : AspisV2Client.zeroize.Zeroize Z1) (i2 : AspisV2Prover.zeroize.Zeroize Z2) : Prop :=
  ∀ x1 x2, RZ x1 x2 → RelResult RZ (i1.zeroize x1) (i2.zeroize x2)

def RelDefaultIsZeroes {Z1 : Type u} {Z2 : Type v} (RZ : Z1 → Z2 → Prop)
    (i1 : AspisV2Client.zeroize.DefaultIsZeroes Z1) (i2 : AspisV2Prover.zeroize.DefaultIsZeroes Z2) : Prop :=
  RelCopy RZ i1.coremarkerCopyInst i2.coremarkerCopyInst ∧
  RelDefault RZ i1.coredefaultDefaultInst i2.coredefaultDefaultInst

def RelAllocClone {A1 : Type u} {A2 : Type v} (RA : A1 → A2 → Prop)
    (i1 : AspisV2Client.core.alloc.AllocatorClone A1) (i2 : AspisV2Prover.core.alloc.AllocatorClone A2) : Prop :=
  RelClone RA i1.cloneCloneInst i2.cloneCloneInst

def RelTryReserveError (_ : AspisV2Client.alloc.collections.TryReserveError)
    (_ : _root_.alloc.collections.TryReserveError) : Prop := True

def RelZeroizing {Z1 : Type u} {Z2 : Type v} (RZ : Z1 → Z2 → Prop)
    (zc : AspisV2Client.zeroize.Zeroizing Z1) (zp : _root_.zeroize.Zeroizing Z2) : Prop :=
  ∀ i1 i2, RelZeroize RZ i1 i2 →
    RelResult RZ
      (AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i1 zc)
      (_root_.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i2 zp)

inductive RelBTree {T1 : Type u} {T2 : Type v} (RT : T1 → T2 → Prop) :
    ∀ {A1 A2 : Type}, (A1 → A2 → Prop) →
    AspisV2Client.alloc.collections.btree.set.BTreeSet T1 A1 →
    _root_.alloc.collections.btree.set.BTreeSet T2 A2 → Prop where
  | empty (s1 : AspisV2Client.alloc.collections.btree.set.BTreeSet T1 alloc.alloc.Global)
      (s2 : _root_.alloc.collections.btree.set.BTreeSet T2 alloc.alloc.Global) :
      AspisV2Client.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default T1 = .ok s1 →
      _root_.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default T2 = .ok s2 →
      RelBTree RT (Eq : alloc.alloc.Global → alloc.alloc.Global → Prop) s1 s2
  | step {A1 A2 : Type} {RA : A1 → A2 → Prop}
      {s1 s1' : AspisV2Client.alloc.collections.btree.set.BTreeSet T1 A1}
      {s2 s2' : _root_.alloc.collections.btree.set.BTreeSet T2 A2}
      {a1 a2 o1 o2 x1 x2 b} :
      RelBTree RT RA s1 s2 →
      RelAllocClone RA a1 a2 → RelOrd RT o1 o2 → RT x1 x2 →
      AspisV2Client.alloc.collections.btree.set.BTreeSet.insert a1 o1 s1 x1 = .ok (b, s1') →
      _root_.alloc.collections.btree.set.BTreeSet.insert a2 o2 s2 x2 = .ok (b, s2') →
      RelBTree RT RA s1' s2'

/-- Cross-translation agreement on the 35 Rust std/zeroize external declarations
duplicated between `AspisV2Client/FunsExternal.lean` and
`AspisV2Prover/FunsExternal.lean` (plus `AspisV2/FunsExternal.lean`).
This is the client-prover analogue of `V2.Funds10.JointExternalAgreement24`
(see `docs/v2-128/TRUST-V2.md`). Every field holds for the shared Rust
standard-library and `zeroize 1.8.1` implementations at the pinned toolchain. -/
structure ClientProverAgreement : Prop where
  btree_default : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop),
    RelResult (RelBTree RT Eq)
      (AspisV2Client.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default T1)
      (_root_.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default T2)
  btree_insert : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (A1 A2 : Type) (RA : A1 → A2 → Prop)
    a1 a2, RelAllocClone RA a1 a2 → ∀ o1 o2, RelOrd RT o1 o2 →
    ∀ s1 s2, RelBTree RT RA s1 s2 → ∀ x1 x2, RT x1 x2 →
    RelResult (RelProd Eq (RelBTree RT RA))
      (AspisV2Client.alloc.collections.btree.set.BTreeSet.insert a1 o1 s1 x1)
      (_root_.alloc.collections.btree.set.BTreeSet.insert a2 o2 s2 x2)
  zeroizing_deref_irrel_c : ∀ {Z : Type} (i1 i2 : AspisV2Client.zeroize.Zeroize Z) z,
    AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i1 z =
    AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i2 z
  zeroizing_deref_irrel_p : ∀ {Z : Type} (i1 i2 : AspisV2Prover.zeroize.Zeroize Z) z,
    _root_.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i1 z =
    _root_.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i2 z
  zeroizing_new : ∀ (Z1 Z2 : Type) (RZ : Z1 → Z2 → Prop) i1 i2, RelZeroize RZ i1 i2 →
    ∀ x1 x2, RZ x1 x2 →
    RelResult (RelZeroizing RZ)
      (AspisV2Client.zeroize.Zeroizing.new i1 x1)
      (_root_.zeroize.Zeroizing.new i2 x2)
  zeroizing_as_ref : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (Z1 Z2 : Type) (RZ : Z1 → Z2 → Prop)
    a1 a2, RelAsRef RZ RT a1 a2 → ∀ i1 i2, RelZeroize RZ i1 i2 →
    ∀ z1 z2, RelZeroizing RZ z1 z2 →
    RelResult RT
      (AspisV2Client.zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref a1 i1 z1)
      (_root_.zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref a2 i2 z2)
  zeroizing_zeroize : ∀ (Z1 Z2 : Type) (RZ : Z1 → Z2 → Prop) i1 i2, RelZeroize RZ i1 i2 →
    ∀ z1 z2, RelZeroizing RZ z1 z2 →
    RelResult (RelZeroizing RZ)
      (AspisV2Client.zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize i1 z1)
      (_root_.zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize i2 z2)
  array_zeroize : ∀ (Z1 Z2 : Type) (RZ : Z1 → Z2 → Prop) (n1 n2 : Usize), n1 = n2 →
    ∀ i1 i2, RelZeroize RZ i1 i2 → ∀ a1 a2, RelArray RZ a1 a2 →
    RelResult (RelArray RZ)
      (AspisV2Client.Array.Insts.ZeroizeZeroize.zeroize (N := n1) i1 a1)
      (_root_.Array.Insts.ZeroizeZeroize.zeroize (N := n2) i2 a2)
  blanket_zeroize : ∀ (Z1 Z2 : Type) (RZ : Z1 → Z2 → Prop) i1 i2, RelDefaultIsZeroes RZ i1 i2 →
    ∀ x1 x2, RZ x1 x2 →
    RelResult RZ
      (AspisV2Client.zeroize.Zeroize.Blanket.zeroize i1 x1)
      (_root_.zeroize.Zeroize.Blanket.zeroize i2 x2)
  vec_try_reserve_exact : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (A1 A2 : Type) (_ : A1 → A2 → Prop)
    v1 v2, RelVec RT v1 v2 → ∀ n1 n2, n1 = n2 →
    RelResult (RelProd (RelCoreResult Eq RelTryReserveError) (RelVec RT))
      (AspisV2Client.alloc.vec.Vec.try_reserve_exact A1 v1 n1)
      (_root_.alloc.vec.Vec.try_reserve_exact A2 v2 n2)
  iter_any_default : ∀ (S1 S2 : Type) (RS : S1 → S2 → Prop) (F1 F2 : Type) (RF : F1 → F2 → Prop)
    (I1 I2 : Type) (RI : I1 → I2 → Prop)
    it1 it2, RelIterator RS RI it1 it2 → ∀ fn1 fn2, RelFnMut RF RI Eq fn1 fn2 →
    ∀ s1 s2, RS s1 s2 → ∀ f1 f2, RF f1 f2 →
    RelResult (RelProd Eq RS)
      (AspisV2Client.core.iter.traits.iterator.Iterator.any.default it1 fn1 s1 f1)
      (_root_.core.iter.traits.iterator.Iterator.any.default it2 fn2 s2 f2)
  slice_sort_unstable : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) o1 o2, RelOrd RT o1 o2 →
    ∀ s1 s2, RelSlice RT s1 s2 →
    RelResult (RelSlice RT)
      (AspisV2Client.core.slice.Slice.sort_unstable o1 s1)
      (_root_.core.slice.Slice.sort_unstable o2 s2)
  vec_dedup : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (A1 A2 : Type) (_ : A1 → A2 → Prop)
    e1 e2, RelPartialEq RT RT e1 e2 → ∀ v1 v2, RelVec RT v1 v2 →
    RelResult (RelVec RT)
      (AspisV2Client.alloc.vec.Vec.dedup A1 e1 v1)
      (_root_.alloc.vec.Vec.dedup A2 e2 v2)
  pair_eq : ∀ (U1 U2 : Type) (RU : U1 → U2 → Prop) (T1 T2 : Type) (RT : T1 → T2 → Prop)
    eu1 eu2, RelPartialEq RU RU eu1 eu2 → ∀ et1 et2, RelPartialEq RT RT et1 et2 →
    ∀ a1 a2, RelProd RU RT a1 a2 → ∀ b1 b2, RelProd RU RT b1 b2 →
    RelResult Eq
      (AspisV2Client.Pair.Insts.CoreCmpPartialEqPair.eq eu1 et1 a1 b1)
      (_root_.Pair.Insts.CoreCmpPartialEqPair.eq eu2 et2 a2 b2)
  pair_ne : ∀ (U1 U2 : Type) (RU : U1 → U2 → Prop) (T1 T2 : Type) (RT : T1 → T2 → Prop)
    eu1 eu2, RelPartialEq RU RU eu1 eu2 → ∀ et1 et2, RelPartialEq RT RT et1 et2 →
    ∀ a1 a2, RelProd RU RT a1 a2 → ∀ b1 b2, RelProd RU RT b1 b2 →
    RelResult Eq
      (AspisV2Client.Pair.Insts.CoreCmpPartialEqPair.ne eu1 et1 a1 b1)
      (_root_.Pair.Insts.CoreCmpPartialEqPair.ne eu2 et2 a2 b2)
  pair_partial_cmp : ∀ (U1 U2 : Type) (RU : U1 → U2 → Prop) (T1 T2 : Type) (RT : T1 → T2 → Prop)
    ou1 ou2, RelPartialOrd RU RU ou1 ou2 → ∀ ot1 ot2, RelPartialOrd RT RT ot1 ot2 →
    ∀ a1 a2, RelProd RU RT a1 a2 → ∀ b1 b2, RelProd RU RT b1 b2 →
    RelResult (RelOption Eq)
      (AspisV2Client.Pair.Insts.CoreCmpPartialOrdPair.partial_cmp ou1 ot1 a1 b1)
      (_root_.Pair.Insts.CoreCmpPartialOrdPair.partial_cmp ou2 ot2 a2 b2)
  pair_lt : ∀ (U1 U2 : Type) (RU : U1 → U2 → Prop) (T1 T2 : Type) (RT : T1 → T2 → Prop)
    ou1 ou2, RelPartialOrd RU RU ou1 ou2 → ∀ ot1 ot2, RelPartialOrd RT RT ot1 ot2 →
    ∀ a1 a2, RelProd RU RT a1 a2 → ∀ b1 b2, RelProd RU RT b1 b2 →
    RelResult Eq
      (AspisV2Client.Pair.Insts.CoreCmpPartialOrdPair.lt ou1 ot1 a1 b1)
      (_root_.Pair.Insts.CoreCmpPartialOrdPair.lt ou2 ot2 a2 b2)
  pair_cmp : ∀ (U1 U2 : Type) (RU : U1 → U2 → Prop) (T1 T2 : Type) (RT : T1 → T2 → Prop)
    ou1 ou2, RelOrd RU ou1 ou2 → ∀ ot1 ot2, RelOrd RT ot1 ot2 →
    ∀ a1 a2, RelProd RU RT a1 a2 → ∀ b1 b2, RelProd RU RT b1 b2 →
    RelResult Eq
      (AspisV2Client.Pair.Insts.CoreCmpOrd.cmp ou1 ot1 a1 b1)
      (_root_.Pair.Insts.CoreCmpOrd.cmp ou2 ot2 a2 b2)
  array_partial_cmp : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (n1 n2 : Usize), n1 = n2 →
    ∀ o1 o2, RelPartialOrd RT RT o1 o2 → ∀ a1 a2, RelArray RT a1 a2 → ∀ b1 b2, RelArray RT b1 b2 →
    RelResult (RelOption Eq)
      (AspisV2Client.Array.Insts.CoreCmpPartialOrdArray.partial_cmp (N := n1) o1 a1 b1)
      (_root_.Array.Insts.CoreCmpPartialOrdArray.partial_cmp (N := n2) o2 a2 b2)
  array_lt : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (n1 n2 : Usize), n1 = n2 →
    ∀ o1 o2, RelPartialOrd RT RT o1 o2 → ∀ a1 a2, RelArray RT a1 a2 → ∀ b1 b2, RelArray RT b1 b2 →
    RelResult Eq
      (AspisV2Client.Array.Insts.CoreCmpPartialOrdArray.lt (N := n1) o1 a1 b1)
      (_root_.Array.Insts.CoreCmpPartialOrdArray.lt (N := n2) o2 a2 b2)
  array_cmp : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (n1 n2 : Usize), n1 = n2 →
    ∀ o1 o2, RelOrd RT o1 o2 → ∀ a1 a2, RelArray RT a1 a2 → ∀ b1 b2, RelArray RT b1 b2 →
    RelResult Eq
      (AspisV2Client.Array.Insts.CoreCmpOrd.cmp (N := n1) o1 a1 b1)
      (_root_.Array.Insts.CoreCmpOrd.cmp (N := n2) o2 a2 b2)
  range_contains : ∀ (I1 I2 : Type) (RI : I1 → I2 → Prop) (U1 U2 : Type) (RU : U1 → U2 → Prop)
    o11 o12, RelPartialOrd RI RI o11 o12 → ∀ o21 o22, RelPartialOrd RI RU o21 o22 →
    ∀ o31 o32, RelPartialOrd RU RI o31 o32 →
    ∀ r1 r2, RelRange RI r1 r2 → ∀ u1 u2, RU u1 u2 →
    RelResult Eq
      (AspisV2Client.core.ops.range.Range.contains o11 o21 o31 r1 u1)
      (_root_.core.ops.range.Range.contains o12 o22 o32 r2 u2)
  vec_into_boxed_slice : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (A1 A2 : Type) (_ : A1 → A2 → Prop)
    v1 v2, RelVec RT v1 v2 →
    RelResult (RelSlice RT)
      (AspisV2Client.alloc.vec.Vec.into_boxed_slice A1 v1)
      (_root_.alloc.vec.Vec.into_boxed_slice A2 v2)
  box_array_try_from : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) n1 n2, n1 = n2 →
    ∀ s1 s2, RelSlice RT s1 s2 →
    RelResult (RelCoreResult (RelArray RT) (RelSlice RT))
      (AspisV2Client.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from n1 s1)
      (_root_.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from n2 s2)
  box_fmt : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (A1 A2 : Type) (_ : A1 → A2 → Prop)
    d1 d2, RelDebug RT d1 d2 → ∀ x1 x2, RT x1 x2 → ∀ f1 f2, f1 = f2 →
    RelResult (RelProd (RelCoreResult Eq Eq) Eq)
      (AspisV2Client.Box.Insts.CoreFmtDebug.fmt A1 d1 x1 f1)
      (_root_.Box.Insts.CoreFmtDebug.fmt A2 d2 x2 f2)
  slice_fmt : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop)
    d1 d2, RelDebug RT d1 d2 → ∀ s1 s2, RelSlice RT s1 s2 → ∀ f1 f2, f1 = f2 →
    RelResult (RelProd (RelCoreResult Eq Eq) Eq)
      (AspisV2Client.Slice.Insts.CoreFmtDebug.fmt d1 s1 f1)
      (_root_.Slice.Insts.CoreFmtDebug.fmt d2 s2 f2)
  u32_reverse_bits : ∀ x1 x2, x1 = x2 →
    RelResult Eq (AspisV2Client.core.num.U32.reverse_bits x1) (_root_.core.num.U32.reverse_bits x2)
  u8_reverse_bits : ∀ x1 x2, x1 = x2 →
    RelResult Eq (AspisV2Client.core.num.U8.reverse_bits x1) (_root_.core.num.U8.reverse_bits x2)
  vec_truncate : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (A1 A2 : Type) (_ : A1 → A2 → Prop)
    v1 v2, RelVec RT v1 v2 → ∀ n1 n2, n1 = n2 →
    RelResult (RelVec RT)
      (AspisV2Client.alloc.vec.Vec.truncate A1 v1 n1)
      (_root_.alloc.vec.Vec.truncate A2 v2 n2)
  drop_transparent : V2.ClientProof.Interval.Split.DropTransparent
  vec_clear : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (A1 A2 : Type) (_ : A1 → A2 → Prop)
    v1 v2, RelVec RT v1 v2 →
    RelResult (RelVec RT)
      (AspisV2Client.alloc.vec.Vec.clear A1 v1)
      (_root_.alloc.vec.Vec.clear A2 v2)
  option_branch : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) o1 o2, RelOption RT o1 o2 →
    RelResult (RelCoreCF (RelOption Eq) RT)
      (AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitTry.branch o1)
      (_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch o2)
  option_from_residual : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) r1 r2, RelOption Eq r1 r2 →
    RelResult (RelOption RT)
      (AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T1 r1)
      (_root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T2 r2)
  slice_ne_array : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (U1 U2 : Type) (RU : U1 → U2 → Prop)
    (n1 n2 : Usize), n1 = n2 → ∀ e1 e2, RelPartialEq RT RU e1 e2 →
    ∀ s1 s2, RelSlice RT s1 s2 → ∀ a1 a2, RelArray RU a1 a2 →
    RelResult Eq
      (AspisV2Client.Slice.Insts.CoreCmpPartialEqArray.ne (N := n1) e1 s1 a1)
      (_root_.Slice.Insts.CoreCmpPartialEqArray.ne (N := n2) e2 s2 a2)
  slice_as_chunks : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) n1 n2, n1 = n2 →
    ∀ s1 s2, RelSlice RT s1 s2 →
    RelResult (RelProd (RelSlice (RelArray RT)) (RelSlice RT))
      (AspisV2Client.core.slice.Slice.as_chunks n1 s1)
      (_root_.core.slice.Slice.as_chunks n2 s2)
  result_is_err : ∀ (T1 T2 : Type) (RT : T1 → T2 → Prop) (E1 E2 : Type) (RE : E1 → E2 → Prop)
    r1 r2, RelCoreResult RT RE r1 r2 →
    RelResult Eq
      (AspisV2Client.core.result.Result.is_err r1)
      (_root_.core.result.Result.is_err r2)

theorem ClientProverAgreement.drop_rel (h : ClientProverAgreement)
    (T1 T2 : Type) (RT : T1 → T2 → Prop) (x1 : T1) (x2 : T2) (_ : RT x1 x2) :
    RelResult Eq (AspisV2Client.core.mem.drop x1) (_root_.core.mem.drop x2) := by
  rw [h.drop_transparent T1 x1]
  exact relResult_ok rfl

/-! ## Reflexivity & Final Conversion Helpers -/

theorem relList_eq_iff {A : Type u} (l1 l2 : List A) : RelList Eq l1 l2 ↔ l1 = l2 := by
  rw [RelList, List.forall₂_eq_eq_eq]

private theorem listN_toList_length {A : Type u} : ∀ {n : Nat} (l : Aeneas.Data.ListN.ListN A n),
    l.toList.length = n
  | 0, .nil => rfl
  | _ + 1, .cons _ t => by simp [Aeneas.Data.ListN.ListN.toList, listN_toList_length t]

private theorem listN_inj {A : Type u} : ∀ {n : Nat} (l1 l2 : Aeneas.Data.ListN.ListN A n),
    l1.toList = l2.toList → l1 = l2
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons a1 t1, .cons a2 t2, h => by
    have h1 : a1 = a2 := List.cons.inj h |>.1
    have h2 : t1.toList = t2.toList := List.cons.inj h |>.2
    subst h1
    exact congrArg (Aeneas.Data.ListN.ListN.cons a1) (listN_inj t1 t2 h2)

theorem relArray_eq_iff {A : Type u} {n : Usize} (a1 a2 : Array A n) :
    RelArray Eq a1 a2 ↔ a1 = a2 := by
  simp only [RelArray, List.forall₂_eq_eq_eq]
  exact ⟨fun h => by cases a1 with | mk l1 => cases a2 with | mk l2 => exact congrArg (@Aeneas.Std.Array.mk A n) (listN_inj l1 l2 h),
    fun h => by subst h; rfl⟩

theorem relSlice_eq_iff {A : Type u} (a1 a2 : Slice A) :
    RelSlice Eq a1 a2 ↔ a1 = a2 := by
  simp only [RelSlice, List.forall₂_eq_eq_eq]
  exact ⟨fun h => by
    cases a1 with | mk n1 l1 b1 =>
    cases a2 with | mk n2 l2 b2 =>
    have hn : n1 = n2 := by
      have h1 := listN_toList_length l1
      have h2 := listN_toList_length l2
      change l1.toList = l2.toList at h
      rw [← h1, ← h2, h]
    subst hn
    exact congrArg (fun x => Slice.mk n1 x b1) (listN_inj l1 l2 h),
    fun h => by subst h; rfl⟩

theorem relVec_eq_iff {A : Type u} (a1 a2 : alloc.vec.Vec A) :
    RelVec Eq a1 a2 ↔ a1 = a2 := by
  simp only [RelVec, List.forall₂_eq_eq_eq]
  exact ⟨fun h => by
    cases a1; cases a2
    exact congrArg alloc.vec.Vec.mk ((relSlice_eq_iff _ _).mp (by rw [RelSlice, List.forall₂_eq_eq_eq]; exact h)),
    fun h => by subst h; rfl⟩

theorem rel_ite {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    {c1 c2 : Prop} [Decidable c1] [Decidable c2] (hc : c1 ↔ c2)
    {t1 : A1} {t2 : A2} (ht : R t1 t2)
    {e1 : A1} {e2 : A2} (he : R e1 e2) :
    R (ite c1 t1 e1) (ite c2 t2 e2) := by
  by_cases h1 : c1
  · have h2 : c2 := hc.mp h1
    simp [h1, h2, ht]
  · have h2 : ¬c2 := fun h => h1 (hc.mpr h)
    simp [h1, h2, he]

theorem rel_dite {A1 : Type u} {A2 : Type v} (R : A1 → A2 → Prop)
    {c1 c2 : Prop} [Decidable c1] [Decidable c2] (hc : c1 ↔ c2)
    {t1 : c1 → A1} {t2 : c2 → A2} (ht : ∀ h1 h2, R (t1 h1) (t2 h2))
    {e1 : ¬c1 → A1} {e2 : ¬c2 → A2} (he : ∀ h1 h2, R (e1 h1) (e2 h2)) :
    R (dite c1 t1 e1) (dite c2 t2 e2) := by
  by_cases h1 : c1
  · have h2 : c2 := hc.mp h1
    simp [h1, h2, ht h1 h2]
  · have h2 : ¬c2 := fun h => h1 (hc.mpr h)
    simp [h1, h2, he h1 h2]

theorem rel_Eq_ndrec_symm {α1 : Sort u} {α2 : Sort v}
    {a1 b1 : α1} {a2 b2 : α2}
    {T1 : Type w} {T2 : Type z} (RT : T1 → T2 → Prop)
    {x1 : T1} {x2 : T2} (hx : RT x1 x2) (h1 : b1 = a1) (h2 : b2 = a2) :
    RT (@Eq.ndrec_symm α1 a1 (fun _ => T1) x1 b1 h1)
       (@Eq.ndrec_symm α2 a2 (fun _ => T2) x2 b2 h2) := by
  subst h1; subst h2; exact hx

theorem rel_uncurry {A1 : Type u} {A2 : Type v} {B1 : Type w} {B2 : Type z}
    {C1 : Sort u1} {C2 : Sort u2}
    {RA : A1 → A2 → Prop} {RB : B1 → B2 → Prop} {RC : C1 → C2 → Prop}
    {f1 : A1 → B1 → C1} {f2 : A2 → B2 → C2}
    (hf : ∀ a1 a2, RA a1 a2 → ∀ b1 b2, RB b1 b2 → RC (f1 a1 b1) (f2 a2 b2))
    {p1 : A1 × B1} {p2 : A2 × B2} (hp : RelProd RA RB p1 p2) :
    RC (uncurry f1 p1) (uncurry f2 p2) := by
  cases p1; cases p2; exact hf _ _ hp.1 _ _ hp.2

theorem eq_subst_rel {A : Type u} {B1 : Type v} {B2 : Type w}
    (R : B1 → B2 → Prop) (f1 : A → B1) (f2 : A → B2)
    (hf : ∀ x, R (f1 x) (f2 x)) {a1 a2 : A} (h : a1 = a2) :
    R (f1 a1) (f2 a2) := by
  subst h; exact hf a1

#print axioms relResult_loop
end V2.ClientProof.Iso
