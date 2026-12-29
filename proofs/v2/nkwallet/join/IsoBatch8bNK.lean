import nkwallet.join.IsoBatch8aNK

noncomputable section
open Lean Elab Command Aeneas Aeneas.Std Result V2.ClientProof V2.ClientProof.Iso V2.ClientProof.Iso8 V2.ClientProof.Iso8NK.Engine

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace V2.ClientProof.Iso8NK.GenThm8NK

theorem AspisV2Client.core.option.Option.Insts.CoreCmpPartialEqOption.eq
    (_ : TryReserveAllocations) (T1 T2 : Type) (RT : T1 → T2 → Prop)
    (e1 : core.cmp.PartialEq T1 T1) (e2 : core.cmp.PartialEq T2 T2) (he : RelPartialEq RT RT e1 e2)
    (a1 : Option T1) (a2 : Option T2) (ha : RelOption RT a1 a2)
    (b1 : Option T1) (b2 : Option T2) (hb : RelOption RT b1 b2) :
    RelResult Eq
      (_root_.AspisV2Client.core.option.Option.Insts.CoreCmpPartialEqOption.eq e1 a1 b1)
      (_root_.core.option.Option.Insts.CoreCmpPartialEqOption.eq e2 a2 b2) := by
  cases a1 with
  | none =>
    cases a2 with
    | some _ => cases ha
    | none =>
      cases b1 with
      | none => cases b2 with | some _ => cases hb | none => exact relResult_ok rfl
      | some _ => cases b2 with | none => cases hb | some _ => exact relResult_ok rfl
  | some x1 =>
    cases a2 with
    | none => cases ha
    | some x2 =>
      cases b1 with
      | none => cases b2 with | some _ => cases hb | none => exact relResult_ok rfl
      | some y1 => cases b2 with | none => cases hb | some y2 => exact he.1 x1 x2 ha y1 y2 hb


theorem AspisV2ClientPin8.core.option.Option.Insts.CoreCmpPartialEqOption
    (_agree : TryReserveAllocations) (T1 T2 : Type) (RT : T1 → T2 → Prop)
    (e1 : core.cmp.PartialEq T1 T1) (e2 : core.cmp.PartialEq T2 T2) (he : RelPartialEq RT RT e1 e2) :
    RelPartialEq (RelOption RT) (RelOption RT)
      (_root_.AspisV2ClientPin8.core.option.Option.Insts.CoreCmpPartialEqOption e1)
      (_root_.AspisV2ProverPin8.core.option.Option.Insts.CoreCmpPartialEqOption e2) := by
  have heq : ∀ x1 x2, RelOption RT x1 x2 → ∀ y1 y2, RelOption RT y1 y2 →
      RelResult Eq
        (_root_.core.option.Option.Insts.CoreCmpPartialEqOption.eq e1 x1 y1)
        (_root_.core.option.Option.Insts.CoreCmpPartialEqOption.eq e2 x2 y2) := by
    intro a1 a2 ha b1 b2 hb
    cases a1 with
    | none =>
      cases a2 with
      | some _ => cases ha
      | none =>
        cases b1 with
        | none => cases b2 with | some _ => cases hb | none => exact relResult_ok rfl
        | some _ => cases b2 with | none => cases hb | some _ => exact relResult_ok rfl
    | some x1 =>
      cases a2 with
      | none => cases ha
      | some x2 =>
        cases b1 with
        | none => cases b2 with | some _ => cases hb | none => exact relResult_ok rfl
        | some y1 => cases b2 with | none => cases hb | some y2 => exact he.1 x1 x2 ha y1 y2 hb
  refine ⟨heq, fun x1 x2 hx y1 y2 hy => ?_⟩
  change RelResult Eq
    (core.cmp.PartialEq.ne.trait_default (_root_.AspisV2ClientPin8.core.option.Option.Insts.CoreCmpPartialEqOption e1) x1 y1)
    (core.cmp.PartialEq.ne.trait_default (_root_.AspisV2ProverPin8.core.option.Option.Insts.CoreCmpPartialEqOption e2) x2 y2)
  unfold core.cmp.PartialEq.ne.trait_default
  apply relResult_bind (heq x1 x2 hx y1 y2 hy)
  intro b1 b2 hb; subst hb; exact relResult_ok rfl

end V2.ClientProof.Iso8NK.GenThm8NK

-- Phase 2: `commit_helpers` (covers C2 commitment, sumcheck, FRI, openings, paths, and proof encoding)
run_cmd liftTermElabM do
  let roots := [
    ``ClientHashNK.AspisV2ClientPin8.f5w24_prover.commit_helpers
  ]
  let mut st : IsoState := {}
  for r in roots do
    let (thm, st') ← (proveDecl r).run st
    st := st'
    logInfo m!"OK {thm} (new={st.proved.toList.length}, indRels={st.indRels.toList.length})"

#print axioms V2.ClientProof.Iso8NK.GenThm8NK.ClientHashNK.AspisV2ClientPin8.f5w24_prover.commit_helpers
