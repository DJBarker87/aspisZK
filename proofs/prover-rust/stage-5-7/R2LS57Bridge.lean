import R2LS57Sumcheck
import R2LModelOpening

/-!
# Stages 5–7 Value Bridge & Stage 7 → Stage 8 Handoff (`R2LS57Bridge`)

Assembles the Stages 5–7 value-level theorems (`R2LS57Interface`, `R2LS57Columns`,
`R2LS57Semantic`, `R2LS57Sumcheck`) and establishes the Stage 7 → Stage 8 value predicates
using the exact names and types from partner `gm-r2ls8`'s `R2LS8Interface.lean`
(`archive wip/privacy/pv-r2l-x8`, `evidence/r2l-pin3-20261202/lean-s8/R2LS8Interface.lean`).

Every theorem here obeys the pin3 value-bridge rules:
- Emitted side is a function of `ProverAspis` (`build_with_material`, `build_with_helper_mode`,
  `host_semantic.semantic_columns`, `host_sumcheck.prove_sumcheck_folded` at `realComposeInst`).
- Zero `Stage7SumcheckContracts`, zero `ComposeSpec`, zero `FoldedSumcheckHonest`.
- Zero read-equality, outcome, or success hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.X8

/-! ## 1. Value Predicates Matching `R2LS8Interface` (`PTOP.R2L.S8`) -/

/-- Exact value equality between an emitted `QM31` and a model `Q4 = Fin 4 → F4`
(identical to `PTOP.R2L.S8.qm31EqQ4`). -/
def qm31EqQ4 (q : aspis_core.field.QM31) (m : Q4) : Prop :=
  q.c0.a.val = (m 0).val ∧
  q.c0.b.val = (m 1).val ∧
  q.c1.a.val = (m 2).val ∧
  q.c1.b.val = (m 3).val

/-- Exact value equality between an emitted `SecureCirclePoint` and a model `Circle4 = Q4 × Q4`
(identical to `PTOP.R2L.S8.scpEqCircle4`). -/
def scpEqCircle4 (p : aspis_core.circle.SecureCirclePoint) (c : Circle4) : Prop :=
  qm31EqQ4 p.x c.1 ∧ qm31EqQ4 p.y c.2

/-- Exact value equality between an emitted `WideExact` and a model `E5 = Fin 8 → F4`
(identical to `PTOP.R2L.S8.wideExactEqE5`). -/
def wideExactEqE5 (w : aspis_core.field.wide_exact.WideExact) (e : E5) : Prop :=
  ∀ k : Fin 8, (PTOP.R2L.Facts.wideExactLimb w k).val = (e k).val

/-- Equivalence between our `qm31ToQ4` conversion (on canonical `QM31`) and `qm31EqQ4`. -/
theorem qm31EqQ4_of_toQ4 {q : aspis_core.field.QM31} {m : Q4}
    (hq : PVQM31.CanonQM31 q) (heq : qm31ToQ4 q = m) :
    qm31EqQ4 q m := by
  subst heq
  have ha : q.c0.a.val < 2147483647 := hq.1.1
  have hb : q.c0.b.val < 2147483647 := hq.1.2
  have hc : q.c1.a.val < 2147483647 := hq.2.1
  have hd : q.c1.b.val < 2147483647 := hq.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [qm31ToQ4, f4, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd]

/-- Canonical `QM31` implies `qm31EqQ4 q (qm31ToQ4 q)`. -/
theorem qm31EqQ4_self_of_canon {q : aspis_core.field.QM31} (hq : PVQM31.CanonQM31 q) :
    qm31EqQ4 q (qm31ToQ4 q) :=
  qm31EqQ4_of_toQ4 hq rfl

/-! ## 2. Refusal Error Mapping Table (All Stages 5–7 Refusals) -/

/-- Complete Stages 5–7 refusal error mapping in `ProverAspis.prover.semantic_error`:
- `ActivePole` (helper pole or round-9 sumcheck pole) → `verifier.Error.Rejected`;
- `EqualCirclePoints` (Stage 7 circle sampling) → `verifier.Error.Rejected`;
- `Public` (non-pole semantic stop: padding / length / helper sum) → `verifier.Error.Semantic`. -/
theorem stages5to7_refusal_error_map :
    prover.semantic_error r1_wire.Error.ActivePole = ok verifier.Error.Rejected ∧
    prover.semantic_error r1_wire.Error.EqualCirclePoints = ok verifier.Error.Rejected ∧
    prover.semantic_error r1_wire.Error.Public = ok verifier.Error.Semantic :=
  ⟨semantic_error_active_pole, semantic_error_equal_circle_points, semantic_error_public⟩

/-! ## 3. Stage 5–7 Backend Preservation for `Stage7To8Values` -/

/-- `stage5Backend0` satisfies the initial `R2LS8Interface` backend shape invariants
(`messages_len = 29`, `DomainLevelsOk`) directly from `Stage5EntryRelation`. -/
theorem stage5_backend0_invariants
    (H : Hash)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding}
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad) :
    let be0 := stage5Backend0 H domain messages0 c1_salts c2_salts
    be0.hash = H ∧
    be0.variant = .S2 ∧
    be0.messages.val.length = 29 ∧
    DomainLevelsOk be0.domain :=
  ⟨rfl, rfl, hEntry.messages0_len, hEntry.domain_ok⟩

/-- Direct link from `host_semantic.build_with_material` to `buildWithMaterialProgram`
at `stage5Backend0`, preserving `.2` for every oracle `H` and continuation `next`. -/
theorem stage5to7_emitted_source_link {A : Type} (platform : I1.PlatformWord64) (H : Hash)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    let be0 := stage5Backend0 H domain messages0 c1_salts c2_salts
    Aeneas.Std.bind
      (host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        be0 H .S2)
      (fun out => (eval H (next out)).2) =
      (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled noised_c1
        mask_only d_arr g_arr h1_pad_arr be0 H .S2 next)).2 :=
  build_with_material_source_program platform H
    (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
    (stage5Backend0 H domain messages0 c1_salts c2_salts) rfl .S2 next

#print axioms qm31EqQ4_of_toQ4
#print axioms qm31EqQ4_self_of_canon
#print axioms stages5to7_refusal_error_map
#print axioms stage5_backend0_invariants
#print axioms stage5to7_emitted_source_link

end PTOP.R2L.S57
end
