import R2LGluePrelude
import CompilerRowMaskFrame24
import CompilerRowAgreeCopy27
import CompilerRowPartialAgree23S7

/-!
# Mask frames of the SAME Stage 1–4 returned state (`R2LRepairMaskFrames`)

`I3.MaskFrame23`, `I3.MaskFrameCopy27` and `I3.MaskFramePartial` are discharged for the
`noised_c1'` array returned by the emitted Stage 2 masking of the SAME `Stage1To4SuccessWitness`
(its `hclone : clone compiled.semantic_c1 = ok noised_c1` and
`happly : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (.Ok val1, noised_c1')`).

The three theorems used are existing, compiled predecessors:
- `I3.mask_frame24`, `I3.mask_frame_copy27` (`CompilerRowMaskFrame24`, `CompilerRowAgreeCopy27`),
- `I3.mask_frame_partial` (`CompilerRowPartialAgree23S7`, branch `codex/f2-publication-20261202`,
  `evidence/v2carry-20261127/lean`), whose only extra premises are the two named library rows
  `CoreIteratorAny.rangeUsizeProver` and `CoreOptionResultCombinators.pairUsizeEqProver`
  (already premises of the Stage 8 theorem; `I3.MaskFramePartial` is the predicate
  "noised cell = compiler `semantic_c1` cell at the 30 partial cells").
No arrays are universally quantified: every statement is about `w.noised_c1'`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.Repair

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Causal PVSim.Prelude
open PTOP.R2L.Glue

theorem maskFrame23_of_witness {S : Type}
    (platform : I1.PlatformWord64)
    {st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S}
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {H : Hash} {attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets}
    {nonce : State} {store : S}
    (w : Stage1To4SuccessWitness st payment compiled H attempt nonce store) :
    I3.MaskFrame23 w.noised_c1' compiled :=
  I3.mask_frame24 platform compiled w.noised_c1 w.noised_c1' w.material w.val1
    w.hclone w.happly

theorem maskFrameCopy27_of_witness {S : Type}
    (platform : I1.PlatformWord64)
    {st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S}
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {H : Hash} {attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets}
    {nonce : State} {store : S}
    (w : Stage1To4SuccessWitness st payment compiled H attempt nonce store) :
    I3.MaskFrameCopy27 w.noised_c1' compiled :=
  I3.mask_frame_copy27 platform compiled w.noised_c1 w.noised_c1' w.material w.val1
    w.hclone w.happly

theorem maskFramePartial_of_witness {S : Type}
    (platform : I1.PlatformWord64)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    {st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S}
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {H : Hash} {attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets}
    {nonce : State} {store : S}
    (w : Stage1To4SuccessWitness st payment compiled H attempt nonce store) :
    I3.MaskFramePartial w.noised_c1' compiled :=
  I3.mask_frame_partial platform anyR pairEq compiled w.noised_c1 w.noised_c1' w.material
    w.val1 w.hclone w.happly

#print axioms maskFrame23_of_witness
#print axioms maskFrameCopy27_of_witness
#print axioms maskFramePartial_of_witness

end PTOP.R2L.Repair
end
