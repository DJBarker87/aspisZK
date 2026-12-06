import AspisPrivacyCertificate63_69jy
import AspisPrivacyCertificate63_69jt
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Every original arithmetic raw phase has precisely its designated
before-state or absorbed-state window, including rejection prefixes. -/
theorem arithmetic_window_value69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (guard_added : sourcePublicCheck s.publicInput = true) (p : ArithPoint36s H s store) :
    windows56 s.publicInput.pubBytes.length (arithPointAddress36s p) =
      [if p.phase.val = 0 then p.z.before else p.z.absorbed] := by
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1
    (arith_point_shape36s H s store p)]
  unfold arithPointKind36s
  rw [winOff_rawPhase56 _ _ (winOff_semanticKind56 _ p.z.row) p.phase]
  simp only [Option.toList_some,List.map_cons,List.map_nil]
  congr 1
  by_cases zero_added : p.phase.val = 0
  · simp only [arithPointAddress36s,rowSlotRead36s,if_pos zero_added,semantic_state_read56]
  · simp only [arithPointAddress36s,rowSlotRead36s,if_neg zero_added]
    by_cases one_added : p.phase.val = 1
    · simp only [if_pos one_added,squeeze_state_read56]
    · simp only [if_neg one_added,advance_state_read56]

#print axioms arithmetic_window_value69
end PTOP.AspisPrivacyCertificate62
