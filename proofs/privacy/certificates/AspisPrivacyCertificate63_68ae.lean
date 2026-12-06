import AspisPrivacyCertificate63_68ad

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem scalar_qm4_all68 (a b : Q4) (i : Fin 4) : scalar68 (qm4 a b i) =
    (match i.val with
      | 0 => (scalar68 (a 0) * scalar68 (b 0) - scalar68 (a 1) * scalar68 (b 1)) + (2 * (scalar68 (a 2) * scalar68 (b 2) - scalar68 (a 3) * scalar68 (b 3)) - (scalar68 (a 2) * scalar68 (b 3) + scalar68 (a 3) * scalar68 (b 2)))
      | 1 => (scalar68 (a 0) * scalar68 (b 1) + scalar68 (a 1) * scalar68 (b 0)) + (2 * (scalar68 (a 2) * scalar68 (b 3) + scalar68 (a 3) * scalar68 (b 2)) + (scalar68 (a 2) * scalar68 (b 2) - scalar68 (a 3) * scalar68 (b 3)))
      | 2 => (scalar68 (a 0) * scalar68 (b 2) - scalar68 (a 1) * scalar68 (b 3)) + (scalar68 (a 2) * scalar68 (b 0) - scalar68 (a 3) * scalar68 (b 1))
      | _ => (scalar68 (a 0) * scalar68 (b 3) + scalar68 (a 1) * scalar68 (b 2)) + (scalar68 (a 2) * scalar68 (b 1) + scalar68 (a 3) * scalar68 (b 0))
    ) := by
  fin_cases i <;> first
    | exact scalar_qm4_068 a b
    | exact scalar_qm4_168 a b
    | exact scalar_qm4_268 a b
    | exact scalar_qm4_368 a b

theorem qm4_one68 (a : Q4) : qm4 a qone4 = a := by
  funext i
  apply scalar_injective68
  change scalar68 (qm4 a qone4 i) = scalar68 (a i)
  rw [scalar_qm4_all68]
  fin_cases i <;> norm_num [qone4,scalar68]

theorem qm4_one_left68 (a : Q4) : qm4 qone4 a = a := by
  funext i
  apply scalar_injective68
  change scalar68 (qm4 qone4 a i) = scalar68 (a i)
  rw [scalar_qm4_all68]
  fin_cases i <;> norm_num [qone4,scalar68]

#print axioms scalar_qm4_all68
#print axioms qm4_one68
#print axioms qm4_one_left68
end PTOP.AspisPrivacyCertificate62
