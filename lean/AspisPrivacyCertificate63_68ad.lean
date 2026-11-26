import AspisPrivacyCertificate63_68ac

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

theorem scalar_qm4_068 (a b : Q4) : scalar68 (qm4 a b 0) =
    (scalar68 (a 0) * scalar68 (b 0) - scalar68 (a 1) * scalar68 (b 1)) + (2 * (scalar68 (a 2) * scalar68 (b 2) - scalar68 (a 3) * scalar68 (b 3)) - (scalar68 (a 2) * scalar68 (b 3) + scalar68 (a 3) * scalar68 (b 2))) := by
  change scalar68 (fa4 (fs4 (fm4 (a 0) (b 0)) (fm4 (a 1) (b 1))) (fs4 (fm4 2 (fs4 (fm4 (a 2) (b 2)) (fm4 (a 3) (b 3)))) (fm4 1 (fa4 (fm4 (a 2) (b 3)) (fm4 (a 3) (b 2)))))) = (scalar68 (a 0) * scalar68 (b 0) - scalar68 (a 1) * scalar68 (b 1)) + (2 * (scalar68 (a 2) * scalar68 (b 2) - scalar68 (a 3) * scalar68 (b 3)) - (scalar68 (a 2) * scalar68 (b 3) + scalar68 (a 3) * scalar68 (b 2)))
  simp only [scalar_sub68,scalar_add68,scalar_mul68]
  norm_num [scalar68]

theorem scalar_qm4_168 (a b : Q4) : scalar68 (qm4 a b 1) =
    (scalar68 (a 0) * scalar68 (b 1) + scalar68 (a 1) * scalar68 (b 0)) + (2 * (scalar68 (a 2) * scalar68 (b 3) + scalar68 (a 3) * scalar68 (b 2)) + (scalar68 (a 2) * scalar68 (b 2) - scalar68 (a 3) * scalar68 (b 3))) := by
  change scalar68 (fa4 (fa4 (fm4 (a 0) (b 1)) (fm4 (a 1) (b 0))) (fa4 (fm4 2 (fa4 (fm4 (a 2) (b 3)) (fm4 (a 3) (b 2)))) (fm4 1 (fs4 (fm4 (a 2) (b 2)) (fm4 (a 3) (b 3)))))) = (scalar68 (a 0) * scalar68 (b 1) + scalar68 (a 1) * scalar68 (b 0)) + (2 * (scalar68 (a 2) * scalar68 (b 3) + scalar68 (a 3) * scalar68 (b 2)) + (scalar68 (a 2) * scalar68 (b 2) - scalar68 (a 3) * scalar68 (b 3)))
  simp only [scalar_sub68,scalar_add68,scalar_mul68]
  norm_num [scalar68]

theorem scalar_qm4_268 (a b : Q4) : scalar68 (qm4 a b 2) =
    (scalar68 (a 0) * scalar68 (b 2) - scalar68 (a 1) * scalar68 (b 3)) + (scalar68 (a 2) * scalar68 (b 0) - scalar68 (a 3) * scalar68 (b 1)) := by
  change scalar68 (fa4 (fs4 (fm4 (a 0) (b 2)) (fm4 (a 1) (b 3))) (fs4 (fm4 (a 2) (b 0)) (fm4 (a 3) (b 1)))) = (scalar68 (a 0) * scalar68 (b 2) - scalar68 (a 1) * scalar68 (b 3)) + (scalar68 (a 2) * scalar68 (b 0) - scalar68 (a 3) * scalar68 (b 1))
  simp only [scalar_sub68,scalar_add68,scalar_mul68]

theorem scalar_qm4_368 (a b : Q4) : scalar68 (qm4 a b 3) =
    (scalar68 (a 0) * scalar68 (b 3) + scalar68 (a 1) * scalar68 (b 2)) + (scalar68 (a 2) * scalar68 (b 1) + scalar68 (a 3) * scalar68 (b 0)) := by
  change scalar68 (fa4 (fa4 (fm4 (a 0) (b 3)) (fm4 (a 1) (b 2))) (fa4 (fm4 (a 2) (b 1)) (fm4 (a 3) (b 0)))) = (scalar68 (a 0) * scalar68 (b 3) + scalar68 (a 1) * scalar68 (b 2)) + (scalar68 (a 2) * scalar68 (b 1) + scalar68 (a 3) * scalar68 (b 0))
  simp only [scalar_sub68,scalar_add68,scalar_mul68]

#print axioms scalar_qm4_068
#print axioms scalar_qm4_168
#print axioms scalar_qm4_268
#print axioms scalar_qm4_368
end PTOP.AspisPrivacyCertificate62
