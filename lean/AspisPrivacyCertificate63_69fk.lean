import AspisPrivacyCertificate63_69fc
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeSeparation36sP
attribute [local irreducible] PVSim.PModel.offset
/-- A scalar consequence of the compiled closed tree-size formula. -/
theorem c2_count_large69 : 6 < PVSim.PModel.offset 18 (18+1) := by
  have size_added : PVSim.PModel.offset 18 (18+1) + 1 = 524288 := height18_count36s
  omega
#print axioms c2_count_large69
end PTOP.AspisPrivacyCertificate62
