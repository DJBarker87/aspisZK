import AspisPrivacyCertificate63_69as

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A native material entry discharges the environment prelude tests.
The ADDED entry is the original source structure, not a new row. -/
theorem material_entry_environment69 (H : Hash) (d : AttemptData) (pub : AspisRR.Public)
    (entry_added : MaterialEntry35 H d pub) :
    environment31 d.coins d.available d.store = none := by
  have absent_added : ¬∃ old ∈ d.store, old.2 = entry_added.sec.nonce := by
    intro reserved_added
    have reservation_added := entry_added.reservation
    simp [reserve,reserved_added] at reservation_added
  simp only [environment31,entry_added.secrets,if_neg absent_added]

#print axioms material_entry_environment69
end PTOP.AspisPrivacyCertificate62
