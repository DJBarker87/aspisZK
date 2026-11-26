import AspisPrivacyCertificate63_69dt

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33 material33

/-- An actual material entry gives a two-read header followed by its full
labelled material execution, including rejection exits. ADDED entry_added
is the original source entry, with entropy and reservation receipts. -/
theorem prelude_material_segment69 (H : Hash) (k : Nat) (d : AttemptData)
    (pub : AspisRR.Public) (entry_added : MaterialEntry35 H d pub) :
    ∃ header, (eval (nativeLabelHash36s H)
      (prelude33 k ⟨pub,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1 =
      header ++ (eval (nativeLabelHash36s H)
        (material33 k d.encoder d.witness (entryContext35 H d pub entry_added)
          entry_added.sec entry_added.nextStore)).1 ∧ header.length = 2 := by
  rw [entry_context_values36s,labelled_prelude_reads36s,entry_added.secrets]
  dsimp only
  have reservation_added : reserve (H pub.pubBytes) entry_added.sec.nonce d.store =
      some entry_added.nextStore := entry_added.reservation
  rw [reservation_added]
  exact ⟨_,rfl,rfl⟩

#print axioms prelude_material_segment69
end PTOP.AspisPrivacyCertificate62
