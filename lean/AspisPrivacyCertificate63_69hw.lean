import AspisPrivacyCertificate63_69hg
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Exact material mask-address binding, with no execution premise. -/
theorem entry_mask_context69 (H : Hash) (d : AttemptData) (pub : AspisRR.Public)
    (entry : MaterialEntry35 H d pub) :
    entryMask35 H d pub entry = (maskFrame (entryContext35 H d pub entry) entry.sec.root).address := by
  unfold entryMask35 entryContext35
  rfl

/-- Pure executable/model stream-value projection. -/
theorem stream_code_value69 (H : Hash) (source : Bool) (seed : State) (count : Nat) (cursor : Cursor) :
    (eval H (streamCode source seed count cursor)).2.value = (stream H source seed count cursor).value := by
  rw [streamCode_eval]

/-- Original SourceDEntry mask success, in the exact executable streamCode
presentation. The entry carries the receipt; no new branch premise. -/
theorem sourceD_mask_receipt69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (entry : SourceDEntry36s H s store) :
    (eval H (streamCode false
      (H (maskFrame (entryContext35 H (sourceEntryData36s H s store entry.source) s.publicInput entry.source.entry)
        entry.source.entry.sec.root).address) 21375 initial)).2.value = some entry.maskWords := by
  simpa only [stream_code_value69,entryMask35,entryContext35] using entry.maskOk
#print axioms entry_mask_context69
#print axioms stream_code_value69
#print axioms sourceD_mask_receipt69
end PTOP.AspisPrivacyCertificate62
