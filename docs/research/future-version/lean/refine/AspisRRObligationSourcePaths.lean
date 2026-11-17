import AspisRROriginPath
import AspisRRTightScope

set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.ReadScope AspisRR.OriginPath

/-- Privacy must attach each annotated transcript-state source site to its
actual publicInit/root and chronological frame-producing reads. path is DATA
from the concrete source grammar: (root, reverse chronological suffixes).
It must not be synthesized from the final adversarial statement. Every path
read precedes the annotated read; labels/roots are this call's draws. This
Prop does not claim that all decFinal starts are annotated: decoder/source
coverage and equal-shape attachment of a final transcript remain RR proof
obligations. publicBytes must be the actual served-public byte encoding. -/
def SourcePaths (S : Simulator) (publicBytes : Public → Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (path : Public → History → CallRecord → Nat → Option (State × List Bytes)) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ H,
    (∀ av ∈ h.log ++ ow.1.log, av.2 = H av.1) →
    ∀ i av root suffixes,
      ow.1.log[i]? = some av → path x h ow.1 i = some (root,suffixes) →
      root ∈ (drawn x h ow.1).roots ∧
      Recorded H (h.log ++ ow.1.log.take i) (publicBytes x) root suffixes ∧
      av.1.take 32 = bytes (state H (publicBytes x) root suffixes)
end AspisRR.Obligations
end
