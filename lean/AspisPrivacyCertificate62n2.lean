import AspisPrivacyCertificate62m0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate39P PTOP.ComposeTerminal31P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Pure coverage core. ADDED named premises: encoding round trip, original
cache membership, and inclusion of emitted reads in the internal trace. -/
theorem coverage_from_trace62 {A Pi : Type} (encode : Bytes → A) (byteOf : A → Bytes)
    (roundtrip_added : ∀ a, encode (byteOf a) = a) (es : Trace62)
    (cache : A → Option State) (out : Observation31 (Pi × List (Bytes × State)))
    (cached_added : ∀ e ∈ es, cache (encode e.1.2) = some e.2)
    (contained_added : ∀ e ∈ outputReads62 out, e ∈ es.map (fun ev => (ev.1.2,ev.2)))
    (S : Bytes → Prop) (a : A) (b : State)
    (decoded : det62 S out (byteOf a) = some b) : cache a = some b := by
  change detOfLog39 S (outputReads62 out) (byteOf a) = some b at decoded
  have member := contained_added (byteOf a,b) (detOfLog_some39 decoded).2
  obtain ⟨ev,hev,heq⟩ := List.mem_map.mp member
  have ha : ev.1.2 = byteOf a := congrArg Prod.fst heq
  have hv : ev.2 = b := congrArg Prod.snd heq
  have hc := cached_added ev hev
  rw [ha,hv,roundtrip_added] at hc
  exact hc

#print axioms coverage_from_trace62
end PTOP.AspisPrivacyCertificate62
