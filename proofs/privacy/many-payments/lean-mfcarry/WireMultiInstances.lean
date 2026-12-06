import WireMultiAdapter
import AttObservation

noncomputable section
open Classical
namespace ManySpend.WireMulti
open V1Close ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.AttSampler ManySpend.AttProvider

set_option autoImplicit false

/-- Attempt-free output adapter (`ManySpend2.AspisPublication.Publication`),
recovering the original `MultiTable.provider` / `MainMultiOwn` view as an instance. -/
def publicAdapter : OutputAdapter where
  Wire := ManySpend2.AspisPublication.Publication
  publicationStatement := ManySpend2.AspisPublication.Publication.statement
  verifyPub := some
  nativeReply := PublicProvider.nativeReply
  simReply := PublicSampler.wireReply
  obsReply := PublicSampler.observedWireReply
  native_compat := fun s store pc H serialize =>
    PublicProvider.native_wire_observed s store pc H serialize
  sim_compat := fun pivot P v pc pv tape serialize =>
    PublicSampler.callDraw_wire_observed pivot P.g P.base P.words (protocolLayout P)
      P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      v pc pv tape serialize

/-- Successful-attempt-index output adapter (`ManySpend.AttSampler.Wire = Publication × Nat`),
carrying the successful attempt index in the wire view. -/
def attAdapter : OutputAdapter where
  Wire := ManySpend.AttSampler.Wire
  publicationStatement := fun p => p.1.statement
  verifyPub := fun p => some p.1
  nativeReply := AttProvider.nativeReply
  simReply := AttSampler.wireReply
  obsReply := AttSampler.observedWireReply
  native_compat := fun s store pc H serialize =>
    AttProvider.native_wire_observed s store pc H serialize
  sim_compat := fun pivot P v pc pv tape serialize =>
    AttSampler.callDraw_wire_observed pivot P.g P.base P.words (protocolLayout P)
      P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      v pc pv tape serialize

end ManySpend.WireMulti
end
