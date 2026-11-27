import AspisDigScalarValues
import AspisR33Protocol
import AspisRows40Protocol

/-! Value-level bridge for the resumed claims row and the six final rows.
Payload slices are inputs; their codec correspondence is deliberately separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1

abbrev p := SelectedTranscriptParams.params

def framed (payload : Slice U8) : Bytes :=
  RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf

/-- The actual emitted resume, followed by the actual emitted scalar_k. -/
def resumed (H : Oracle) (saved : DigestBytes) (row : U8) (payload : Slice U8) := do
  let t ← aspis_r1_cost_probe.transcript.Transcript.resume (dig H) () saved
  let (q,t) ← aspis_r1_cost_probe.transcript.Transcript.scalar_k (dig H) t row payload
  Result.ok (absQM31 q,t)

/-- Byte sampler value for every final row, in unrestricted oracle coordinates. -/
theorem final_value (H : Oracle) (i : Nat) (lo : 33 ≤ i) (hi : i < 40)
    (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (eval H (LiteralByteSampler.samp i P (.payload m)).toProgram).2 =
      let a := H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)) i m.val)
      (TranscriptView.Value.ordinary (R0P.SemSource.semChal (step H a).1), (step H a).2) := by
  rw [LiteralByteSampler.eval_eq]
  have h := AspisRows40.Protocol.final_eval i lo hi (LiteralTranscript.erasePrefix P) m
    (fun a => H a.toBytes)
  change (eval (fun a => H a.toBytes)
    (UnifiedSampler.samp p AspisRows40.Protocol.hD i (LiteralTranscript.erasePrefix P) (.payload m)).toProgram).2 = _
  rw [h]
  simp only [UnifiedSampler.absorb]
  rw [← RawTranscriptFrameBytes.absorb_eq]
  simp only [AspisRows40.Protocol.squeeze_bytes, AspisRows40.Protocol.advance_bytes]
  rfl

/-- No rehash of the saved state: resume contributes no oracle operation.
The state argument is exactly the state selected from the model prefix. -/
theorem resumed_final_model (H : Oracle) (i : Nat) (lo : 33 ≤ i) (hi : i < 40)
    (row : U8) (hr : row.val = i) (P : LiteralTranscript.Prefix)
    (payload : Slice U8) (m : SelectedTranscriptParams.Message)
    (hm : m.val = framed payload) :
    let s := UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)
    (do let (q,t) ← resumed H (bytesOf s) row payload
        Result.ok (TranscriptView.Value.ordinary (algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact q), t.state)) =
      .ok ((eval H (LiteralByteSampler.samp i P (.payload m)).toProgram).2.1,
        bytesOf (eval H (LiteralByteSampler.samp i P (.payload m)).toProgram).2.2) := by
  have hs := Transcript.scalar_k_model H
    (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)) row (by omega) payload
  have he : resumed H (bytesOf (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P))) row payload =
      .ok (R0P.SemSource.qm31Sample (step H (H (RawTranscriptFrameBytes.absorb
        (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)) row.val (framed payload)))).1,
        (⟨bytesOf (step H (H (RawTranscriptFrameBytes.absorb
          (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)) row.val (framed payload)))).2, ()⟩ : Transcript.T)) := by
    simpa only [framed, resumed, aspis_r1_cost_probe.transcript.Transcript.resume,
      bind_tc_eq, bind_ok] using hs
  dsimp only
  rw [he, final_value H i lo hi P m]
  simp only [bind_tc_eq, bind_ok, hm, framed, hr]
  rfl

#print axioms final_value
#print axioms resumed_final_model
end AspisRefine.FinalRows
