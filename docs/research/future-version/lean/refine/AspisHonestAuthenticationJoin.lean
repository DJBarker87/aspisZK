import AspisHonestChosenAuthentication
import AspisHonestQueryDecode
import AspisHonestOracleSchedule

/-! The actual byte sampler selects the vector used by the authentication
constructor. Length of the stored authentication layout is symbolic. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestAuthenticationJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisR1
open HonestQueryWords HonestOracle HonestOracleRows HonestQueryScan

theorem wire_length (f region n0 n1 n2 certificate : Bytes)
    (hf : f.length = 10055) (hr : region.length = 22*832)
    (h0 : n0.length=32*296) (h1 : n1.length=32*296) (h2 : n2.length=32*254) :
    (HonestMergedWire.wire f region n0 n1 n2 certificate).length = 55431+certificate.length := by
  simp only [HonestMergedWire.wire, List.length_append, hf, hr, h0, h1, h2]
  omega

theorem byte_query_result (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (eval (oracle block) (LiteralByteSampler.samp 31 P (.payload m)).toProgram).2.1 =
      .queries (.ok (queryPrefix 22)) := by
  rw [HonestOracleSchedule.sampler_value]
  have result := HonestQueryDecode.actual_result (LiteralTranscript.erasePrefix P) m
  exact result

theorem byte_query_decode (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (match (eval (oracle block) (LiteralByteSampler.samp 31 P (.payload m)).toProgram).2.1 with
      | .queries (.ok xs) => LiteralQueryRead.decode xs
      | _ => none) = some HonestMergedOrder.queries := by
  rw [byte_query_result]
  exact HonestQueryDecode.decode_chosen

#print axioms wire_length
#print axioms byte_query_result
#print axioms byte_query_decode
end AspisRefine.HonestAuthenticationJoin
