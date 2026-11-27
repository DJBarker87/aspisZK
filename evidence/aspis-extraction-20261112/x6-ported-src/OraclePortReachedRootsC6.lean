import OraclePortFrameShapesC6
import OraclePortParsedRootsC6
import OraclePortRootBytesC6

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisR1.OraclePortReachedRootsC6
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open OraclePortReachedRunC6
attribute [local irreducible] LiteralByteProtocol.protocol LiteralByteSampler.samp

def frameRow (k : Fin 3) : Nat := if k.val = 0 then 0 else if k.val = 1 then 2 else 30
def frames (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (k : Fin 3) : Bytes :=
  RawCutWordsFromView.frameFromView D (view (run D P H)) (frameRow k)
def selectors (k : Fin 3) : Fin 5 := if k.val = 2 then 3 else 2

theorem erased_index (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (row : Nat) (bound : row < 33) : ∃ c,
      (reached D P H).rounds[row]? = some (LiteralTranscript.erase ((input P H).proof row),c) := by
  refine ⟨(eval H (LiteralByteSampler.samp row
    ((LiteralByteProtocol.protocol D).transcript H (input P H).statement (input P H).proof row)
    ((input P H).proof row)).toProgram).2,?_⟩
  simp only [reached,LiteralTranscript.erasePrefix,transcript,List.getElem?_map,
    LiteralByteRunFacts.transcript_index D H (input P H).statement (input P H).proof 33 row bound,
    Option.map_some]


#print axioms erased_index
end AspisR1.OraclePortReachedRootsC6
end
