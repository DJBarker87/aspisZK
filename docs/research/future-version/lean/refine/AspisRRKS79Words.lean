import AspisRRKS78CutChecks
import AspisRec40Frames

/-! Node-address-parametric binary word recovery from the three commitment cuts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS79
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleLeafRecovery
open RawCutWordsFromView CanonicalCutEnrichedTranscript

/-- Recover one packed word from a cut using the supplied node address. -/
def cutMap (node : Children → Bytes) (tag : BinMerkle32Path.Byte) (width : Nat)
    (tr : List (Bytes × State)) (frame : Bytes) (root : State) (i : Nat) : Option Bytes :=
  (recover (AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut tr frame))
    (BinMerkleRecordedLog.leaves tag width (BinRawByteCutRecovery.cut tr frame))
    (BinMultiproof.slots 18 i) root).map Prod.fst

def wordsFromRun (node : Children → Bytes) (decoder : LiteralByteProtocol.Decoder)
    (v : RawCutProverCompiler.RunView) : Words :=
  let f0 := frameFromView decoder v 0
  let f2 := frameFromView decoder v 2
  let f30 := frameFromView decoder v 30
  wordsFromMaps
    (fun i => cutMap node 0x71 480 v.1 f0 (rootFrom 8 f0) i.val)
    (fun i => cutMap node 0xf1 128 v.1 f2 (rootFrom 8 f2) i.val)
    (fun i => cutMap node 0x72 128 v.1 f30 (rootFrom 9 f30) i.val)

/-- Equal frames and their recorded cuts give equal recovered words, for any node address. -/
theorem words_eq_of_cuts (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (v w : RawCutProverCompiler.RunView)
    (frames : ∀ i ∈ [0, 2, 30], frameFromView D v i = frameFromView D w i)
    (cuts : ∀ i ∈ [0, 2, 30], BinRawByteCutRecovery.cut v.1 (frameFromView D w i) =
      BinRawByteCutRecovery.cut w.1 (frameFromView D w i)) :
    wordsFromRun node D v = wordsFromRun node D w := by
  unfold wordsFromRun
  rw [frames 0 (by simp), frames 2 (by simp), frames 30 (by simp)]
  unfold cutMap
  dsimp only
  rw [cuts 0 (by simp), cuts 2 (by simp), cuts 30 (by simp)]

#print axioms words_eq_of_cuts
end AspisRR.RoundKS79
end
