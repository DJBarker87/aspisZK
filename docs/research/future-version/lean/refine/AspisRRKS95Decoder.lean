import AspisRRKS79Words
import AspisRows40FinalStarts

/-! Node-parameterized final-row decoder and its legacy instance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS95
open FS FS2 FS2.Duplex R0C.V3
open AspisR1 AspisR1.BinMerkle32Path AspisR1.TranscriptView
open AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open CanonicalCutEnrichedTranscript LiteralTableWordChoice LiteralDecoderEnrichment

/-- The table-only recovery used by the decoder, with the node grammar supplied. -/
def recoverFromTable (node : Children → Bytes) (T : Table Bytes State)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State) :
    Option BinMerkleLeafRecovery.LeafData :=
  let log := TableLogRepresentative.logOf T
  BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes node log)
    (BinMerkleRecordedLog.leaves tag width log) slots root

def words (node : Children → Bytes) (T0 T2 T30 : Table Bytes State)
    (root0 root2 root30 : State) : Words :=
  wordsFromMaps
    (fun q => (recoverFromTable node T0 0x71 480 (BinMultiproof.slots 18 q.val) root0).map Prod.fst)
    (fun q => (recoverFromTable node T2 0xf1 128 (BinMultiproof.slots 18 q.val) root2).map Prod.fst)
    (fun q => (recoverFromTable node T30 0x72 128 (BinMultiproof.slots 18 q.val) root30).map Prod.fst)

def choose (node : Children → Bytes) (_a : Bytes) (T : Table Bytes State)
    (P : ErasedPrefix) (m : ErasedMessage) : Words :=
  words node T T T (c1Root P m) (c2Root P m) (finalRoot P m)

def fin (node : Children → Bytes) (n : Nat) : AspisRows40.FinalByte.BDec := fun a T =>
  (RawPublicSelectionLift.select AspisRows40.FinalByte.L (AspisRows40.FinalByte.select n) a T).bind fun pub =>
    ((CanonicalRawTrace.decode AspisRows40.FinalByte.L a).bind fun ac =>
      AspisRows40.FinalByte.atCanonical pub n ac T).map fun r =>
        (r.1, r.2.1, fun x xs =>
          RawLiteralDecoderDensity.restore (choose node a T) (r.2.2 x xs))

def decoder (node : Children → Bytes) : AspisRows40.Starts.BDec :=
  AspisRows40.Starts.decAspis (fin node)

theorem recover_old (T : Table Bytes State) (tag : BinMerkle32Path.Byte) (width : Nat)
    (slots : List (Fin 2)) (root : State) :
    recoverFromTable nodeInput T tag width slots root =
      RawByteTableWordsBin.recoverFromTable T tag width slots root := by
  simp only [recoverFromTable, RawByteTableWordsBin.recoverFromTable,
    BinRawByteCutStability.recoverAt, AspisRR.RoundKS62.nodes_old]

theorem words_old (T0 T2 T30 : Table Bytes State) (r0 r2 r30 : State) :
    words nodeInput T0 T2 T30 r0 r2 r30 = RawByteTableWordsBin.words T0 T2 T30 r0 r2 r30 := by
  unfold words RawByteTableWordsBin.words RawByteTableWordsBin.c1Map
    RawByteTableWordsBin.c2Map RawByteTableWordsBin.foldedMap
  simp only [recover_old]

theorem choose_old (a : Bytes) (T : Table Bytes State) (P : ErasedPrefix) (m : ErasedMessage) :
    choose nodeInput a T P m = LiteralTableWordChoiceBin.choose a T P m := by
  exact words_old T T T _ _ _

theorem fin_old (n : Nat) : fin nodeInput n = AspisRows40.FinalByte.fin n := by
  funext a T
  have hc : choose nodeInput a T = LiteralTableWordChoiceBin.choose a T := by
    funext P m
    exact choose_old a T P m
  simp only [fin, AspisRows40.FinalByte.fin, hc]

theorem decoder_old : decoder nodeInput = AspisRows40.FinalStarts.decFinal := by
  have hf : fin nodeInput = AspisRows40.FinalByte.fin := funext fin_old
  exact congrArg AspisRows40.Starts.decAspis hf

#print axioms recover_old
#print axioms words_old
#print axioms choose_old
#print axioms fin_old
#print axioms decoder_old
end AspisRR.RoundKS95
end
