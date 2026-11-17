import AspisPinnedSecondFoldCertificates
import AspisPinnedSymbolicCertificates
import AspisPinnedMatchingRead

/-! Local reconstruction at a selected fibre. All hypotheses describe a
single decoded fibre and bounded coordinate certificates, not acceptance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower
open AspisV5FriConcreteEncoderCommutation AspisV5FriDegreeThreeCorrelatedAgreement

open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

/-- Resolve the selected second-tree payload while the parsed wire is symbolic. -/
theorem packed_second_selected (p : Parsed) (q : Fin 22 → Fin 262144)
    (i pos : Nat) (hp : selectedPosition q 2 i = some pos) :
    packed p q 2 i = some (OraclePortCompactDraft.slice p.wire (10055+pos*832+672) 128) := by
  rw [packed,hp]
  change some (OraclePortCompactDraft.slice
    (OraclePortCompactDraft.slice p.wire (10055+pos*832) 832) 672 128) = _
  rw [AspisRefine.PinnedCertificates.slice_slice p.wire (10055+pos*832) 832 672 128 (by omega)]

#print axioms packed_second_selected

/-- All four slots of a decoded selected leaf belong to the same fibre. -/
theorem selected_final_fibre (p : Parsed) (q : Fin 22 → Fin 262144)
    (i : Fin 65536) (bs : Bytes) (v : Fin 4 → WideExact)
    (hp : packed p q 2 i.val = some bs)
    (hd : FoldedLeafCodec.decodeFolded bs = some v) :
    (fun t => (words p q).final (AspisR1.childIndex i t)) = v := by
  funext t
  have hidx : MerkleIndexGeometry.foldedIndex (AspisR1.childIndex i t) = i := by
    apply Fin.ext
    simp only [MerkleIndexGeometry.foldedIndex,AspisR1.childIndex]
    omega
  have hslot : FoldedRecoveredWord.foldedSlot (AspisR1.childIndex i t) = t := by
    apply Fin.ext
    simp only [FoldedRecoveredWord.foldedSlot,AspisR1.childIndex]
    omega
  change FoldedRecoveredWord.wordOfPacked
    (packed p q 2 (MerkleIndexGeometry.foldedIndex (AspisR1.childIndex i t)).val)
    (AspisR1.childIndex i t) = _
  rw [hidx]
  rw [FoldedRecoveredWord.wordOfPacked_success _ bs v _ hp hd,hslot]

#print axioms selected_final_fibre

/-- Reconstruct the actual second-fold channels from certified evaluations. -/
theorem second_channels (V : Fin 262144 → WideExact) (i : Fin 65536)
    (c : Fin 4 → WideExact)
    (hv : (fun t => V (AspisR1.childIndex i t)) =
      radix4Evaluate (SecondFoldRestoration.x0 i) (SecondFoldRestoration.x1 i)
        (SecondFoldRestoration.x2 i) c) :
    (fun s => SecondFoldRestoration.channels V s i) = c := by
  change SecondFoldRestoration.transform i (fun t => V (AspisR1.childIndex i t)) = c
  rw [hv]
  exact SecondFoldRestoration.channel_encode_decode c i

/-- Cubic curve evaluation, proved before specializing the tower instance. -/
theorem cubic_horner {K : Type} [Field K] (c : Fin 4 → K) (alpha : K) :
    AspisV5FunctionalBatching.batchedDiscrepancy c alpha =
      horner alpha (List.ofFn c) := by
  rw [horner_ofFn]
  simp [AspisV5FunctionalBatching.batchedDiscrepancy,Fin.sum_univ_succ]
  ring

/-- The four-channel curve is a symbolic Horner evaluation. -/
theorem second_curve_horner (V : Fin 262144 → WideExact) (i : Fin 65536)
    (c : Fin 4 → WideExact) (alpha : WideExact)
    (hc : (fun s => SecondFoldRestoration.channels V s i) = c) :
    curveValue (SecondFoldRestoration.channels V) alpha i =
      horner alpha (List.ofFn c) := by
  change AspisV5FunctionalBatching.batchedDiscrepancy
    (fun s => SecondFoldRestoration.channels V s i) alpha = _
  rw [hc]
  exact cubic_horner c alpha

#print axioms cubic_horner

/-- Normalize the four evaluation slots before using concrete field cells. -/
theorem radix4_evaluate_normalized {K : Type} [Field K]
    (x0 x1 x2 a b c d : K) :
    radix4Evaluate x0 x1 x2 ![a,b,c,d] =
      ![(a+x2*c)+x0*(b+x2*d),(a+x2*c)-x0*(b+x2*d),
        (a-x2*c)+x1*(b-x2*d),(a-x2*c)-x1*(b-x2*d)] := by
  funext t
  fin_cases t <;> simp [radix4Evaluate] <;> ring

#print axioms radix4_evaluate_normalized
#print axioms second_channels
#print axioms second_curve_horner
end AspisRefine.PinnedArithmetic
