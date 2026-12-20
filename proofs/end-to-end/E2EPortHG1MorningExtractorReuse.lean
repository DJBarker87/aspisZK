import E2EExtractorCost

/-! An outcome-preserving extractor implementation that uses one owner
key and one input commitment for both input checks. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.CountedExtraction

open R0P AspisR1 AspisR1.SpendRelation AspisWideTower AspisV8R15.ExactTowerBase
open AspisPool.V7PairLeafOccupancy AspisE2E.ExtractorCost
open AspisPool.AlgorithmicCircleDecoderV7 AspisR1.GSFixedInputDecoderFamily
open AspisWide.GSConcreteReceivedWordInputs AspisWide.GSConcreteInitialRuntimeJointCandidates

private def inputCheckShared (pi : Perm M31Exact) (pub : Public M31Exact)
    (w : Wspend) : Bool × Nat :=
  let owner := ownerKeyP pi w.sk
  let note := noteCommitmentP pi owner.1 (w.inputValue.val : M31Exact) pub.assetId w.salt
  let nullifier := nullifierHashP pi w.sk w.salt
  let root := merkleRootP pi note.1 w.path
  (InputWitnessCheck.pairValidCheck w.pair &&
    decide (w.pair.selectedOccupied (w.path 0).1 = 1) &&
    InputWitnessCheck.digestEqCheck (w.pair.selectedCommitment (w.path 0).1) note.1 &&
    InputWitnessCheck.digestEqCheck (w.path 0).2
      (if (w.path 0).1 then w.pair.firstCommitment else w.pair.secondCommitment) &&
    InputWitnessCheck.digestEqCheck pub.nullifier nullifier.1 &&
    InputWitnessCheck.digestEqCheck pub.anchor root.1,
    owner.2 + note.2 + nullifier.2 + root.2)

private theorem inputCheckShared_outcome (pi : Perm M31Exact) (pub : Public M31Exact)
    (w : Wspend) :
    (inputCheckShared pi pub w).1 =
      (inputCheckP pi pub (w.inputValue.val : M31Exact) w.sk w.salt w.path w.pair).1 := rfl

private theorem inputCheckShared_count (pi : Perm M31Exact) (pub : Public M31Exact)
    (w : Wspend) : (inputCheckShared pi pub w).2 ≤ 30 := by
  have root := merkleRootP_snd_le pi
    (noteCommitmentP pi (ownerKeyP pi w.sk).1 (w.inputValue.val : M31Exact) pub.assetId w.salt).1 w.path
  simp only [inputCheckShared, ownerKeyP_snd, noteCommitmentP_snd, nullifierHashP_snd]
  omega

private def checkShared (pi : Perm M31Exact) (pub : Public M31Exact) (w : Wspend) : Bool × Nat :=
  let ic := inputCheckShared pi pub w
  let cc := changeCommitmentP pi pub w
  let vo := variantOutputCheckP pi pub w
  let ap := appendCheckP pi pub
  (PublicOptionShape.check pub && ic.1 &&
    decide (w.inputValue.val = w.outputValue.val + w.changeValue.val + pub.fee_amount.val) &&
    InputWitnessCheck.digestEqCheck pub.change cc.1 && vo.1 && ap.1,
   ic.2 + cc.2 + vo.2 + ap.2)

private theorem checkShared_outcome (pi : Perm M31Exact) (pub : Public M31Exact) (w : Wspend) :
    (checkShared pi pub w).1 = (checkP pi pub w).1 := by
  simp only [checkShared, checkP, inputCheckShared_outcome]

private theorem checkShared_count (pi : Perm M31Exact) (pub : Public M31Exact) (w : Wspend) :
    (checkShared pi pub w).2 ≤ 76 := by
  have ic := inputCheckShared_count pi pub w
  have cc : (changeCommitmentP pi pub w).2 = 3 := rfl
  have vo := variantOutputCheckP_snd_le pi pub w
  have ap := appendCheckP_snd_le pi pub
  simp only [checkShared]
  omega

private def traceExtractShared (pi : Perm M31Exact) (pub : Public M31Exact) (trace : Trace WideExact) :
    Option Wspend × Nat :=
  match TraceValueDecode.decode trace with
  | none => (none, 0)
  | some values =>
      let w := ComputableTraceWitness.fromTrace trace values.1 values.2.1 values.2.2
      let checked := checkShared pi pub w
      (if checked.1 = true then some w else none, checked.2)

private theorem traceExtractShared_outcome (pi : Perm M31Exact) (pub : Public M31Exact)
    (trace : Trace WideExact) :
    (traceExtractShared pi pub trace).1 = (traceExtractP pi pub trace).1 := by
  unfold traceExtractShared traceExtractP
  cases TraceValueDecode.decode trace
  · rfl
  · simp only [checkShared_outcome]

private theorem traceExtractShared_count (pi : Perm M31Exact) (pub : Public M31Exact)
    (trace : Trace WideExact) :
    (traceExtractShared pi pub trace).2 ≤ 76 := by
  unfold traceExtractShared
  cases TraceValueDecode.decode trace
  · exact Nat.zero_le _
  · exact checkShared_count _ _ _

private def listExtractShared (pi : Perm M31Exact) (pub : Public M31Exact) :
    List (Trace WideExact) → Option Wspend × Nat
  | [] => (none, 0)
  | trace :: tail =>
      let here := traceExtractShared pi pub trace
      match here.1 with
      | some w => (some w, here.2)
      | none => let rest := listExtractShared pi pub tail; (rest.1, here.2 + rest.2)

private theorem listExtractShared_outcome (pi : Perm M31Exact) (pub : Public M31Exact)
    (traces : List (Trace WideExact)) :
    (listExtractShared pi pub traces).1 = (listExtractP pi pub traces).1 := by
  induction traces with
  | nil => rfl
  | cons trace tail ih =>
      simp only [listExtractShared, listExtractP, traceExtractShared_outcome]
      cases (traceExtractP pi pub trace).1
      · exact ih
      · rfl

private theorem listExtractShared_count (pi : Perm M31Exact) (pub : Public M31Exact)
    (traces : List (Trace WideExact)) :
    (listExtractShared pi pub traces).2 ≤ 76 * traces.length := by
  induction traces with
  | nil => exact Nat.zero_le _
  | cons trace tail ih =>
      have here := traceExtractShared_count pi pub trace
      simp only [listExtractShared, List.length_cons]
      cases (traceExtractShared pi pub trace).1 <;> simp only [] <;> omega

attribute [local irreducible] jointCandidates GSConcreteByteDecoderBank.run

private def afterBankShared (pi : Perm M31Exact) (pub : Public M31Exact)
    (W : Fin 29 → InitialWord WideExact) : Option (Results WideExact 5) → Option Wspend × Nat
  | none => (none, 0)
  | some out =>
      let candidates := jointCandidates W (GSByteJointSpendExtractor.decodedLists W out)
      listExtractShared pi pub (candidates.map CandidateListWitnessExtract.rows)

private theorem afterBankShared_outcome (pi : Perm M31Exact) (pub : Public M31Exact)
    (W : Fin 29 → InitialWord WideExact) (out : Option (Results WideExact 5)) :
    (afterBankShared pi pub W out).1 = (afterBankP pi pub W out).1 := by
  cases out
  · rfl
  · simp only [afterBankShared, afterBankP, literalExtractP, candidateExtractP, listExtractShared_outcome]

private theorem afterBankShared_count (pi : Perm M31Exact) (pub : Public M31Exact)
    (W : Fin 29 → InitialWord WideExact) (out : Option (Results WideExact 5)) :
    (afterBankShared pi pub W out).2 ≤ 7600 := by
  cases out with
  | none => exact Nat.zero_le _
  | some out =>
      have count := listExtractShared_count pi pub
        ((jointCandidates W (GSByteJointSpendExtractor.decodedLists W out)).map
          CandidateListWitnessExtract.rows)
      rw [List.length_map] at count
      have candidates := jointCandidates_length_le_100 W (GSByteJointSpendExtractor.decodedLists W out)
      exact count.trans (Nat.mul_le_mul_left 76 candidates)

attribute [local irreducible] afterBankShared afterBankP

/-- Use the original bank, candidates and acceptance checks. Share the
owner, input commitment and their intermediate results within each check. -/
def extractShared (pi : Perm M31Exact) (s : SpendInstance) : Option Wspend × Nat :=
  afterBankShared pi s.pub s.W (GSConcreteByteDecoderBank.run (fromWords s.W s.V) s.coins)

/-- The result, including early success position and rejection, is unchanged
for every permutation oracle. -/
theorem extractShared_outcome (pi : Perm M31Exact) (s : SpendInstance) :
    (extractShared pi s).1 = (extractP pi s.pub s.W s.V s.coins).1 := by
  rw [extractShared, extractP, afterBankShared_outcome]

theorem extractShared_matches (s : SpendInstance) :
    (extractShared poseidonPermutation s).1 =
      GSByteJointSpendExtractor.extract s.pub s.W s.V s.coins := by
  rw [extractShared, afterBankShared_outcome, afterBankP_fst, GSByteJointSpendExtractor.extract]

theorem extractShared_count (pi : Perm M31Exact) (s : SpendInstance) :
    (extractShared pi s).2 ≤ 7600 := by
  rw [extractShared]
  exact afterBankShared_count _ _ _ _

/-- The counted extractor specialized to the production model permutation. -/
def extractSharedPoseidon2 (s : SpendInstance) : Option Wspend × Nat :=
  extractShared poseidonPermutation s

theorem extractSharedPoseidon2_matches (s : SpendInstance) :
    (extractSharedPoseidon2 s).1 =
      GSByteJointSpendExtractor.extract s.pub s.W s.V s.coins :=
  extractShared_matches s

theorem extractSharedPoseidon2_count (s : SpendInstance) :
    (extractSharedPoseidon2 s).2 ≤ 7600 :=
  extractShared_count poseidonPermutation s

#print axioms extractSharedPoseidon2_matches
#print axioms extractSharedPoseidon2_count
#print axioms extractShared_outcome
#print axioms extractShared_matches
#print axioms extractShared_count

end AspisE2E.PortH.G1.CountedExtraction
