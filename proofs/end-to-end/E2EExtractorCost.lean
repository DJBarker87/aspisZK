import GSByteJointSpendExtractor

/-!
# E2EExtractorCost — M-F1-7 Stage B1: Poseidon2 query cost of the actual spend extractor

Cost-annotated copies of exactly the definitions on the Poseidon2 path of
`AspisR1.GSByteJointSpendExtractor.extract`.  Every mirror takes the width-16
permutation as an explicit parameter `π` and returns `(value, count)`, where the
count is incremented only by calls of that parameter.  For `π := R0P.poseidonPermutation`
each mirror's first component is proved equal to the original definition
(`*_fst` theorems, proved by unfolding), so the mirror computes the same output
as the extractor and the second component counts permutation calls.

Counting convention ("literal count"): every syntactic call site that the
definition mentions is counted once per evaluation of the enclosing term, with
no common-subexpression sharing and with every conjunct of `&&` evaluated.  This is
an upper bound on the number of permutation calls of any lazy or sharing evaluation
of the same term.

Coverage of the mirrors is audited mechanically by `#reach_audit` at the bottom:
it walks the constant dependency closure (definitions only) of the real extractor
and lists every definition that can reach `R0P.poseidonPermutation` and every
definition whose name mentions SHA.  The mirrored list must equal that list.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace AspisE2E.ExtractorCost

open R0P AspisR1 AspisR1.SpendRelation AspisWideTower AspisV8R15.ExactTowerBase
open AspisPool.V7PairLeafOccupancy

section Generic
variable {K : Type} [Field K] [DecidableEq K]

/-- The width-16 permutation as an explicit parameter. -/
abbrev Perm (K : Type) := (Fin 16 → K) → (Fin 16 → K)

/-- One counted sponge step (one permutation call). -/
def spongeStepP (π : Perm K) (s : Fin 16 → K) (chunk : Fin 8 → K) : (Fin 16 → K) × Nat :=
  (π (absorb s chunk), 1)

def ownerKeyP (π : Perm K) (sk : Fin 8 → K) : R0P.Digest K × Nat :=
  let r := spongeStepP π (spongeInit (0x4153_0001 : K) 8) sk
  (digestOf r.1, r.2)

def nullifierHashP (π : Perm K) (sk salt : Fin 8 → K) : R0P.Digest K × Nat :=
  let r1 := spongeStepP π (spongeInit (0x4153_0002 : K) 16) sk
  let r2 := spongeStepP π r1.1 salt
  (digestOf r2.1, r1.2 + r2.2)

def noteCommitmentP (π : Perm K) (pk : Fin 8 → K) (value asset : K) (salt : Fin 8 → K) :
    R0P.Digest K × Nat :=
  let chunk2 : Fin 8 → K := fun i =>
    if i.val = 0 then value else if i.val = 1 then asset else salt ⟨i.val - 2, by omega⟩
  let chunk3 : Fin 8 → K := fun i => if h : i.val < 2 then salt ⟨i.val + 6, by omega⟩ else 0
  let r1 := spongeStepP π (spongeInit (0x4153_0003 : K) 18) pk
  let r2 := spongeStepP π r1.1 chunk2
  let r3 := spongeStepP π r2.1 chunk3
  (digestOf r3.1, r1.2 + r2.2 + r3.2)

def nodeCompressP (π : Perm K) (left right : Fin 8 → K) : R0P.Digest K × Nat :=
  (digestOf (π (fun l =>
    if h : l.val < 8 then left ⟨l.val, h⟩
    else if l.val = 15 then right 7 - (1051521018 : K)
    else right ⟨l.val - 8, by omega⟩)), 1)

def merkleStepP (π : Perm K) (cur : R0P.Digest K) (bit : Bool) (sibling : R0P.Digest K) :
    R0P.Digest K × Nat :=
  if bit then nodeCompressP π sibling cur else nodeCompressP π cur sibling

def merkleRootAuxP (π : Perm K) (cur : R0P.Digest K) (path : Fin 24 → Bool × R0P.Digest K) :
    Nat → R0P.Digest K × Nat
  | 0 => (cur, 0)
  | n+1 =>
    if h : n < 24 then
      let r := merkleRootAuxP π cur path n
      let s := merkleStepP π r.1 (path ⟨n, h⟩).1 (path ⟨n, h⟩).2
      (s.1, r.2 + s.2)
    else merkleRootAuxP π cur path n

def merkleRootP (π : Perm K) (leaf : R0P.Digest K) (path : Fin 24 → Bool × R0P.Digest K) :
    R0P.Digest K × Nat :=
  merkleRootAuxP π leaf path 24

/-- `InputWitnessCheck.check`, with the commitment recomputed at each syntactic
occurrence exactly as the definition does (two occurrences). -/
def inputCheckP (π : Perm K) (pub : Public K) (value : K) (sk salt : R0P.Digest K)
    (path : Fin 24 → Bool × R0P.Digest K) (pair : PairLeaf K) : Bool × Nat :=
  let o1 := ownerKeyP π sk
  let n1 := noteCommitmentP π o1.1 value pub.assetId salt
  let nu := nullifierHashP π sk salt
  let o2 := ownerKeyP π sk
  let n2 := noteCommitmentP π o2.1 value pub.assetId salt
  let rt := merkleRootP π n2.1 path
  (InputWitnessCheck.pairValidCheck pair &&
    decide (pair.selectedOccupied (path 0).1 = 1) &&
    InputWitnessCheck.digestEqCheck (pair.selectedCommitment (path 0).1) n1.1 &&
    InputWitnessCheck.digestEqCheck (path 0).2
      (if (path 0).1 then pair.firstCommitment else pair.secondCommitment) &&
    InputWitnessCheck.digestEqCheck pub.nullifier nu.1 &&
    InputWitnessCheck.digestEqCheck pub.anchor rt.1,
   o1.2 + n1.2 + nu.2 + o2.2 + n2.2 + rt.2)

def recipientCommitmentP (π : Perm K) (pub : Public K) (w : Witness K) : R0P.Digest K × Nat :=
  noteCommitmentP π w.recipientOwner (w.outputValue.val : K) pub.assetId w.recipientSalt

def changeCommitmentP (π : Perm K) (pub : Public K) (w : Witness K) : R0P.Digest K × Nat :=
  noteCommitmentP π w.changeOwner (w.changeValue.val : K) pub.assetId w.changeSalt

def variantOutputCheckP (π : Perm K) (pub : Public K) (w : Witness K) : Bool × Nat :=
  match pub.variant with
  | .privateTransfer =>
      match pub.recipient with
      | none => (false, 0)
      | some recipient =>
          let c := recipientCommitmentP π pub w
          (InputWitnessCheck.digestEqCheck recipient c.1, c.2)
  | .withdrawal =>
      match pub.withdrawalAmount with
      | none => (false, 0)
      | some amount => (decide (amount = (w.outputValue.val : K)), 0)

def stepP (π : Perm K) (pub : Public K) (level : Fin 20) (cur : R0P.Digest K) : R0P.Digest K × Nat :=
  if digestBitZero pub level then nodeCompressP π cur (AppendNode.frozenEmpty level.castSucc)
  else nodeCompressP π (pub.snapshotFrontier level) cur

def pathPrefixP (π : Perm K) (pub : Public K) (leaf : R0P.Digest K) : Nat → R0P.Digest K × Nat
  | 0 => (leaf, 0)
  | n+1 =>
    if h : n < 20 then
      let r := pathPrefixP π pub leaf n
      let s := stepP π pub ⟨n, h⟩ r.1
      (s.1, r.2 + s.2)
    else pathPrefixP π pub leaf n

def outputPairP (π : Perm K) (pub : Public K) : Option (R0P.Digest K) × Nat :=
  match pub.variant with
  | .privateTransfer =>
      match pub.recipient with
      | none => (none, 0)
      | some r => let c := nodeCompressP π r pub.change; (some c.1, c.2)
  | .withdrawal => let c := nodeCompressP π pub.change (fun _ => 0); (some c.1, c.2)

def appendCheckP (π : Perm K) (pub : Public K) : Bool × Nat :=
  match outputPairP π pub with
  | (none, c) => (false, c)
  | (some pair, c) =>
      let a := pathPrefixP π pub pair 20
      if hc : digestCarry pub.nextPairIndex < 20 then
        let b := pathPrefixP π pub pair (digestCarry pub.nextPairIndex)
        (InputWitnessCheck.digestEqCheck pub.nextRoot a.1 &&
          InputWitnessCheck.digestEqCheck
            (pub.nextFrontier ⟨digestCarry pub.nextPairIndex, hc⟩) b.1,
         c + a.2 + b.2)
      else
        (InputWitnessCheck.digestEqCheck pub.nextRoot a.1 && true, c + a.2)

def checkP (π : Perm K) (pub : Public K) (w : Witness K) : Bool × Nat :=
  let ic := inputCheckP π pub (w.inputValue.val : K) w.sk w.salt w.path w.pair
  let cc := changeCommitmentP π pub w
  let vo := variantOutputCheckP π pub w
  let ap := appendCheckP π pub
  (PublicOptionShape.check pub && ic.1 &&
    decide (w.inputValue.val = w.outputValue.val + w.changeValue.val + pub.fee_amount.val) &&
    InputWitnessCheck.digestEqCheck pub.change cc.1 && vo.1 && ap.1,
   ic.2 + cc.2 + vo.2 + ap.2)

/-! ### Agreement with the original definitions at `π := poseidonPermutation` -/

theorem ownerKeyP_fst (sk : Fin 8 → K) :
    (ownerKeyP poseidonPermutation sk).1 = ownerKey sk := rfl
theorem nullifierHashP_fst (sk salt : Fin 8 → K) :
    (nullifierHashP poseidonPermutation sk salt).1 = nullifierHash sk salt := rfl
theorem noteCommitmentP_fst (pk : Fin 8 → K) (value asset : K) (salt : Fin 8 → K) :
    (noteCommitmentP poseidonPermutation pk value asset salt).1 =
      noteCommitment pk value asset salt := rfl
theorem nodeCompressP_fst (l r : Fin 8 → K) :
    (nodeCompressP poseidonPermutation l r).1 = nodeCompress l r := rfl

theorem ownerKeyP_snd (π : Perm K) (sk : Fin 8 → K) : (ownerKeyP π sk).2 = 1 := rfl
theorem nullifierHashP_snd (π : Perm K) (sk salt : Fin 8 → K) :
    (nullifierHashP π sk salt).2 = 2 := rfl
theorem noteCommitmentP_snd (π : Perm K) (pk : Fin 8 → K) (value asset : K)
    (salt : Fin 8 → K) : (noteCommitmentP π pk value asset salt).2 = 3 := rfl
theorem nodeCompressP_snd (π : Perm K) (l r : Fin 8 → K) :
    (nodeCompressP π l r).2 = 1 := rfl

theorem merkleStepP_fst (cur : R0P.Digest K) (bit : Bool) (sib : R0P.Digest K) :
    (merkleStepP poseidonPermutation cur bit sib).1 = merkleStep cur bit sib := by
  cases bit <;> rfl
theorem merkleStepP_snd (π : Perm K) (cur : R0P.Digest K) (bit : Bool) (sib : R0P.Digest K) :
    (merkleStepP π cur bit sib).2 = 1 := by
  cases bit <;> rfl

theorem merkleRootAuxP_fst (cur : R0P.Digest K) (path : Fin 24 → Bool × R0P.Digest K) (n : Nat) :
    (merkleRootAuxP poseidonPermutation cur path n).1 = merkleRootAux cur path n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < 24
    · simp only [merkleRootAuxP, merkleRootAux, dif_pos h, ih, merkleStepP_fst]
    · simp only [merkleRootAuxP, merkleRootAux, dif_neg h, ih]

theorem merkleRootAuxP_snd_le (π : Perm K) (cur : R0P.Digest K) (path : Fin 24 → Bool × R0P.Digest K)
    (n : Nat) : (merkleRootAuxP π cur path n).2 ≤ n := by
  induction n with
  | zero => simp [merkleRootAuxP]
  | succ n ih =>
    by_cases h : n < 24
    · simp only [merkleRootAuxP, dif_pos h, merkleStepP_snd]; omega
    · simp only [merkleRootAuxP, dif_neg h]; omega

theorem merkleRootP_fst (leaf : R0P.Digest K) (path : Fin 24 → Bool × R0P.Digest K) :
    (merkleRootP poseidonPermutation leaf path).1 = merkleRoot leaf path :=
  merkleRootAuxP_fst leaf path 24
theorem merkleRootP_snd_le (π : Perm K) (leaf : R0P.Digest K) (path : Fin 24 → Bool × R0P.Digest K) :
    (merkleRootP π leaf path).2 ≤ 24 := merkleRootAuxP_snd_le π leaf path 24

theorem inputCheckP_fst (pub : Public K) (value : K) (sk salt : R0P.Digest K)
    (path : Fin 24 → Bool × R0P.Digest K) (pair : PairLeaf K) :
    (inputCheckP poseidonPermutation pub value sk salt path pair).1 =
      InputWitnessCheck.check pub value sk salt path pair := by
  simp only [inputCheckP, InputWitnessCheck.check, ownerKeyP_fst, noteCommitmentP_fst,
    nullifierHashP_fst, merkleRootP_fst]

theorem inputCheckP_snd_le (π : Perm K) (pub : Public K) (value : K) (sk salt : R0P.Digest K)
    (path : Fin 24 → Bool × R0P.Digest K) (pair : PairLeaf K) :
    (inputCheckP π pub value sk salt path pair).2 ≤ 34 := by
  have := merkleRootP_snd_le π (noteCommitmentP π (ownerKeyP π sk).1 value pub.assetId salt).1 path
  simp only [inputCheckP, ownerKeyP_snd, noteCommitmentP_snd, nullifierHashP_snd]
  omega

theorem pathPrefixP_fst (pub : Public K) (leaf : R0P.Digest K) (n : Nat) :
    (pathPrefixP poseidonPermutation pub leaf n).1 = AppendPath.pathPrefix pub leaf n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < 20
    · have hs : (stepP poseidonPermutation pub ⟨n, h⟩
          (AppendPath.pathPrefix pub leaf n)).1 =
          AppendPath.step pub ⟨n, h⟩ (AppendPath.pathPrefix pub leaf n) := by
        unfold stepP AppendPath.step
        split <;> rfl
      simp only [pathPrefixP, AppendPath.pathPrefix, dif_pos h, ih, hs]
    · simp only [pathPrefixP, AppendPath.pathPrefix, dif_neg h, ih]

theorem stepP_snd (π : Perm K) (pub : Public K) (level : Fin 20) (cur : R0P.Digest K) :
    (stepP π pub level cur).2 = 1 := by
  unfold stepP; split <;> rfl

theorem pathPrefixP_snd_le (π : Perm K) (pub : Public K) (leaf : R0P.Digest K) (n : Nat) :
    (pathPrefixP π pub leaf n).2 ≤ n := by
  induction n with
  | zero => simp [pathPrefixP]
  | succ n ih =>
    by_cases h : n < 20
    · simp only [pathPrefixP, dif_pos h, stepP_snd]; omega
    · simp only [pathPrefixP, dif_neg h]; omega

theorem outputPairP_fst (pub : Public K) :
    (outputPairP poseidonPermutation pub).1 = outputPair pub := by
  unfold outputPairP outputPair
  cases hv : pub.variant <;> simp only []
  · cases hr : pub.recipient <;> rfl
  · rfl

theorem outputPairP_snd_le (π : Perm K) (pub : Public K) : (outputPairP π pub).2 ≤ 1 := by
  unfold outputPairP
  cases hv : pub.variant <;> simp only []
  · cases hr : pub.recipient <;> simp [nodeCompressP_snd]
  · simp [nodeCompressP_snd]

theorem appendCheckP_fst (pub : Public K) :
    (appendCheckP poseidonPermutation pub).1 = appendCheck pub := by
  have h := outputPairP_fst pub
  unfold appendCheckP appendCheck
  rcases hq : outputPairP poseidonPermutation pub with ⟨o, c⟩
  rw [hq] at h
  simp only [] at h
  subst h
  cases ho : outputPair pub with
  | none => rfl
  | some pair =>
    by_cases hc : digestCarry pub.nextPairIndex < 20
    · simp only [dif_pos hc, pathPrefixP_fst]
    · simp only [dif_neg hc, pathPrefixP_fst, Bool.and_true]

/-- The carry-prefix term is at most 19: the carry is a count of trailing ones
capped by 20, so below 20 means at most 19. -/
theorem appendCheckP_snd_le (π : Perm K) (pub : Public K) :
    (appendCheckP π pub).2 ≤ 40 := by
  have h1 := outputPairP_snd_le π pub
  unfold appendCheckP
  rcases hq : outputPairP π pub with ⟨o, c⟩
  rw [hq] at h1
  simp only [] at h1
  cases o with
  | none => simp only []; omega
  | some pair =>
    have ha := pathPrefixP_snd_le π pub pair 20
    by_cases hc : digestCarry pub.nextPairIndex < 20
    · have hb := pathPrefixP_snd_le π pub pair (digestCarry pub.nextPairIndex)
      simp only [dif_pos hc]
      omega
    · simp only [dif_neg hc]
      omega

theorem variantOutputCheckP_fst (pub : Public K) (w : Witness K) :
    (variantOutputCheckP poseidonPermutation pub w).1 = variantOutputCheck pub w := by
  unfold variantOutputCheckP variantOutputCheck
  cases hv : pub.variant <;> simp only []
  · cases hr : pub.recipient <;> rfl
  · cases ha : pub.withdrawalAmount <;> rfl

theorem variantOutputCheckP_snd_le (π : Perm K) (pub : Public K) (w : Witness K) :
    (variantOutputCheckP π pub w).2 ≤ 3 := by
  unfold variantOutputCheckP
  cases hv : pub.variant <;> simp only []
  · cases hr : pub.recipient <;> simp [recipientCommitmentP, noteCommitmentP_snd]
  · cases ha : pub.withdrawalAmount <;> simp

theorem checkP_fst (pub : Public K) (w : Witness K) :
    (checkP poseidonPermutation pub w).1 = check pub w := by
  simp only [checkP, check, inputCheckP_fst, changeCommitmentP, noteCommitmentP_fst,
    variantOutputCheckP_fst, appendCheckP_fst, changeCommitment]

end Generic

/-! ### The concrete extractor (`WideExact` traces, `M31Exact` witnesses) -/

open AspisR1.GSFixedInputDecoderFamily AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSConcreteReceivedWordInputs
open AspisWide.GSConcreteInitialRuntimeJointCandidates

/-- Mirror of `TraceWitnessExtract.extract`. -/
def traceExtractP (π : Perm M31Exact) (pub : Public M31Exact) (A : Trace WideExact) :
    Option Wspend × Nat :=
  match TraceValueDecode.decode A with
  | none => (none, 0)
  | some values =>
      let w := ComputableTraceWitness.fromTrace A values.1 values.2.1 values.2.2
      let r := checkP π pub w
      (if r.1 = true then some w else none, r.2)

theorem traceExtractP_fst (pub : Public M31Exact) (A : Trace WideExact) :
    (traceExtractP poseidonPermutation pub A).1 = TraceWitnessExtract.extract pub A := by
  unfold traceExtractP TraceWitnessExtract.extract
  cases hd : TraceValueDecode.decode A with
  | none => rfl
  | some values =>
    simp only []
    have h := checkP_fst pub (ComputableTraceWitness.fromTrace A values.1 values.2.1 values.2.2)
    change _ = (if checkM31 pub _ = true then _ else _)
    unfold checkM31
    rw [h]

theorem traceExtractP_snd_le (π : Perm M31Exact) (pub : Public M31Exact) (A : Trace WideExact) :
    (traceExtractP π pub A).2 ≤ 80 := by
  unfold traceExtractP
  cases hd : TraceValueDecode.decode A with
  | none => simp
  | some values =>
    simp only []
    have h1 := inputCheckP_snd_le π pub
      ((ComputableTraceWitness.fromTrace A values.1 values.2.1 values.2.2).inputValue.val : M31Exact)
      (ComputableTraceWitness.fromTrace A values.1 values.2.1 values.2.2).sk
      (ComputableTraceWitness.fromTrace A values.1 values.2.1 values.2.2).salt
      (ComputableTraceWitness.fromTrace A values.1 values.2.1 values.2.2).path
      (ComputableTraceWitness.fromTrace A values.1 values.2.1 values.2.2).pair
    have h2 := appendCheckP_snd_le π pub
    have h3 := variantOutputCheckP_snd_le π pub
      (ComputableTraceWitness.fromTrace A values.1 values.2.1 values.2.2)
    have h4 : (changeCommitmentP π pub
      (ComputableTraceWitness.fromTrace A values.1 values.2.1 values.2.2)).2 = 3 := rfl
    simp only [checkP]
    omega

/-- Mirror of `ListWitnessExtract.extractList`. -/
def listExtractP (π : Perm M31Exact) (pub : Public M31Exact) :
    List (Trace WideExact) → Option Wspend × Nat
  | [] => (none, 0)
  | A :: tail =>
      let r := traceExtractP π pub A
      match r.1 with
      | some w => (some w, r.2)
      | none => let s := listExtractP π pub tail; (s.1, r.2 + s.2)

theorem listExtractP_fst (pub : Public M31Exact) (traces : List (Trace WideExact)) :
    (listExtractP poseidonPermutation pub traces).1 = ListWitnessExtract.extractList pub traces := by
  induction traces with
  | nil => rfl
  | cons A tail ih =>
    simp only [listExtractP, ListWitnessExtract.extractList, traceExtractP_fst]
    cases TraceWitnessExtract.extract pub A with
    | some w => rfl
    | none => simpa only [] using ih

theorem listExtractP_snd_le (π : Perm M31Exact) (pub : Public M31Exact)
    (traces : List (Trace WideExact)) :
    (listExtractP π pub traces).2 ≤ 80 * traces.length := by
  induction traces with
  | nil => simp [listExtractP]
  | cons A tail ih =>
    have h := traceExtractP_snd_le π pub A
    simp only [listExtractP, List.length_cons]
    cases he : (traceExtractP π pub A).1 with
    | some w => simp only []; omega
    | none => simp only []; omega

/-- Mirror of `CandidateListWitnessExtract.extract`. -/
def candidateExtractP (π : Perm M31Exact) (pub : Public M31Exact)
    (candidates : List CandidateListWitnessExtract.Tuple) : Option Wspend × Nat :=
  listExtractP π pub (candidates.map CandidateListWitnessExtract.rows)

theorem candidateExtractP_fst (pub : Public M31Exact)
    (candidates : List CandidateListWitnessExtract.Tuple) :
    (candidateExtractP poseidonPermutation pub candidates).1 =
      CandidateListWitnessExtract.extract pub candidates :=
  listExtractP_fst pub _

theorem candidateExtractP_snd_le (π : Perm M31Exact) (pub : Public M31Exact)
    (candidates : List CandidateListWitnessExtract.Tuple) :
    (candidateExtractP π pub candidates).2 ≤ 80 * candidates.length := by
  have := listExtractP_snd_le π pub (candidates.map CandidateListWitnessExtract.rows)
  rw [List.length_map] at this
  exact this

/-- Mirror of `LiteralComputedCandidateExtract.extract`. -/
def literalExtractP (π : Perm M31Exact) (pub : Public M31Exact)
    (W : Fin 29 → InitialWord WideExact)
    (decodedLists : Fin 29 → List (InitialMessage WideExact)) : Option Wspend × Nat :=
  candidateExtractP π pub (jointCandidates W decodedLists)

theorem literalExtractP_fst (pub : Public M31Exact)
    (W : Fin 29 → InitialWord WideExact)
    (decodedLists : Fin 29 → List (InitialMessage WideExact)) :
    (literalExtractP poseidonPermutation pub W decodedLists).1 =
      LiteralComputedCandidateExtract.extract pub W decodedLists :=
  candidateExtractP_fst pub _

theorem literalExtractP_snd_le (π : Perm M31Exact) (pub : Public M31Exact)
    (W : Fin 29 → InitialWord WideExact)
    (decodedLists : Fin 29 → List (InitialMessage WideExact)) :
    (literalExtractP π pub W decodedLists).2 ≤ 8000 := by
  have h := candidateExtractP_snd_le π pub (jointCandidates W decodedLists)
  have hl := jointCandidates_length_le_100 W decodedLists
  unfold literalExtractP
  omega

attribute [local irreducible] AspisWide.GSConcreteInitialRuntimeJointCandidates.jointCandidates
  GSConcreteByteDecoderBank.run

/-- Continuation of the extractor after the decoder bank returned. -/
def afterBankP (π : Perm M31Exact) (pub : R0P.Public M31Exact)
    (W : Fin 29 → InitialWord WideExact) :
    Option (Results WideExact 5) → Option Wspend × Nat
  | none => (none, 0)
  | some out => literalExtractP π pub W (GSByteJointSpendExtractor.decodedLists W out)

theorem afterBankP_fst (pub : R0P.Public M31Exact) (W : Fin 29 → InitialWord WideExact)
    (o : Option (Results WideExact 5)) :
    (afterBankP poseidonPermutation pub W o).1 =
      o.bind fun out => LiteralComputedCandidateExtract.extract pub W
        (GSByteJointSpendExtractor.decodedLists W out) := by
  cases o with
  | none => rfl
  | some out =>
    simp only [Option.bind_some]
    exact literalExtractP_fst pub W (GSByteJointSpendExtractor.decodedLists W out)

theorem afterBankP_snd_le (π : Perm M31Exact) (pub : R0P.Public M31Exact)
    (W : Fin 29 → InitialWord WideExact) (o : Option (Results WideExact 5)) :
    (afterBankP π pub W o).2 ≤ 8000 := by
  cases o with
  | none => simp [afterBankP]
  | some out => exact literalExtractP_snd_le π pub W _

/-- Mirror of `GSByteJointSpendExtractor.extract`: the decoder bank (stages 1-3, no
permutation) followed by the counted candidate scan. -/
def extractP (π : Perm M31Exact) (pub : R0P.Public M31Exact)
    (W : Fin 29 → InitialWord WideExact) (V : Fin 5 → FinalWord WideExact)
    (coins : GSByteJointSpendExtractor.Coins) : Option Wspend × Nat :=
  afterBankP π pub W (GSConcreteByteDecoderBank.run (fromWords W V) coins)

/-- Same output as the real extractor. -/
theorem extractP_fst (pub : R0P.Public M31Exact)
    (W : Fin 29 → InitialWord WideExact) (V : Fin 5 → FinalWord WideExact)
    (coins : GSByteJointSpendExtractor.Coins) :
    (extractP poseidonPermutation pub W V coins).1 =
      GSByteJointSpendExtractor.extract pub W V coins := by
  unfold GSByteJointSpendExtractor.extract
  exact afterBankP_fst pub W _

/-- **Stage B1 (per spend).**  The real extractor makes at most 8000 permutation calls
(literal count: at most 100 candidates, at most 80 calls each). -/
theorem extractP_snd_le_8000 (π : Perm M31Exact) (pub : R0P.Public M31Exact)
    (W : Fin 29 → InitialWord WideExact) (V : Fin 5 → FinalWord WideExact)
    (coins : GSByteJointSpendExtractor.Coins) : (extractP π pub W V coins).2 ≤ 8000 :=
  afterBankP_snd_le π pub W _

/-- One accepted terminal spend on which the extractor is run. -/
structure SpendInstance where
  pub : R0P.Public M31Exact
  W : Fin 29 → InitialWord WideExact
  V : Fin 5 → FinalWord WideExact
  coins : GSByteJointSpendExtractor.Coins

/-- Number of Poseidon2 permutation calls of the real extractor on one spend instance
(`π := R0P.poseidonPermutation`), packaged with its bound so that the kernel never has to
compare it with the underlying (very large) term. -/
def SpendInstance.countBounded (s : SpendInstance) : {n : Nat // n ≤ 8000} :=
  ⟨(extractP poseidonPermutation s.pub s.W s.V s.coins).2,
   extractP_snd_le_8000 poseidonPermutation s.pub s.W s.V s.coins⟩

theorem SpendInstance.count_le (s : SpendInstance) : s.countBounded.1 ≤ 8000 :=
  s.countBounded.2

/-- Extractor total over `k` instances is at most `8000 * k`. -/
theorem extractor_total_le (k : Nat) (inst : Fin k → SpendInstance) :
    (∑ i, (inst i).countBounded.1) ≤ 8000 * k := by
  calc (∑ i, (inst i).countBounded.1) ≤ ∑ _i : Fin k, 8000 :=
        Finset.sum_le_sum fun i _ => SpendInstance.count_le (inst i)
    _ = 8000 * k := by simp [mul_comm]

/-- Accounting of the reduction `B = (A, Pool, E)` over `k` committed transactions:
adversary queries `Q_P`, the real extractor's instrumented count on each accepted
spend, and a per-transaction Pool count.  The Pool count is NOT derived here; its
bound `poolCount i ≤ 81` is the retained hypothesis. -/
structure ReductionQueryAccount (Q_P k Q_P_tot : Nat) where
  inst : Fin k → SpendInstance
  poolCount : Fin k → Nat
  total_eq : Q_P_tot = Q_P + (∑ i, (inst i).countBounded.1) + ∑ i, poolCount i
  pool_le : ∀ i, poolCount i ≤ 81

theorem ReductionQueryAccount.bound {Q_P k Q_P_tot : Nat}
    (a : ReductionQueryAccount Q_P k Q_P_tot) : Q_P_tot ≤ Q_P + 8081 * k := by
  have h1 := extractor_total_le k a.inst
  have h2 : (∑ i, a.poolCount i) ≤ ∑ _i : Fin k, 81 :=
    Finset.sum_le_sum fun i _ => a.pool_le i
  have h3 : (∑ _i : Fin k, 81) = 81 * k := by simp [mul_comm]
  have := a.total_eq
  omega

#print axioms extractP_fst
#print axioms extractP_snd_le_8000
#print axioms checkP_fst
#print axioms appendCheckP_snd_le
#print axioms extractor_total_le
#print axioms ReductionQueryAccount.bound

end AspisE2E.ExtractorCost

/-! ### Mechanical coverage audit -/
open Lean Elab Command in
/-- Walk the definition-only constant closure of `root`; print the number of
visited definitions, every definition that (transitively) reaches `target`, and
every visited definition whose name mentions `sha`. -/
elab "#reach_audit " root:ident " => " target:ident : command => do
  let env ← getEnv
  let r := root.getId
  let t := target.getId
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[r]
  let mut refs : Array (Name × Array Name) := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let us? : Option (Array Name) := match env.find? n with
      | some (.defnInfo v) => some v.value.getUsedConstants
      | some (.opaqueInfo v) => some v.value.getUsedConstants
      | _ => none
    if let some us := us? then
      refs := refs.push (n, us)
      stack := stack ++ us
  let mut reach : NameSet := NameSet.empty.insert t
  let mut changed := true
  while changed do
    changed := false
    for (n, us) in refs do
      if !reach.contains n && us.any reach.contains then
        reach := reach.insert n
        changed := true
  let rs := (reach.toList.filter (fun n => n != t)).map toString |>.toArray.qsort (· < ·)
  let shas := (visited.toList.filter (fun n => decide (((toString n).toLower.splitOn "sha2").length > 1))).map toString |>.toArray.qsort (· < ·)
  logInfo m!"visited definitions: {refs.size}\nreaching {t}: {rs.size}\n{rs}\nSHA-named: {shas}"

#reach_audit AspisR1.GSByteJointSpendExtractor.extract => R0P.poseidonPermutation
