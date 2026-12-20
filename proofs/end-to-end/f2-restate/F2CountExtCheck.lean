import F2CountExtSponge

set_option autoImplicit false

namespace AspisE2E.F2CountExt

open R0P AspisR1 AspisR1.SpendRelation
open AspisPool.V7PairLeafOccupancy (PairLeaf)
open AspisE2E.ExtractorCost

variable {K : Type} [Field K] [DecidableEq K]

/-- Keep both commitment evaluations and the literal count of every conjunct. -/
def inputCheckQ (pub : Public K) (value : K) (sk salt : Digest K)
    (path : Fin 24 → Bool × Digest K) (pair : PairLeaf K) : PermQ K Bool :=
  (ownerKeyQ sk).bind fun o1 =>
  (noteCommitmentQ o1 value pub.assetId salt).bind fun n1 =>
  (nullifierHashQ sk salt).bind fun nu =>
  (ownerKeyQ sk).bind fun o2 =>
  (noteCommitmentQ o2 value pub.assetId salt).bind fun n2 =>
  (merkleRootAuxQ n2 path 24).bind fun root =>
  .ret (InputWitnessCheck.pairValidCheck pair &&
    decide (pair.selectedOccupied (path 0).1 = 1) &&
    InputWitnessCheck.digestEqCheck (pair.selectedCommitment (path 0).1) n1 &&
    InputWitnessCheck.digestEqCheck (path 0).2
      (if (path 0).1 then pair.firstCommitment else pair.secondCommitment) &&
    InputWitnessCheck.digestEqCheck pub.nullifier nu &&
    InputWitnessCheck.digestEqCheck pub.anchor root)

theorem eval_inputCheck (p : Perm K) (pub : Public K) (value : K) (sk salt : Digest K)
    (path : Fin 24 → Bool × Digest K) (pair : PairLeaf K) :
    evalCount p (inputCheckQ pub value sk salt path pair) =
      inputCheckP p pub value sk salt path pair := by
  simp only [inputCheckQ, inputCheckP, merkleRootP, eval_bind, eval_ret, eval_ownerKey,
    eval_noteCommitment, eval_nullifierHash, eval_merkleRootAux, Nat.add_zero, Nat.add_assoc]

def variantOutputCheckQ (pub : Public K) (w : Witness K) : PermQ K Bool :=
  match pub.variant with
  | .privateTransfer =>
    match pub.recipient with
    | none => .ret false
    | some recipient =>
      (noteCommitmentQ w.recipientOwner (w.outputValue.val : K) pub.assetId w.recipientSalt).bind
        fun commitment => .ret (InputWitnessCheck.digestEqCheck recipient commitment)
  | .withdrawal =>
    match pub.withdrawalAmount with
    | none => .ret false
    | some amount => .ret (decide (amount = (w.outputValue.val : K)))

theorem eval_variantOutputCheck (p : Perm K) (pub : Public K) (w : Witness K) :
    evalCount p (variantOutputCheckQ pub w) = variantOutputCheckP p pub w := by
  cases hv : pub.variant with
  | privateTransfer =>
    cases hr : pub.recipient <;>
      simp only [variantOutputCheckQ, variantOutputCheckP, hv, hr, recipientCommitmentP,
        eval_bind, eval_ret, eval_noteCommitment, Nat.add_zero]
  | withdrawal =>
    cases ha : pub.withdrawalAmount <;>
      simp only [variantOutputCheckQ, variantOutputCheckP, hv, ha, eval_ret]

def stepQ (pub : Public K) (level : Fin 20) (cur : Digest K) : PermQ K (Digest K) :=
  if digestBitZero pub level then nodeCompressQ cur (AppendNode.frozenEmpty level.castSucc)
  else nodeCompressQ (pub.snapshotFrontier level) cur

omit [DecidableEq K] in
theorem eval_step (p : Perm K) (pub : Public K) (level : Fin 20) (cur : Digest K) :
    evalCount p (stepQ pub level cur) = stepP p pub level cur := by
  unfold stepQ stepP
  split <;> exact eval_nodeCompress p _ _

def pathPrefixQ (pub : Public K) (leaf : Digest K) : Nat → PermQ K (Digest K)
  | 0 => .ret leaf
  | n+1 =>
    if h : n < 20 then (pathPrefixQ pub leaf n).bind (stepQ pub ⟨n, h⟩)
    else pathPrefixQ pub leaf n

omit [DecidableEq K] in
theorem eval_pathPrefix (p : Perm K) (pub : Public K) (leaf : Digest K) (n : Nat) :
    evalCount p (pathPrefixQ pub leaf n) = pathPrefixP p pub leaf n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < 20
    · simp only [pathPrefixQ, pathPrefixP, dite_eq_left h, eval_bind, ih, eval_step]
    · simpa only [pathPrefixQ, pathPrefixP, dite_eq_right h] using ih

def outputPairQ (pub : Public K) : PermQ K (Option (Digest K)) :=
  match pub.variant with
  | .privateTransfer =>
    match pub.recipient with
    | none => .ret none
    | some r => (nodeCompressQ r pub.change).bind fun digest => .ret (some digest)
  | .withdrawal => (nodeCompressQ pub.change (fun _ => 0)).bind fun digest => .ret (some digest)

omit [DecidableEq K] in
theorem eval_outputPair (p : Perm K) (pub : Public K) :
    evalCount p (outputPairQ pub) = outputPairP p pub := by
  cases hv : pub.variant with
  | privateTransfer =>
    cases hr : pub.recipient <;>
      simp only [outputPairQ, outputPairP, hv, hr, eval_bind, eval_ret, eval_nodeCompress, Nat.add_zero]
  | withdrawal =>
    simp only [outputPairQ, outputPairP, hv, eval_bind, eval_ret, eval_nodeCompress, Nat.add_zero]

def appendCheckQ (pub : Public K) : PermQ K Bool :=
  (outputPairQ pub).bind fun result =>
    match result with
    | none => .ret false
    | some pair => (pathPrefixQ pub pair 20).bind fun root =>
      if hc : digestCarry pub.nextPairIndex < 20 then
        (pathPrefixQ pub pair (digestCarry pub.nextPairIndex)).bind fun carry =>
          .ret (InputWitnessCheck.digestEqCheck pub.nextRoot root &&
            InputWitnessCheck.digestEqCheck (pub.nextFrontier ⟨digestCarry pub.nextPairIndex, hc⟩) carry)
      else .ret (InputWitnessCheck.digestEqCheck pub.nextRoot root && true)

theorem eval_appendCheck (p : Perm K) (pub : Public K) :
    evalCount p (appendCheckQ pub) = appendCheckP p pub := by
  unfold appendCheckQ appendCheckP
  rw [eval_bind, eval_outputPair]
  obtain ⟨result, count⟩ := outputPairP p pub
  cases result with
  | none => simp only [eval_ret, Nat.add_zero]
  | some pair =>
    by_cases h : digestCarry pub.nextPairIndex < 20
    · simp only [dite_eq_left h, eval_bind, eval_ret, eval_pathPrefix, Nat.add_zero, Nat.add_assoc]
    · simp only [dite_eq_right h, eval_bind, eval_ret, eval_pathPrefix, Nat.add_zero]

def checkQ (pub : Public K) (w : Witness K) : PermQ K Bool :=
  (inputCheckQ pub (w.inputValue.val : K) w.sk w.salt w.path w.pair).bind fun inputOk =>
  (noteCommitmentQ w.changeOwner (w.changeValue.val : K) pub.assetId w.changeSalt).bind fun change =>
  (variantOutputCheckQ pub w).bind fun outputOk =>
  (appendCheckQ pub).bind fun appendOk =>
  .ret (PublicOptionShape.check pub && inputOk &&
    decide (w.inputValue.val = w.outputValue.val + w.changeValue.val + pub.fee_amount.val) &&
    InputWitnessCheck.digestEqCheck pub.change change && outputOk && appendOk)

theorem eval_check (p : Perm K) (pub : Public K) (w : Witness K) :
    evalCount p (checkQ pub w) = checkP p pub w := by
  simp only [checkQ, checkP, changeCommitmentP, eval_bind, eval_ret, eval_inputCheck,
    eval_noteCommitment, eval_variantOutputCheck, eval_appendCheck, Nat.add_zero, Nat.add_assoc]

#print axioms eval_inputCheck
#print axioms eval_variantOutputCheck
#print axioms eval_pathPrefix
#print axioms eval_outputPair
#print axioms eval_appendCheck
#print axioms eval_check

end AspisE2E.F2CountExt
