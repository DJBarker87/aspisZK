import F2CountExtCheck

set_option autoImplicit false

noncomputable section

namespace AspisE2E.F2CountExt

open R0P AspisR1 AspisR1.SpendRelation AspisWideTower
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open CompPoly CompPoly.GuruswamiSudan
open AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSConcreteInitialRuntimeJointCandidates (jointCandidates)
open AspisE2E.ExtractorCost
open AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (extFastP extFastP_fst extFastP_snd_le_8000)

attribute [local irreducible] jointCandidates AspisRRFastDec.Bank.run

def traceExtractQ (pub : Public M31Exact) (trace : Trace WideExact) : PermQ M31Exact (Option Wspend) :=
  match TraceValueDecode.decode trace with
  | none => .ret none
  | some values =>
    let w := ComputableTraceWitness.fromTrace trace values.1 values.2.1 values.2.2
    (checkQ pub w).bind fun ok => .ret (if ok = true then some w else none)

theorem eval_traceExtract (p : Perm M31Exact) (pub : Public M31Exact) (trace : Trace WideExact) :
    evalCount p (traceExtractQ pub trace) = traceExtractP p pub trace := by
  unfold traceExtractQ traceExtractP
  cases TraceValueDecode.decode trace <;> simp only [eval_bind, eval_check, eval_ret, Nat.add_zero]

/-- Keep the original candidate order and stop on the first returned witness. -/
def listExtractQ (pub : Public M31Exact) : List (Trace WideExact) → PermQ M31Exact (Option Wspend)
  | [] => .ret none
  | trace :: tail => (traceExtractQ pub trace).bind fun result =>
    match result with
    | some w => .ret (some w)
    | none => listExtractQ pub tail

theorem eval_listExtract (p : Perm M31Exact) (pub : Public M31Exact) (traces : List (Trace WideExact)) :
    evalCount p (listExtractQ pub traces) = listExtractP p pub traces := by
  induction traces with
  | nil => rfl
  | cons trace tail ih =>
    simp only [listExtractQ, listExtractP, eval_bind, eval_traceExtract]
    cases (traceExtractP p pub trace).1 <;> simp only [eval_ret, Nat.add_zero, ih]

theorem qs_listExtract_cons (p : Perm M31Exact) (pub : Public M31Exact)
    (trace : Trace WideExact) (tail : List (Trace WideExact)) :
    qs p (listExtractQ pub (trace :: tail)) =
      qs p (traceExtractQ pub trace) ++
        (match run p (traceExtractQ pub trace) with
        | some _ => []
        | none => qs p (listExtractQ pub tail)) := by
  simp only [listExtractQ, F2WitnessIdeal.qs_bind]
  cases run p (traceExtractQ pub trace) <;> rfl

def literalExtractQ (pub : Public M31Exact) (W : Fin 29 → InitialWord WideExact)
    (decodedLists : Fin 29 → List (InitialMessage WideExact)) : PermQ M31Exact (Option Wspend) :=
  listExtractQ pub ((jointCandidates W decodedLists).map CandidateListWitnessExtract.rows)

theorem eval_literalExtract (p : Perm M31Exact) (pub : Public M31Exact)
    (W : Fin 29 → InitialWord WideExact) (decodedLists : Fin 29 → List (InitialMessage WideExact)) :
    evalCount p (literalExtractQ pub W decodedLists) = literalExtractP p pub W decodedLists :=
  eval_listExtract p pub _

/-- The existing parse, recovered words and decoder bank determine the explicit
permutation-query scan. A parse or bank failure returns no witness and makes no
explicit permutation query. -/
def extFastQ {Publication : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : AspisRRFastDec.InterpOK interp) (coins : AspisRRFastDec.Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) : PermQ M31Exact (Option Wspend) :=
  match SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes with
  | none => .ret none
  | some decoded =>
    let W := AspisRRFastDec.recoveredWords toIn D t pub
    match AspisRRFastDec.Bank.run interp hok W coins with
    | none => .ret none
    | some out => literalExtractQ decoded W (AspisRRFastDec.Bank.decodedLists W out)

private theorem eval_decodedScan (p : Perm M31Exact)
    (parsed : Option (Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (bank : Option AspisRRFastDec.Bank.BankResults) :
    evalCount p (match parsed with
      | none => .ret none
      | some decoded =>
        match bank with
        | none => .ret none
        | some out => literalExtractQ decoded W (AspisRRFastDec.Bank.decodedLists W out)) =
    (match parsed with
      | none => (none, 0)
      | some decoded =>
        match bank with
        | none => (none, 0)
        | some out => literalExtractP p decoded W (AspisRRFastDec.Bank.decodedLists W out)) := by
  cases parsed with
  | none => rfl
  | some decoded =>
    cases bank with
    | none => rfl
    | some out => exact eval_literalExtract p decoded _ _

theorem eval_extFast {Publication : Type} (p : Perm M31Exact)
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : AspisRRFastDec.InterpOK interp) (coins : AspisRRFastDec.Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) :
    evalCount p (extFastQ toIn D interp hok coins t pub) = extFastP p toIn D interp hok coins t pub := by
  exact eval_decodedScan p
    (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes)
    (AspisRRFastDec.recoveredWords toIn D t pub)
    (AspisRRFastDec.Bank.run interp hok (AspisRRFastDec.recoveredWords toIn D t pub) coins)

theorem run_extFast {Publication : Type} (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : AspisRRFastDec.InterpOK interp) (coins : AspisRRFastDec.Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) :
    run R0P.poseidonPermutation (extFastQ toIn D interp hok coins t pub) =
      AspisRRFastDec.extFast toIn D interp hok coins t pub := by
  have h := congrArg Prod.fst (eval_extFast R0P.poseidonPermutation toIn D interp hok coins t pub)
  exact h.trans (extFastP_fst toIn D interp hok coins t pub)

theorem qs_extFast_le_8000 {Publication : Type} (p : Perm M31Exact)
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : AspisRRFastDec.InterpOK interp) (coins : AspisRRFastDec.Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) :
    (qs p (extFastQ toIn D interp hok coins t pub)).length ≤ 8000 := by
  have h := congrArg Prod.snd (eval_extFast p toIn D interp hok coins t pub)
  change (qs p (extFastQ toIn D interp hok coins t pub)).length =
    (extFastP p toIn D interp hok coins t pub).2 at h
  exact h.trans_le (extFastP_snd_le_8000 p toIn D interp hok coins t pub)

#reach_audit AspisE2E.F2CountExt.literalExtractQ => R0P.poseidonPermutation
#reach_audit AspisE2E.F2CountExt.extFastQ => R0P.poseidonPermutation

#print axioms eval_traceExtract
#print axioms eval_listExtract
#print axioms qs_listExtract_cons
#print axioms eval_literalExtract
#print axioms eval_extFast
#print axioms run_extFast
#print axioms qs_extFast_le_8000

end AspisE2E.F2CountExt
