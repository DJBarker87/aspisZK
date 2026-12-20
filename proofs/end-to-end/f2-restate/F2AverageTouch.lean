import F2AveragePeek

/-! Every key returned by the literal checked scan was already
present in a first-block owner query on its executed path. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open IdealKeyRecovery F2WitnessIdeal F2CountExt WitnessHardnessN1
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P AspisR1 AspisR1.SpendRelation AspisWideTower
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open CompPoly CompPoly.GuruswamiSudan AspisRRFastDec
open AspisWide.GSConcreteInitialRuntimeJointCandidates
attribute [local irreducible] Finset.univ jointCandidates Bank.run recoveredWords checkQ

variable (F : PState → PState)

theorem check_first (pub : Public M31Exact) (w : Wspend) :
    (qs F (checkQ pub w))[0]? = some (ownerState w.sk) := by
  rw [checkQ,qs_bind,inputCheckQ,qs_bind]
  rfl

theorem trace_touch (pub : Public M31Exact) (t : Trace WideExact) (w : Wspend)
    (h : run F (traceExtractQ pub t) = some w) :
    ownerState w.sk ∈ qs F (traceExtractQ pub t) := by
  unfold traceExtractQ at h ⊢
  cases hd : TraceValueDecode.decode t with
  | none => rw [hd] at h; cases h
  | some v =>
    rw [hd] at h
    dsimp only at h ⊢
    rw [run_bind,run] at h
    split at h
    · rw [← Option.some.inj h,qs_bind]
      exact List.mem_append_left _ (List.mem_of_getElem? (check_first F pub _))
    · contradiction

theorem list_touch (pub : Public M31Exact) (ts : List (Trace WideExact)) (w : Wspend)
    (h : run F (listExtractQ pub ts) = some w) :
    ownerState w.sk ∈ qs F (listExtractQ pub ts) := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    rw [qs_listExtract_cons]
    rw [listExtractQ,run_bind] at h
    cases he : run F (traceExtractQ pub t) with
    | none =>
      rw [he] at h
      exact List.mem_append_right _ (ih h)
    | some v =>
      rw [he] at h
      have hv : v = w := Option.some.inj h
      subst v
      exact List.mem_append_left _ (trace_touch F pub t w he)

private def checked (parsed : Option (Public M31Exact)) (W : Received)
    (bank : Option Bank.BankResults) : PermQ M31Exact (Option Wspend) :=
  match parsed with
  | none => .ret none
  | some pub => match bank with
    | none => .ret none
    | some out => literalExtractQ pub W (Bank.decodedLists W out)

private theorem checked_touch (parsed : Option (Public M31Exact)) (W : Received)
    (bank : Option Bank.BankResults) (w : Wspend)
    (h : run F (checked parsed W bank) = some w) :
    ownerState w.sk ∈ qs F (checked parsed W bank) := by
  cases parsed with
  | none => cases h
  | some pub =>
    cases bank with
    | none => cases h
    | some out => exact list_touch F pub _ w h

theorem ext_touch {Publication : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) (w : Wspend)
    (h : run F (extFastQ toIn D interp hok coins t pub) = some w) :
    ownerState w.sk ∈ qs F (extFastQ toIn D interp hok coins t pub) := by
  exact checked_touch F (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes)
    (recoveredWords toIn D t pub) (Bank.run interp hok (recoveredWords toIn D t pub) coins) w h

#print axioms check_first
#print axioms trace_touch
#print axioms list_touch
#print axioms ext_touch
end AspisE2E.F2Average
