import F2AverageLanes

/-! Key projection for the actual checked scan, before assuming
anything about interpolation success or the selected submission. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open R0P AspisR1 AspisR1.SpendRelation AspisWideTower
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSConcreteInitialRuntimeJointCandidates
open AspisR1.PartialJointList
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open CompPoly CompPoly.GuruswamiSudan AspisRRFastDec
attribute [local irreducible] Finset.univ InitialResponses.Lambda jointCandidates Bank.run
  recoveredWords LiteralComputedCandidateExtract.extract CandidateListWitnessExtract.rows

private theorem list_key (pub : Public M31Exact) (ts : List Message) (w : Wspend)
    (h : ListWitnessExtract.extractList pub (ts.map CandidateListWitnessExtract.rows) = some w) :
    ∃ t ∈ ts, fromRows t = w.sk := by
  induction ts with
  | nil => simp [ListWitnessExtract.extractList] at h
  | cons t ts ih =>
    rw [List.map_cons,ListWitnessExtract.extractList] at h
    cases he : TraceWitnessExtract.extract pub (CandidateListWitnessExtract.rows t) with
    | none =>
      rw [he] at h
      obtain ⟨u,hu,hk⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem _ hu,hk⟩
    | some v =>
      rw [he] at h
      have e : v = w := Option.some.inj h
      subst v
      refine ⟨t,List.mem_cons_self,?_⟩
      unfold TraceWitnessExtract.extract at he
      split at he
      · contradiction
      · dsimp only at he
        split at he
        · rw [← Option.some.inj he]
          rfl
        · contradiction

theorem literal_key (pub : Public M31Exact) (W : Received)
    (decoded : Fin 29 → List (InitialMessage WideExact)) (w : Wspend)
    (h : LiteralComputedCandidateExtract.extract pub W decoded = some w) :
    w.sk ∈ keySet (projectWord keyLanes W) := by
  unfold LiteralComputedCandidateExtract.extract CandidateListWitnessExtract.extract at h
  obtain ⟨t,ht,hk⟩ := list_key pub (jointCandidates W decoded) w h
  rw [← hk]
  exact merged_key _ _ _ ht

theorem extFast_key {Publication : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) (w : Wspend)
    (h : extFast toIn D interp hok coins t pub = some w) :
    w.sk ∈ keySet (projectWord keyLanes (recoveredWords toIn D t pub)) := by
  unfold extFast at h
  dsimp only at h
  cases hp : SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes with
  | none => rw [hp,Option.bind_none] at h; contradiction
  | some decoded =>
    rw [hp,Option.bind_some] at h
    cases hr : Bank.run interp hok (recoveredWords toIn D t pub) coins with
    | none => rw [hr,Option.bind_none] at h; contradiction
    | some out =>
      rw [hr,Option.bind_some] at h
      exact literal_key decoded _ _ w h

#print axioms literal_key
#print axioms extFast_key
end AspisE2E.F2Average
