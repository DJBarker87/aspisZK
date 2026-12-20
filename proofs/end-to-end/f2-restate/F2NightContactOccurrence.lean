import F2NightFirstShared

/-! Recover the first handed source sharing a nullifier with the submission
selected by the frozen first-contact scan. The scan uses the complete book. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit
open AspisRR.RealComposition (filterMap_getElem?_inv)
open AspisWX
open AspisE2E.F2Law (firstObservation Observation)
open AspisR1.SpendRelation (Wspend)
open AspisRREnv (RealStatementTy realSourceParser)
open ManySpend (Request)

def sharedWith (s u : RealStatementTy) : Bool := decide (s.nullifier = u.nullifier)

theorem sharedWith_iff (s u : RealStatementTy) :
    sharedWith s u = true ↔ shares realSourceParser s u := by
  simp only [sharedWith, decide_eq_true_eq, shares, realSourceParser, List.mem_singleton]
  constructor
  · intro h
    exact ⟨s.nullifier, rfl, h⟩
  · rintro ⟨_, hs, hu⟩
    exact hs.symm.trans hu

variable {Secrets Witness Publication Q A Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Q A Unit Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment AspisRR.Public Witness Publication Q A Unit Seed)
variable (x0 : AspisRR.Public) (C : Campaign AspisRR.Public Witness Request Publication Q A Unit)
variable (extract : Extractor (Witness := Wspend) (Publication := Publication) (Q := Q) (A := A))
variable (d : Draw Secrets Q A Seed)

set_option hygiene false in
local notation "O" => pubOracle RP.base d.family
set_option hygiene false in
local notation "P" => witnessAdversaryFirst RP E realSourceParser () x0 C extract (wview d)
set_option hygiene false in
local notation "J" => qrunJ RP E (wview d) x0 C () RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
set_option hygiene false in
local notation "L" => simLog RP E () C d

omit extract in
theorem firstContactPos_qrun_sim :
    firstContactPos RP.base realSourceParser (entries (qeval O J).1.journal) =
      firstContactPos RP.base realSourceParser L := by
  have h := (qrunJ_sim RP E d x0 C () RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty).1
  rw [← firstContactPos_scrub RP.base realSourceParser x0, ← entries_scrubJ, h,
    entries_scrubJ, firstContactPos_scrub]
  rfl

theorem firstObservation_handed_sim :
    (firstObservation RP E realSourceParser () x0 C extract d).handed = honestStatements L := by
  change (qeval O P).2 = _
  rw [witnessAdversaryFirst, qeval_bind_done]
  exact (qrunJ_sim RP E d x0 C () RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty).2

private def checkedPublic : Entry AspisRR.Public Request Publication Q A Unit → Option AspisRR.Public
  | .event (.checked _ x true) => some x
  | _ => none

omit [DecidableEq Q] in
private theorem checkedPublic_some (e : Entry AspisRR.Public Request Publication Q A Unit)
    (x : AspisRR.Public) (h : checkedPublic e = some x) :
    ∃ i, e = .event (.checked i x true) := by
  cases e with
  | read => cases h
  | event e =>
    cases e <;> try cases h
    case checked i y ok =>
      cases ok with
      | false => cases h
      | true =>
        have he : y = x := Option.some.inj h
        exact ⟨i, by rw [he]⟩

omit [DecidableEq Q] in
private theorem checkedPublic_filter (log : List (Entry AspisRR.Public Request Publication Q A Unit)) :
    log.filterMap checkedPublic = honestStatements log := by
  unfold honestStatements
  congr 1
  funext e
  cases e with
  | read => rfl
  | event e =>
    cases e <;> try rfl
    case checked _ _ ok => cases ok <;> rfl

/-- The two positions index different lists. The selected accepted
submission uses the scan's position. The checked source is selected from
the complete honest book, so it may come later in the full journal. -/
theorem firstObservation_contact_occurrence (pos : Nat)
    (hpos : firstContactPos RP.base realSourceParser L = some pos) :
    ∃ j pub s u, ∃ (h : FirstSharedHanded (sharedWith s) O P u) (checkedPos call : Nat),
      L[pos]? = some (.event (.submitted j pub true)) ∧
      realSourceParser.parse (RP.base.publicationStatement pub) = some s ∧
      L[checkedPos]? = some (.event (.checked call h.publicInput true)) ∧
      honestStatements ((L).take checkedPos) = (honestStatements L).take h.handedIndex := by
  obtain ⟨j, pub, s, hsub, hs, _, _, u, hu, hshare⟩ :=
    firstContactPos_spec RP.base realSourceParser L pos hpos
  let xs := ((honestStatements L).filterMap realSourceParser.parse).filter (sharedWith s)
  have hmem : u ∈ xs := List.mem_filter.mpr ⟨hu, (sharedWith_iff s u).mpr hshare⟩
  cases he : xs with
  | nil => rw [he] at hmem; cases hmem
  | cons u0 tail =>
    have hh : (((qeval O P).2.filterMap realSourceParser.parse).filter (sharedWith s))[0]? =
        some u0 := by
      rw [show (qeval O P).2 = honestStatements L from
        firstObservation_handed_sim RP E x0 C extract d]
      change xs[0]? = some u0
      rw [he]
      rfl
    obtain ⟨h⟩ := firstSharedHanded_exists (sharedWith s) O P u0 hh
    have hget : ((L).filterMap checkedPublic)[h.handedIndex]? = some h.publicInput := by
      rw [checkedPublic_filter, ← firstObservation_handed_sim RP E x0 C extract d]
      exact h.getHanded
    obtain ⟨i, event, hi, hcheck, htake⟩ :=
      filterMap_getElem?_inv checkedPublic L h.handedIndex h.publicInput hget
    obtain ⟨call, rfl⟩ := checkedPublic_some event h.publicInput hcheck
    rw [checkedPublic_filter, checkedPublic_filter] at htake
    exact ⟨j, pub, s, u0, h, i, call, hsub, hs, hi, htake⟩

#print axioms sharedWith_iff
#print axioms firstContactPos_qrun_sim
#print axioms firstObservation_handed_sim
#print axioms firstObservation_contact_occurrence
end AspisE2E.F2Night
