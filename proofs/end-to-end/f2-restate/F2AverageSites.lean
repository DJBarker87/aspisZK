import F2AverageScanTouch
import F2NightVerifierCampaign

/-! Accepted extractor inputs counted at their own journal positions. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open F2Night
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealWitnessGame
open AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.F2Law (firstObservation)
open AspisR1.SpendRelation (Wspend)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisWideTower (WideExact)
open CompPoly (CBivariate)

open AspisRREnv AspisRR.RealCoupling
variable {Request Publication Ctx : Type}
local notation "Item" => Entry AspisRR.Public Request Publication Bytes State Ctx
local notation "LogJ" => List (JournalEntry AspisRR.Public Request Publication Bytes State Ctx)
abbrev Site (B : Type) := List (Bytes × State) × B

def acceptedPub : Item → Option Publication
  | .event (.submitted _ pub true) => some pub
  | _ => none

def sites : List Item → (Nat → List (Bytes × State)) → List (Site Publication)
  | [], _ => []
  | e :: es, tbl => ((acceptedPub e).toList.map (fun p => (tbl 1,p))) ++
      sites es (fun n => tbl (n+1))

theorem sites_mem (L : List Item) (tbl : Nat → List (Bytes × State))
    (pos j : Nat) (pub : Publication)
    (he : L[pos]? = some (.event (.submitted j pub true))) :
    (tbl (pos+1),pub) ∈ sites L tbl := by
  induction L generalizing pos tbl with
  | nil => simp at he
  | cons e es ih =>
    rw [sites,List.mem_append]
    cases pos with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at he
      subst e
      exact Or.inl (by simp [acceptedPub])
    | succ n => exact Or.inr (ih (fun k => tbl (k+1)) n he)

theorem sites_le (L : List Item) (tbl : Nat → List (Bytes × State)) :
    (sites L tbl).length ≤ eventCount L isSubmitted := by
  induction L generalizing tbl with
  | nil => exact le_rfl
  | cons e es ih =>
    specialize ih (fun n => tbl (n+1))
    rw [sites,List.length_append,List.length_map]
    unfold eventCount at *
    cases e with
    | read => simpa [acceptedPub] using ih
    | event ev =>
      unfold isSubmitted at ih
      cases ev <;> simp [acceptedPub,isSubmitted] <;> try omega
      case submitted j p v => cases v <;> simp <;> omega

def journalSites (J : LogJ) := sites (entries J) (cTbl J)

theorem suffix_site (J K : LogJ) (j : Nat) (p : Publication) :
    (cTbl (J ++ [.inl (.event (.submitted j p true))]) ((entries J).length+1),p) ∈
      journalSites (J ++ .inl (.event (.submitted j p true)) :: K) := by
  have hl : (AspisRR.RealSimSplit.marked J).length = (entries J).length := by
    induction J with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [AspisRR.RealSimSplit.marked,entries,ih]
  have ht : cTbl (J ++ [.inl (.event (.submitted j p true))]) ((entries J).length+1) =
      cTbl (J ++ .inl (.event (.submitted j p true)) :: K) ((entries J).length+1) := by
    unfold cTbl
    rw [marked_append_inl,marked_append_inl,← hl,
      List.take_length_add_append,List.take_length_add_append]
    simp only [AspisRR.RealSimSplit.marked,List.take_succ_cons,List.take_zero]
    rw [cjour_append,cjour_append]
    rfl
  rw [ht]
  apply sites_mem _ _ _ j
  rw [entries_append,entries,List.getElem?_append_right (le_refl _),Nat.sub_self]
  rfl

#print axioms sites_mem
#print axioms sites_le
#print axioms suffix_site
end AspisE2E.F2Average
