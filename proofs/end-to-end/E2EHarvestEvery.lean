import E2EHarvestNodeLedger
import E2EPortHG1MorningWitnessCache

set_option autoImplicit false
namespace AspisE2E.HarvestCache
open AspisE2E.UtxoConservation
open AspisE2E.PortH.G1.WitnessCache AspisE2E.PortH.G1.CountedExtraction
open AspisE2E.PortH.G1.NoteOwnerCollision AspisE2E.PortH.Night.Cost
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Read each cached success once. No context equality, service predicate or
submission choice is evaluated by this scan. -/
def every (cache : RecoveryCache) : List SpendWitness :=
  cache.filterMap fun entry => entry.1.bind Prod.snd

theorem lookup_every (r : CampaignSubmission) (runs : List CampaignSubmission)
    (cache : RecoveryCache) (w : SpendWitness) (h : lookup r runs cache = some w) :
    w ∈ every cache := by
  classical
  induction runs generalizing cache with
  | nil => simp [lookup] at h
  | cons a tail ih =>
    cases cache with
    | nil => simp [lookup] at h
    | cons e es =>
      rw [lookup] at h
      split at h
      · exact List.mem_filterMap.mpr ⟨e, List.mem_cons_self, h⟩
      · obtain ⟨b, hb, he⟩ := List.mem_filterMap.mp (ih es h)
        exact List.mem_filterMap.mpr ⟨b, List.mem_cons_of_mem _ hb, he⟩

theorem selected_every (H : _ → _) (runs : List CampaignSubmission)
    (cache : RecoveryCache) (xs : List LedgerEvent) :
    xs.flatMap (witnesses (pointFromCache H runs cache)) ⊆ every cache := by
  intro w mem
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp mem
  cases e with
  | deposit | checkpoint => cases he
  | terminal l pub =>
    simp only [witnesses, Option.mem_toList, pointFromCache] at he
    split at he
    · exact lookup_every _ _ _ _ he
    · cases he

theorem visit_mono {X : Type} (f : X → Prog DigestM31) {xs ys : List X} (h : xs ⊆ ys) :
    (runP (visit f xs)).1 ⊆ (runP (visit f ys)).1 := by
  induction xs with
  | nil => exact List.nil_subset _
  | cons x xs ih =>
    simp only [runP, visit, eval_bind]
    exact List.append_subset.mpr ⟨visit_sub f (h List.mem_cons_self),
      ih (fun _ hx => h (List.mem_cons_of_mem x hx))⟩

theorem every_cost (cache : RecoveryCache) :
    (runP (visit witnessProg (every cache))).1.length ≤ 25 * cache.length := by
  rw [visit_cost _ 25 witness_cost]
  exact Nat.mul_le_mul_left _ (List.length_filterMap_le _ _)

#print axioms selected_every
#print axioms visit_mono
#print axioms every_cost
end AspisE2E.HarvestCache
