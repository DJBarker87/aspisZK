import F2AverageLogLimit
import F2CountExtScan

/-! Project only the key-bearing lanes of the actual joint decoder.
Only soundness of the merge filter is needed, even on bank failure. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open R0P AspisR1 AspisR1.SpendRelation AspisWideTower
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSConcreteInitialRuntimeJointCandidates
open AspisWide.GSRuntimeInitialJointKeepCore
open AspisWide.GSRuntimeInitialDistanceEncoderBridge
open AspisR1.PartialJointList
open AspisR1.IncrementalCandidateLoop
open WitnessHardnessN1 (Key)
attribute [local irreducible] Finset.univ InitialResponses.Lambda jointCandidates IncrementalCandidateLoop.run candidates List.finRange

abbrev Received := Fin 29 → InitialWord WideExact
abbrev Message := Fin 29 → InitialMessage WideExact

private theorem candidates_close {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K] (W : Fin 29 → InitialWord K)
    (decoded : Fin 29 → Finset (InitialMessage K)) (t : Fin 29 → InitialMessage K)
    (hc : t ∈ candidates W decoded (List.finRange 29)) : t ∈ InitialResponses.Lambda W := by
  unfold candidates at hc
  have hz : ∀ u ∈ ({0} : Finset (Fin 29 → InitialMessage K)), 38230 ≤ (selectedSupport ∅ W u).card := by
    intro u _
    have he : selectedSupport ∅ W u = Finset.univ := by
      ext x
      simp only [selectedSupport, Finset.mem_filter, Finset.mem_univ,
        Finset.notMem_empty, false_implies, implies_true, and_self]
    rw [he, Finset.card_univ, Fintype.card_fin]
    omega
  have h := run_close W decoded (List.finRange 29) ∅ {0} hz t hc
  rw [finRange29_covers,Finset.empty_union] at h
  have hs : selectedSupport (Finset.univ : Finset (Fin 29)) W t =
      AspisV6Width29CorrelatedAgreement.width29JointAgreementSet
        AspisWide.InitialEncoder.exactInitialEncoder W t := by
    ext x
    simp only [selectedSupport,AspisV6Width29CorrelatedAgreement.width29JointAgreementSet,
      Finset.mem_filter, Finset.mem_univ, true_and, forall_const]
  rw [hs] at h
  exact (InitialResponses.mem_Lambda W t).mpr h

theorem merged_close (W : Received) (decoded : Fin 29 → List (InitialMessage WideExact))
    (t : Message) (ht : t ∈ jointCandidates W decoded) : t ∈ InitialResponses.Lambda W := by
  have hc := List.mem_toFinset.mpr ht
  rw [jointCandidates,runtimeCandidates_toFinset initialRuntimeEncoder
    initialRuntimeEncoder_eq_released] at hc
  exact candidates_close W (fun i => (decoded i).toFinset) t hc

def keyLanes : Finset (Fin 29) := Finset.univ.filter (fun i => i.val < 8)
def fromRows (t : Message) : Key :=
  SpendDataMap.digest ExactBaseProjection.project (traceSk (CandidateListWitnessExtract.rows t))

theorem fromRows_project (t : Message) :
    fromRows (projectMessage keyLanes t) = fromRows t := by
  funext i
  let j : Fin 29 := ⟨i.val,by omega⟩
  have hj : j ∈ keyLanes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
  change ExactBaseProjection.project (projectMessage keyLanes t j (rowEquiv 12)) =
    ExactBaseProjection.project (t j (rowEquiv 12))
  rw [projectMessage,ite_eq_left hj]

def keySet (R : Received) : Finset Key :=
  (InitialResponses.Lambda R).image fromRows

theorem keySet_card (R : Received) : (keySet R).card ≤ 100 :=
  Finset.card_image_le.trans (InitialResponses.Lambda_card R)

theorem merged_key (W : Received) (decoded : Fin 29 → List (InitialMessage WideExact))
    (t : Message) (ht : t ∈ jointCandidates W decoded) :
    fromRows t ∈ keySet (projectWord keyLanes W) :=
  Finset.mem_image.mpr ⟨_,projected_response_mem_lambda keyLanes W t
    (merged_close W decoded t ht),fromRows_project t⟩

#print axioms merged_close
#print axioms fromRows_project
#print axioms keySet_card
#print axioms merged_key
end AspisE2E.F2Average
