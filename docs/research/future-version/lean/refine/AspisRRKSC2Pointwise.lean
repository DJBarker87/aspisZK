import AspisRRKSC2Observable
import AspisRRKS18Collision
import AspisRRKS85Collision
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC2
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisCharge40 AspisRowStarts40
open AspisR33 AspisR33.Run AspisRR.RoundKS2 AspisRR.RoundKS3 AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

abbrev targetEvent (iv : State) (N : Nat) (tr : List (Bytes × State)) : Prop :=
  hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget N) emptyTable tr
abbrev combinedEvent {O : Type} (iv : State) (N : Nat) (r : View Bytes State O) : Prop :=
  BinCombinedMerkleCollision.Coll iv N r
abbrev classifierEvent (tr : List (Bytes × State)) : Prop :=
  hitsChain3 AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS) emptyTable tr

theorem single_nodeFailure (single : SinglePassNodeC) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State) (iv : State) (N : Nat)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ N) :
    nodeFailure D (eval H (HitMass.original D (decision separatedNode) P)) ≤
      indicator (targetEvent iv N (eval H (HitMass.original D (decision separatedNode) P)).1) +
      indicator (combinedEvent iv N (eval H (HitMass.original D (decision separatedNode) P))) +
      indicator (classifierEvent (eval H (HitMass.original D (decision separatedNode) P)).1) +
      1/(2:ℚ)^126 := by
  have canonBudget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ N := by
    simpa only [AspisRR.RoundKS19.original_canon] using budget
  have hs := single D P H iv N canonBudget
  dsimp only at hs
  have pub : (input (canon P) H).statement =
      (eval H (HitMass.original D (decision separatedNode) (canon P))).2.1.statement := by
    rw [HitMass.original_eval]
  rw [pub] at hs
  change nodeFailure D (eval H (HitMass.original D (decision separatedNode) (canon P))) ≤ _ at hs
  rw [nodeFailure_canon] at hs
  simpa only [AspisRR.RoundKS19.original_canon, combinedEvent,
    BinCombinedMerkleCollision.Coll, BinRawByteCollisionTargets.event] using hs

/-- Pointwise transport, using a whole-log length budget B and event budget B+1111. -/
theorem camp_pointwise_nodeC (single : SinglePassNodeC)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k B : Nat)
    (budget : ∀ H : Bytes → State, (eval H (camp D (decision separatedNode) A k [] [])).1.length ≤ B)
    (H : Bytes → State) (iv : State) :
    nodeCampMass D (eval H (camp D (decision separatedNode) A k [] [])).2 ≤
      indicator (targetEvent iv (B+1111) (eval H (camp D (decision separatedNode) A k [] [])).1) +
      indicator (combinedEvent iv (B+1111) (eval H (camp D (decision separatedNode) A k [] []))) +
      indicator (classifierEvent (eval H (camp D (decision separatedNode) A k [] [])).1) +
      (k : ℚ)/(2:ℚ)^126 := by
  let result := eval H (camp D (decision separatedNode) A k [] [])
  by_cases ht : targetEvent iv (B+1111) result.1
  · have h1 := nodeCampMass_le_one D result.2
    have hi : indicator (targetEvent iv (B+1111) result.1) = 1 := by simp [indicator, ht]
    change nodeCampMass D result.2 ≤ _
    rw [hi]
    linarith [ind_nonneg (combinedEvent iv (B+1111) result), ind_nonneg (classifierEvent result.1),
      show (0:ℚ) ≤ (k:ℚ)/(2:ℚ)^126 by positivity]
  by_cases hc : combinedEvent iv (B+1111) result
  · have h1 := nodeCampMass_le_one D result.2
    have hi : indicator (combinedEvent iv (B+1111) result) = 1 := by simp [indicator, hc]
    change nodeCampMass D result.2 ≤ _
    rw [hi]
    linarith [ind_nonneg (targetEvent iv (B+1111) result.1), ind_nonneg (classifierEvent result.1),
      show (0:ℚ) ≤ (k:ℚ)/(2:ℚ)^126 by positivity]
  by_cases hh : classifierEvent result.1
  · have h1 := nodeCampMass_le_one D result.2
    have hi : indicator (classifierEvent result.1) = 1 := by simp [indicator, hh]
    change nodeCampMass D result.2 ≤ _
    rw [hi]
    linarith [ind_nonneg (targetEvent iv (B+1111) result.1), ind_nonneg (combinedEvent iv (B+1111) result),
      show (0:ℚ) ≤ (k:ℚ)/(2:ℚ)^126 by positivity]
  have each : ∀ i ∈ Finset.range k, nodeTerm D i result.2 ≤ 1/(2:ℚ)^126 := by
    intro i hi
    have hik := Finset.mem_range.mp hi
    let P := pre D (decision separatedNode) A i [] []
    have pb := AspisRR.RoundKS17.pre_budget D (decision separatedNode) A k B budget i hik H
    have ob := original_length_nodeC D P H
    have rb : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ B+1111 :=
      (firstReads_le_length3 _ _).trans (by dsimp [P] at ob ⊢; omega)
    have hs := single_nodeFailure single D P H iv (B+1111) rb
    obtain ⟨tail, hpref⟩ := camp_prefix_orig D (decision separatedNode) A H k [] [] i hik
    have nt : ¬ targetEvent iv (B+1111) (eval H (HitMass.original D (decision separatedNode) P)).1 := by
      intro h
      apply ht
      dsimp [result]
      rw [hpref]
      exact TraceAppend.hitsBad_of_prefix _ _ _ _ h
    have nc : ¬ combinedEvent iv (B+1111) (eval H (HitMass.original D (decision separatedNode) P)) := by
      intro h
      apply hc
      change hitsBad _ emptyTable result.1
      dsimp [result]
      rw [hpref]
      exact TraceAppend.hitsBad_of_prefix _ _ _ _ h
    have nh : ¬ classifierEvent (eval H (HitMass.original D (decision separatedNode) P)).1 := by
      intro h
      apply hh
      dsimp [result]
      rw [hpref]
      exact hitsChain3_append3 _ _ _ _ _ h
    have get := camp_get D (decision separatedNode) A H k [] [] i hik
    change nodeTerm D i (eval H (camp D (decision separatedNode) A k [] [])).2 ≤ _
    unfold nodeTerm
    rw [get]
    simp only [List.nil_append]
    simpa only [indicator, if_neg nt, if_neg nc, if_neg nh, zero_add] using hs
  have hu := nodeCampMass_le_sum D result.2 k (camp_length D (decision separatedNode) A H k [] [])
  have hs := Finset.sum_le_sum each
  have sum : (∑ _i ∈ Finset.range k, (1/(2:ℚ)^126)) = (k:ℚ)/(2:ℚ)^126 := by simp [div_eq_mul_inv]
  change nodeCampMass D result.2 ≤ _
  have zeros : indicator (targetEvent iv (B+1111) result.1) = 0 ∧
      indicator (combinedEvent iv (B+1111) result) = 0 ∧ indicator (classifierEvent result.1) = 0 := by
    simp [indicator, ht, hc, hh]
  rw [zeros.1, zeros.2.1, zeros.2.2]
  linarith

#print axioms single_nodeFailure
#print axioms camp_pointwise_nodeC
end AspisRR.RoundKSC2
end
