import AspisRRKSDomainCollision

/-! The input-state arm of the completed-log collision argument. A state
matching a later read origin is a bounded chronology violation; a state
matching an earlier origin is ordinary duplex chaining, and is not asserted
to be a collision. No domain is selected before the final output. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1
variable {O : Type}

/-- An S-query's leading input state matches a final-transcript state
origin that was NOT read before that query. Both entries are in the log. -/
def selectedInputConflict (sim final : View Bytes State O → List (Bytes × State))
    (r : View Bytes State O) : Prop :=
  ∃ b ∈ sim r, ∃ a ∈ final r,
    b ∈ r.1 ∧ a ∈ r.1 ∧ b.1.take 32 = bytes a.2 ∧ ¬ Before r.1 a.1 b.1

theorem selected_input_sub_event
    (sim final : View Bytes State O → List (Bytes × State))
    (iv : State) (Q : Nat) (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (hit : selectedInputConflict sim final r) :
    BinCombinedMerkleCollision.Coll iv Q r := by
  by_contra outside
  rcases hit with ⟨b, _, a, _, hb, ha, hprefix, unordered⟩
  have ra : Read r.1 a.1 := List.mem_map.mpr ⟨a, ha, rfl⟩
  have rb : Read r.1 b.1 := List.mem_map.mpr ⟨b, hb, rfl⟩
  rw [consistent a ha] at hprefix
  exact unordered (BinRawByteCollisionTargets.duplex_state_before_frame iv H r.1 Q
    consistent budget outside a.1 b.1 ra rb hprefix)

/-- BOTH distinct-output merging and input-state chronology violations are
covered by ONE kappa term over the full log, even for post-run selectors. -/
theorem selected_conflict_mass
    (sim final : View Bytes State O → List (Bytes × State))
    (iv : State) (P : Program Bytes State O) (Q_H Q_S : Nat)
    (budget : ∀ H : Bytes → State,
      firstReads emptyTable (eval H P).1 ≤ Q_H + Q_S + 1111) :
    lazyMean P emptyTable (fun r => indicator
      (selectedStateCollision sim final r ∨ selectedInputConflict sim final r)) ≤
      BinCombinedMerkleCollision.kappa (Q_H + Q_S + 1111) := by
  apply le_trans _ (BinCombinedMerkleCollision.mass iv _ P budget)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  classical
  by_cases hit : selectedStateCollision sim final (eval H P) ∨
      selectedInputConflict sim final (eval H P)
  · have bad : BinCombinedMerkleCollision.Coll iv (Q_H + Q_S + 1111) (eval H P) := by
      rcases hit with hit | hit
      · exact selected_collision_sub_event sim final iv _ H (eval H P)
          (FS.eval_consistent H P) (budget H) hit
      · exact selected_input_sub_event sim final iv _ H (eval H P)
          (FS.eval_consistent H P) (budget H) hit
    simp only [indicator, if_pos hit, if_pos bad]
    exact le_refl _
  · simp only [indicator, if_neg hit]
    split <;> norm_num

#check @selected_input_sub_event
#print axioms selected_input_sub_event
#check @selected_conflict_mass
#print axioms selected_conflict_mass
end AspisRR.KSDomain
end
