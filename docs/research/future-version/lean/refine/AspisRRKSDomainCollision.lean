import BinCombinedMerkleCollision

/-! State collisions selected from the COMPLETED log. The selectors may use
all of the output, including the final adaptive statement. Distinct state
origins are required: repeated reads of one input are not hash collisions.
This is a collision subevent theorem, not the S-origin decoder-hit lemma. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.AllAddressCollision

variable {O : Type}

/-- Both states have read origins in the complete log. `sim` and `final`
are post-run selectors; neither fixes the final domain before queries. -/
def selectedStateCollision
    (sim final : View Bytes State O → List (Bytes × State))
    (r : View Bytes State O) : Prop :=
  ∃ a ∈ sim r, ∃ b ∈ final r,
    a ∈ r.1 ∧ b ∈ r.1 ∧ a.1 ≠ b.1 ∧ a.2 = b.2

/-- Any such post-selected collision is already in the existing total-log
collision event. No union bound over the selected final statement is used. -/
theorem selected_collision_sub_event
    (sim final : View Bytes State O → List (Bytes × State))
    (iv : State) (Q : Nat) (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (hit : selectedStateCollision sim final r) :
    BinCombinedMerkleCollision.Coll iv Q r := by
  by_contra outside
  rcases hit with ⟨a, _, b, _, ha, hb, different, equal⟩
  have ra : a.1 ∈ r.1.map Prod.fst := List.mem_map.mpr ⟨a, ha, rfl⟩
  have rb : b.1 ∈ r.1.map Prod.fst := List.mem_map.mpr ⟨b, hb, rfl⟩
  have distinct := AllAddressCollisionTrace.outputs_injective iv
    BinRawByteCollisionTargets.pred H r.1 Q consistent budget outside a.1 b.1 ra rb different
  exact distinct ((consistent a ha).symm.trans (equal.trans (consistent b hb)))

/-- Explicit /2^256 term, valid even when both selectors depend on the
final output. Only the total first-read budget is a hypothesis. -/
theorem selected_collision_mass
    (sim final : View Bytes State O → List (Bytes × State))
    (iv : State) (P : Program Bytes State O) (Q_H Q_S : Nat)
    (budget : ∀ H : Bytes → State,
      firstReads emptyTable (eval H P).1 ≤ Q_H + Q_S + 1111) :
    lazyMean P emptyTable (fun r => indicator (selectedStateCollision sim final r)) ≤
      BinCombinedMerkleCollision.kappa (Q_H + Q_S + 1111) := by
  apply le_trans _ (BinCombinedMerkleCollision.mass iv _ P budget)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  classical
  by_cases hit : selectedStateCollision sim final (eval H P)
  · have bad := selected_collision_sub_event sim final iv _ H (eval H P)
      (FS.eval_consistent H P) (budget H) hit
    simp only [indicator, if_pos hit, if_pos bad]
    exact le_refl _
  · simp only [indicator, if_neg hit]
    split <;> norm_num

#check @selected_collision_sub_event
#print axioms selected_collision_sub_event
#check @selected_collision_mass
#print axioms selected_collision_mass
end AspisRR.KSDomain
end
