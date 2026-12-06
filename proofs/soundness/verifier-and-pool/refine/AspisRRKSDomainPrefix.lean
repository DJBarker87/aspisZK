import AspisRRKSDomainInput
import AspisRRTightScope

/-! A concrete corrected-L1 fragment for publicInit followed by rowZero.
All origins are in the completed log. This is not the full simulator grammar
or accepted-transcript localization theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.AllAddressCollision
open AspisR1.RawTranscriptFrameBytes

theorem rowZero_injective : Function.Injective rowZero := by
  intro s t he
  apply AspisRR.ReadScope.bytes_injective
  exact List.append_cancel_right (List.append_cancel_right he)

/-- Root separation also applies when the final public statement is the same
as the served one. Fresh-root KS must not assume NewStatement. -/
theorem publicInit_root_injective (own target : Bytes) (ownRoot targetRoot : State)
    (equal : publicInit own ownRoot = publicInit target targetRoot) :
    ownRoot = targetRoot := by
  have pubs := AspisRR.ReadScope.publicInit_public_injective
    own target ownRoot targetRoot equal
  subst target
  apply AspisRR.ReadScope.bytes_injective
  exact List.append_cancel_left equal

/-- Equal recorded outputs have the same input off the existing Coll event.
Cached reads are retained and allowed; only distinct inputs are excluded. -/
theorem equal_output_origin {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
    (a b : Bytes × State) (ha : a ∈ r.1) (hb : b ∈ r.1)
    (equal : a.2 = b.2) : a.1 = b.1 := by
  by_contra different
  have distinct := AllAddressCollisionTrace.outputs_injective iv
    BinRawByteCollisionTargets.pred H r.1 Q consistent budget outside a.1 b.1
    (List.mem_map.mpr ⟨a, ha, rfl⟩) (List.mem_map.mpr ⟨b, hb, rfl⟩) different
  exact distinct ((consistent a ha).symm.trans (equal.trans (consistent b hb)))

/-- This event permits arbitrary post-run choice of both public byte strings,
roots and states. It does not select the final domain before the queries.
Only the actual two-read framing and complete-log membership are required. -/
def publicPrefixMerge {O : Type} (r : View Bytes State O) : Prop :=
  ∃ (own target : Bytes) (ownRoot targetRoot u v s : State),
    (own ≠ target ∨ ownRoot ≠ targetRoot) ∧
    (publicInit own ownRoot, u) ∈ r.1 ∧
    (publicInit target targetRoot, v) ∈ r.1 ∧
    (rowZero u, s) ∈ r.1 ∧ (rowZero v, s) ∈ r.1

/-- Backtracking a first-row state merge through the concrete frames reduces
it to the SAME total-log collision event. No second collision term is added. -/
theorem public_prefix_merge_sub_collision {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (hit : publicPrefixMerge r) : BinCombinedMerkleCollision.Coll iv Q r := by
  by_contra outside
  rcases hit with ⟨own, target, ownRoot, targetRoot, u, v, s,
    different, ho, ht, hu, hv⟩
  have rows := equal_output_origin iv Q H r consistent budget outside
    (rowZero u, s) (rowZero v, s) hu hv rfl
  have states : u = v := rowZero_injective rows
  have starts := equal_output_origin iv Q H r consistent budget outside
    (publicInit own ownRoot, u) (publicInit target targetRoot, v) ho ht states
  rcases different with different | different
  · exact different (AspisRR.ReadScope.publicInit_public_injective
      own target ownRoot targetRoot starts)
  · exact different (publicInit_root_injective own target ownRoot targetRoot starts)

#check @rowZero_injective
#print axioms rowZero_injective
#check @publicInit_root_injective
#print axioms publicInit_root_injective
#check @equal_output_origin
#print axioms equal_output_origin
#check @public_prefix_merge_sub_collision
#print axioms public_prefix_merge_sub_collision
end AspisRR.KSDomain
end
