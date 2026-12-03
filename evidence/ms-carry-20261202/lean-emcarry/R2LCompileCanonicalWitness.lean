import R2LCompileCanonicalFrontier

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable

def OutputCanonical (note : payment_relation.PoolV1OutputNoteWitnessV1) : Prop :=
  DigestTail note.owner_key 0 ∧ DigestTail note.salt 0

def RecipientCanonical : Option payment_relation.PoolV1OutputNoteWitnessV1 → Prop
  | none => True
  | some note => OutputCanonical note

/-- Exactly the words checked by the emitted witness guard. Value ranges and
semantic validity are separate checks in the compile entry. -/
def WitnessCanonical (input : PoolV1PairForestInputNoteWitnessV1)
    (recipient : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (asset : aspis_core.field.M31) : Prop :=
  DigestTail input.pair.nullifier_key 0 ∧
  DigestTail input.pair.salt 0 ∧
  DigestTail input.pair.pair_leaf.first_commitment 0 ∧
  DigestTail input.pair.pair_leaf.second_commitment 0 ∧
  input.pair.pair_leaf.second_occupied < aspis_core.field.P ∧
  input.pair.pair_leaf.second_occupancy_inverse < aspis_core.field.P ∧
  OutputCanonical change ∧ DigestTail snapshot.current_root 0 ∧
  asset < aspis_core.field.P ∧ RecipientCanonical recipient ∧
  DigestsTail input.pair.membership.siblings 0 ∧
  DigestsTail input.super_root_siblings 0 ∧ DigestsTail snapshot.frontier 0

/-- Full guard equation: no panic or divergence, and exactly WitnessDigest on
any noncanonical checked word. Includes both optional-recipient branches. -/
theorem witness_canonical_spec (platform : I1.PlatformWord64)
    (input : PoolV1PairForestInputNoteWitnessV1)
    (recipient : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (asset : aspis_core.field.M31) :
    forest_witness_canonical input recipient change snapshot asset =
      ok (if WitnessCanonical input recipient change snapshot asset then
        core.result.Result.Ok () else
        core.result.Result.Err pair_trace.PoolV1PairTraceErrorV1.WitnessDigest) := by
  unfold forest_witness_canonical
  simp only [digest_spec platform, bind_ok, decide_eq_true_eq]
  cases recipient <;>
    simp only [WitnessCanonical, OutputCanonical, RecipientCanonical]
  all_goals
    repeat' first
      | (simp only [witness_membership_loop_spec platform,
          witness_super_root_loop_spec platform, witness_frontier_loop_spec platform,
          digest_spec platform, bind_ok, decide_eq_true_eq, ↓reduceIte,
          Aeneas.Std.uncurry_apply_pair])
      | (split <;> simp_all only [and_true, true_and, and_false, false_and,
          Bool.false_eq_true, decide_true, decide_false, not_false_eq_true, ↓reduceIte])
      | rfl

  all_goals
    simp only [show (0#usize).val = 0 from rfl, and_assoc]
    split <;> rfl

#print axioms witness_canonical_spec
end PTOP.R2L.Compile
end
