import AspisSemBAppendSum
import AspisSemBArraySmall
import AspisPreparedClaim
import AspisSemBRecipient
import AspisSemBCarryDigest
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

def semBWeightedAdd2 (a b : Array aspis_core.field.QM31 2#usize) (low : aspis_core.field.QM31) :
    Result (Array aspis_core.field.QM31 2#usize) := do
  let p ← aspis_core.field.PreparedQm31Multiplier.new low
  let x ← Array.index_usize a 0#usize
  let y ← Array.index_usize b 0#usize
  let z ← aspis_core.field.PreparedQm31Multiplier.mul p y
  let q ← aspis_core.field.QM31.add x z
  let a1 ← Array.update a 0#usize q
  let x1 ← Array.index_usize a1 1#usize
  let y1 ← Array.index_usize b 1#usize
  let z1 ← aspis_core.field.PreparedQm31Multiplier.mul p y1
  let q1 ← aspis_core.field.QM31.add x1 z1
  Array.update a1 1#usize q1

/-- Literal call/update order with the three local selector channels separated. -/
noncomputable def semBPublicSource (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    Result (Array aspis_core.field.QM31 2#usize) := do
  let zero := Array.repeat 2#usize aspis_core.field.QM31.ZERO
  let h ← Array.index_usize s.high 56#usize
  let anchor ← left_digest_packed_selector_tensor h o.z p.anchor
  let a ← semBAdd2 zero anchor
  let h ← Array.index_usize s.high 26#usize
  let nullifier ← left_digest_packed_selector_tensor h o.z p.nullifier
  let a ← semBAdd2 a nullifier
  let h ← Array.index_usize s.high 29#usize
  let recipient ← optional_recipient_packed_selector_tensor p.recipient o.z h
  let a ← semBAdd2 a recipient
  let h ← Array.index_usize s.high 32#usize
  let change ← left_digest_packed_selector_tensor h o.z p.change
  let a ← semBAdd2 a change
  let (x,y) ← append_levels_packed_selector_tensor p.transition.live_snapshot.next_pair_index
    p.transition.live_snapshot.frontier o.z s.high
  let x ← semBAdd2 zero x
  let y ← semBAdd2 zero y
  let h ← Array.index_usize s.high 53#usize
  let root ← left_digest_packed_selector_tensor h o.z p.transition.candidate_afterstate.next_root
  let a ← semBAdd2 a root
  let carry ← bounded_append_carry p.transition.live_snapshot.next_pair_index
  let ci ← core.cmp.min core.cmp.OrdUsize carry 19#usize
  let h ← Array.index_usize s.high (Usize.wrapping_add 33#usize ci)
  let f ← Array.index_usize p.transition.candidate_afterstate.next_frontier ci
  let c ← optional_carry_packed_selector_tensor carry o.z h f
  let a ← semBAdd2 a c
  let low ← Array.index_usize s.low 0#usize
  let out ← semBWeightedAdd2 zero x low
  let low ← Array.index_usize s.low 11#usize
  let out ← semBWeightedAdd2 out a low
  let low ← Array.index_usize s.low 12#usize
  semBWeightedAdd2 out y low

set_option maxRecDepth 2048 in
/-- Whole emitted domain equality, retaining aborts and call order. -/
theorem semB_public_factor (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    public_digest_packed p o s=semBPublicSource p o s := by
  unfold public_digest_packed public_digest_packed_selector_tensor semBPublicSource
  simp only [
    semBAdd2,semBWeightedAdd2,Array.index_mut_usize,
    semB_read2_0,semB_update2_0,semB_read2_1,semB_update2_1,semB_read3_0,semB_read3_1,semB_read3_2,semB_array_set,semB_repeat_at,
    uncurry,lift,bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok,
    show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,
    Nat.reduceEqDiff,ite_true,ite_false]

#check semB_public_factor
#print axioms semB_public_factor
end AspisRefine.Semantic
