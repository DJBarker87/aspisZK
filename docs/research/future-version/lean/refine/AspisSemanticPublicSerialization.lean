import AspisSemanticFrontierBytes
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

abbrev Transition := aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1

def CanonTransitionBytes (t : Transition) : Prop :=
  (∀ i, ∀ x ∈ (arrayAt t.live_snapshot.frontier i).val, CanonM31 x) ∧
  (∀ x ∈ t.candidate_afterstate.next_root.val, CanonM31 x) ∧
  (∀ i, ∀ x ∈ (arrayAt t.candidate_afterstate.next_frontier i).val, CanonM31 x)

theorem frontierByteList_length (f : FrontierArray) : (frontierByteList f).length = 640 := by
  simp only [frontierByteList, List.length_append, fieldBytes_length]
  have h : ∀ i, (arrayAt f i).val.length = 8 := fun i => (arrayAt f i).property
  simp only [h]

theorem push_byte (out : alloc.vec.Vec U8) (b : U8) (hb : out.val.length < Usize.max) :
    ∃ out', alloc.vec.Vec.push out b = .ok out' ∧ out'.val = out.val ++ [b] := by
  refine ⟨alloc.vec.Vec.from (out.val ++ [b]) (by simp; omega), ?_, by simp⟩
  simp [alloc.vec.Vec.push, hb]

/-- Full pinned public byte list, including its binding suffix. -/
def transferByteList
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) : List U8 :=
  [0#u8] ++
  fieldBytes p.anchor_root.val ++
  fieldBytes p.nullifier.val ++
  fieldBytes [p.asset_id] ++
  [1#u8] ++
  fieldBytes p.recipient_commitment.val ++
  fieldBytes p.change_commitment.val ++
  [0#u8] ++
  (core.num.U64.to_le_bytes t.live_snapshot.next_pair_index).val ++
  frontierByteList t.live_snapshot.frontier ++
  fieldBytes t.candidate_afterstate.next_root.val ++
  frontierByteList t.candidate_afterstate.next_frontier ++
  (p.pool).val ++
  (p.deployment_domain).val ++
  [0#u8]

theorem public_transfer_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x)
    (ht : CanonTransitionBytes t) :
    ∃ out, r0.Public.public_bytes (.Transfer p t) = .ok (.Ok out) ∧
      out.val = transferByteList p t := by
  have hmax : 1600 < Usize.max := by scalar_tac
  have h1 : (1#usize).val = 1 := by scalar_tac
  have h8 : (8#usize).val = 8 := by scalar_tac
  have h32 : (32#usize).val = 32 := by scalar_tac
  let o0 := alloc.vec.Vec.new U8
  have hn0 : o0.val.length = 0 := by simp [o0, alloc.vec.Vec.new]
  obtain ⟨o1, he0, hv0⟩ := push_byte o0 0#u8 (by omega)
  simp only [o0] at he0
  have hn1 : o1.val.length = o0.val.length + 1 := by
    rw [hv0, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o2, he1, hv1⟩ := public_fields_bytes o1 (Array.to_slice (p.anchor_root)) (by
      intro x hx
      apply hc x
      simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_singleton]
      aesop) (by simp only [Array.to_slice, Slice.from_val, (p.anchor_root).property]; simp only [h1, h8, h32]; omega)
  have hn2 : o2.val.length = o1.val.length + 32 := by
    rw [hv1, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o3, he2, hv2⟩ := public_fields_bytes o2 (Array.to_slice (p.nullifier)) (by
      intro x hx
      apply hc x
      simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_singleton]
      aesop) (by simp only [Array.to_slice, Slice.from_val, (p.nullifier).property]; simp only [h1, h8, h32]; omega)
  have hn3 : o3.val.length = o2.val.length + 32 := by
    rw [hv2, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o4, he3, hv3⟩ := public_fields_bytes o3 (Array.to_slice (Array.make 1#usize [p.asset_id])) (by
      intro x hx
      apply hc x
      simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_singleton]
      aesop) (by simp only [Array.to_slice, Slice.from_val, (Array.make 1#usize [p.asset_id]).property]; simp only [h1, h8, h32]; omega)
  have hn4 : o4.val.length = o3.val.length + 4 := by
    rw [hv3, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o5, he4, hv4⟩ := push_byte o4 1#u8 (by omega)
  have hn5 : o5.val.length = o4.val.length + 1 := by
    rw [hv4, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o6, he5, hv5⟩ := public_fields_bytes o5 (Array.to_slice (p.recipient_commitment)) (by
      intro x hx
      apply hc x
      simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_singleton]
      aesop) (by simp only [Array.to_slice, Slice.from_val, (p.recipient_commitment).property]; simp only [h1, h8, h32]; omega)
  have hn6 : o6.val.length = o5.val.length + 32 := by
    rw [hv5, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o7, he6, hv6⟩ := public_fields_bytes o6 (Array.to_slice (p.change_commitment)) (by
      intro x hx
      apply hc x
      simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_singleton]
      aesop) (by simp only [Array.to_slice, Slice.from_val, (p.change_commitment).property]; simp only [h1, h8, h32]; omega)
  have hn7 : o7.val.length = o6.val.length + 32 := by
    rw [hv6, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o8, he7, hv7⟩ := push_byte o7 0#u8 (by omega)
  have hn8 : o8.val.length = o7.val.length + 1 := by
    rw [hv7, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o9, he8, hv8⟩ := extend_bytes o8 (Array.to_slice (core.num.U64.to_le_bytes t.live_snapshot.next_pair_index)) (by simp only [Array.to_slice, Slice.from_val, (core.num.U64.to_le_bytes t.live_snapshot.next_pair_index).property]; simp only [h1, h8, h32]; omega)
  have hn9 : o9.val.length = o8.val.length + 8 := by
    rw [hv8, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o10, he9, hv9⟩ := public_frontier_bytes o9 t.live_snapshot.frontier ht.1 (by omega)
  have hn10 : o10.val.length = o9.val.length + 640 := by
    rw [hv9, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o11, he10, hv10⟩ := public_fields_bytes o10 (Array.to_slice (t.candidate_afterstate.next_root)) (by simpa using ht.2.1) (by simp only [Array.to_slice, Slice.from_val, (t.candidate_afterstate.next_root).property]; simp only [h1, h8, h32]; omega)
  have hn11 : o11.val.length = o10.val.length + 32 := by
    rw [hv10, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o12, he11, hv11⟩ := public_frontier_bytes o11 t.candidate_afterstate.next_frontier ht.2.2 (by omega)
  have hn12 : o12.val.length = o11.val.length + 640 := by
    rw [hv11, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o13, he12, hv12⟩ := extend_bytes o12 (Array.to_slice (p.pool)) (by simp only [Array.to_slice, Slice.from_val, (p.pool).property]; simp only [h1, h8, h32]; omega)
  have hn13 : o13.val.length = o12.val.length + 32 := by
    rw [hv12, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o14, he13, hv13⟩ := extend_bytes o13 (Array.to_slice (p.deployment_domain)) (by simp only [Array.to_slice, Slice.from_val, (p.deployment_domain).property]; simp only [h1, h8, h32]; omega)
  have hn14 : o14.val.length = o13.val.length + 32 := by
    rw [hv13, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o15, he14, hv14⟩ := push_byte o14 0#u8 (by omega)
  have hn15 : o15.val.length = o14.val.length + 1 := by
    rw [hv14, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  refine ⟨o15, ?_, ?_⟩
  · unfold r0.Public.public_bytes
    simp only [r0.Public.semantic, private_public, bind_ok]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he0, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he1, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he2, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he3, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he4, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he5, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he6, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he7, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he8, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he9, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he10, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he11, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he12, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he13, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he14, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    try rfl
  · simp only [hv14, hv13, hv12, hv11, hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1, hv0,
      Array.to_slice, Slice.from_val, Array.make, Array.from_val, transferByteList,
      o0, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append, fieldBytes,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Full pinned public byte list, including its binding suffix. -/
def withdrawalByteList
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) : List U8 :=
  [1#u8] ++
  fieldBytes p.anchor_root.val ++
  fieldBytes p.nullifier.val ++
  fieldBytes [p.asset_id] ++
  [0#u8] ++
  fieldBytes p.change_commitment.val ++
  [1#u8] ++
  fieldBytes [p.amount] ++
  (core.num.U64.to_le_bytes t.live_snapshot.next_pair_index).val ++
  frontierByteList t.live_snapshot.frontier ++
  fieldBytes t.candidate_afterstate.next_root.val ++
  frontierByteList t.candidate_afterstate.next_frontier ++
  (p.pool).val ++
  (p.deployment_domain).val ++
  [1#u8] ++
  (p.destination_token_account).val

theorem public_withdrawal_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.change_commitment.val ++ [p.amount], CanonM31 x)
    (ht : CanonTransitionBytes t) :
    ∃ out, r0.Public.public_bytes (.Withdrawal p t) = .ok (.Ok out) ∧
      out.val = withdrawalByteList p t := by
  have hmax : 1600 < Usize.max := by scalar_tac
  have h1 : (1#usize).val = 1 := by scalar_tac
  have h8 : (8#usize).val = 8 := by scalar_tac
  have h32 : (32#usize).val = 32 := by scalar_tac
  let o0 := alloc.vec.Vec.new U8
  have hn0 : o0.val.length = 0 := by simp [o0, alloc.vec.Vec.new]
  obtain ⟨o1, he0, hv0⟩ := push_byte o0 1#u8 (by omega)
  simp only [o0] at he0
  have hn1 : o1.val.length = o0.val.length + 1 := by
    rw [hv0, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o2, he1, hv1⟩ := public_fields_bytes o1 (Array.to_slice (p.anchor_root)) (by
      intro x hx
      apply hc x
      simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_singleton]
      aesop) (by simp only [Array.to_slice, Slice.from_val, (p.anchor_root).property]; simp only [h1, h8, h32]; omega)
  have hn2 : o2.val.length = o1.val.length + 32 := by
    rw [hv1, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o3, he2, hv2⟩ := public_fields_bytes o2 (Array.to_slice (p.nullifier)) (by
      intro x hx
      apply hc x
      simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_singleton]
      aesop) (by simp only [Array.to_slice, Slice.from_val, (p.nullifier).property]; simp only [h1, h8, h32]; omega)
  have hn3 : o3.val.length = o2.val.length + 32 := by
    rw [hv2, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o4, he3, hv3⟩ := public_fields_bytes o3 (Array.to_slice (Array.make 1#usize [p.asset_id])) (by
      intro x hx
      apply hc x
      simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_singleton]
      aesop) (by simp only [Array.to_slice, Slice.from_val, (Array.make 1#usize [p.asset_id]).property]; simp only [h1, h8, h32]; omega)
  have hn4 : o4.val.length = o3.val.length + 4 := by
    rw [hv3, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o5, he4, hv4⟩ := push_byte o4 0#u8 (by omega)
  have hn5 : o5.val.length = o4.val.length + 1 := by
    rw [hv4, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o6, he5, hv5⟩ := public_fields_bytes o5 (Array.to_slice (p.change_commitment)) (by
      intro x hx
      apply hc x
      simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_singleton]
      aesop) (by simp only [Array.to_slice, Slice.from_val, (p.change_commitment).property]; simp only [h1, h8, h32]; omega)
  have hn6 : o6.val.length = o5.val.length + 32 := by
    rw [hv5, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o7, he6, hv6⟩ := push_byte o6 1#u8 (by omega)
  have hn7 : o7.val.length = o6.val.length + 1 := by
    rw [hv6, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o8, he7, hv7⟩ := public_fields_bytes o7 (Array.to_slice (Array.make 1#usize [p.amount])) (by
      intro x hx
      apply hc x
      simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_singleton]
      aesop) (by simp only [Array.to_slice, Slice.from_val, (Array.make 1#usize [p.amount]).property]; simp only [h1, h8, h32]; omega)
  have hn8 : o8.val.length = o7.val.length + 4 := by
    rw [hv7, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o9, he8, hv8⟩ := extend_bytes o8 (Array.to_slice (core.num.U64.to_le_bytes t.live_snapshot.next_pair_index)) (by simp only [Array.to_slice, Slice.from_val, (core.num.U64.to_le_bytes t.live_snapshot.next_pair_index).property]; simp only [h1, h8, h32]; omega)
  have hn9 : o9.val.length = o8.val.length + 8 := by
    rw [hv8, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o10, he9, hv9⟩ := public_frontier_bytes o9 t.live_snapshot.frontier ht.1 (by omega)
  have hn10 : o10.val.length = o9.val.length + 640 := by
    rw [hv9, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o11, he10, hv10⟩ := public_fields_bytes o10 (Array.to_slice (t.candidate_afterstate.next_root)) (by simpa using ht.2.1) (by simp only [Array.to_slice, Slice.from_val, (t.candidate_afterstate.next_root).property]; simp only [h1, h8, h32]; omega)
  have hn11 : o11.val.length = o10.val.length + 32 := by
    rw [hv10, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o12, he11, hv11⟩ := public_frontier_bytes o11 t.candidate_afterstate.next_frontier ht.2.2 (by omega)
  have hn12 : o12.val.length = o11.val.length + 640 := by
    rw [hv11, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o13, he12, hv12⟩ := extend_bytes o12 (Array.to_slice (p.pool)) (by simp only [Array.to_slice, Slice.from_val, (p.pool).property]; simp only [h1, h8, h32]; omega)
  have hn13 : o13.val.length = o12.val.length + 32 := by
    rw [hv12, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o14, he13, hv13⟩ := extend_bytes o13 (Array.to_slice (p.deployment_domain)) (by simp only [Array.to_slice, Slice.from_val, (p.deployment_domain).property]; simp only [h1, h8, h32]; omega)
  have hn14 : o14.val.length = o13.val.length + 32 := by
    rw [hv13, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o15, he14, hv14⟩ := push_byte o14 1#u8 (by omega)
  have hn15 : o15.val.length = o14.val.length + 1 := by
    rw [hv14, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  obtain ⟨o16, he15, hv15⟩ := extend_bytes o15 (Array.to_slice (p.destination_token_account)) (by simp only [Array.to_slice, Slice.from_val, (p.destination_token_account).property]; simp only [h1, h8, h32]; omega)
  have hn16 : o16.val.length = o15.val.length + 32 := by
    rw [hv15, List.length_append]
    simp [Array.to_slice, fieldBytes_length, frontierByteList_length, Array.make]
  refine ⟨o16, ?_, ?_⟩
  · unfold r0.Public.public_bytes
    simp only [r0.Public.semantic, withdrawal_public, bind_ok]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he0, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he1, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he2, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he3, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he4, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he5, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he6, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he7, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he8, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he9, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he10, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he11, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he12, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he13, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he14, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, he15, bind_ok, bind_lift, core.option.Option.is_some, Option.isSome, ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true,
      core.convert.num.FromU8Bool.from, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    try dsimp only
    try rfl
  · simp only [hv15, hv14, hv13, hv12, hv11, hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1, hv0,
      Array.to_slice, Slice.from_val, Array.make, Array.from_val, withdrawalByteList,
      o0, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append, fieldBytes,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]


#print axioms public_transfer_bytes
#print axioms public_withdrawal_bytes
#print axioms frontierByteList_length
#print axioms push_byte
end AspisRefine.Semantic
