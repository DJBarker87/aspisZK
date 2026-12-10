import E2EPoolCostMirrors
import AspisPoolHashNote2
import AspisPoolHashField1
import AspisPoolHashCarryInvariant3

/-!
# E2EPoolCostProofs — GENERATED simulation and cost theorems for the Pool mirrors (M-F1-7 Phase E)
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section

open AspisX2 Aeneas Aeneas.Std Result ControlFlow Error
open AspisE2E.PoolCost
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3

theorem sim_aspis_statement_poseidon2_permute_optimized_untraced
    (state : Array aspis_core.field.M31 16#usize) :
    SimCost (C.aspis_statement.poseidon2.permute_optimized_untraced state)
      (aspis_statement.poseidon2.permute_optimized_untraced state) 1 := by
  unfold C.aspis_statement.poseidon2.permute_optimized_untraced
  intro s a h
  refine ⟨s + 1, ?_, le_refl _⟩
  show ((monadLift (aspis_statement.poseidon2.permute_optimized_untraced state) : CR _) >>= fun r =>
      (tick >>= fun _ => pure r)).run s = _
  rw [StateT.run_bind]
  have h' : (monadLift (aspis_statement.poseidon2.permute_optimized_untraced state) : CR _).run s
      = Result.ok (a, s) := by
    show (aspis_statement.poseidon2.permute_optimized_untraced state >>= fun x => pure (x, s)) = _
    rw [h]; simp only [bind_tc_ok]; rfl
  rw [h']
  simp only [bind_tc_ok]
  show (tick >>= fun _ => (pure a : CR _)).run (s) = _
  rw [StateT.run_bind]
  show (tick s >>= fun p => (pure a : CR _).run p.2) = _
  simp only [tick, bind_tc_ok, pure_tc_eq]
  rfl

theorem costm_perm (state : Array aspis_core.field.M31 16#usize) :
    CostLE (C.aspis_statement.poseidon2.permute_optimized_untraced state) 1 := by
  unfold C.aspis_statement.poseidon2.permute_optimized_untraced
  cost_auto []

theorem costm_mnc (left right : Array aspis_core.field.M31 8#usize) :
    CostLE (C.aspis_statement.poseidon2.merkle_node_compress_v3 left right) 1 := by
  unfold C.aspis_statement.poseidon2.merkle_node_compress_v3
  try dsimp only
  cost_auto [costm_perm]

theorem costm_tp (left right : Array aspis_core.field.M31 8#usize) :
    CostLE (C.aspis_statement.pool_v1.format.pool_v1_tree_parent left right) 1 := by
  unfold C.aspis_statement.pool_v1.format.pool_v1_tree_parent
  try dsimp only
  cost_auto [costm_mnc]
theorem sim_aspis_statement_poseidon2_hash_fields_loop0_body (iter : core.slice.iter.Chunks aspis_core.field.M31)
  (state : Array aspis_core.field.M31 16#usize) :
    SimCost (C.aspis_statement.poseidon2.hash_fields_loop0.body iter state) (aspis_statement.poseidon2.hash_fields_loop0.body iter state) 1 := by
  unfold C.aspis_statement.poseidon2.hash_fields_loop0.body aspis_statement.poseidon2.hash_fields_loop0.body
  try dsimp only
  simcost_auto [sim_aspis_statement_poseidon2_permute_optimized_untraced]

open AspisContracts.CoreSliceIteratorModel in
theorem hf0_body_real (view : FieldView2) (proj : FieldProjection2 view)
    (iter : core.slice.iter.Chunks aspis_core.field.M31) (state : Array aspis_core.field.M31 16#usize)
    (hpos : 0 < (view iter).2)
    (cf : ControlFlow (core.slice.iter.Chunks aspis_core.field.M31 × Array aspis_core.field.M31 16#usize)
      (Array aspis_core.field.M31 16#usize))
    (h : aspis_statement.poseidon2.hash_fields_loop0.body iter state = Result.ok cf) :
    ∀ x', cf = ControlFlow.cont x' → (view iter).1 ≠ [] ∧ (view x'.1).1 = (view iter).1.drop (view iter).2 ∧
      (view x'.1).2 = (view iter).2 := by
  intro x' hx'
  unfold aspis_statement.poseidon2.hash_fields_loop0.body at h
  obtain ⟨⟨ans, it'⟩, hNext, hBody⟩ := bind_ok_inv' _ _ _ h
  simp only [Aeneas.Std.uncurry_apply_pair] at hBody
  obtain ⟨hDrop, hSz, hAns⟩ := proj.2 iter ans it' hpos hNext
  cases ans with
  | none => simp only [] at hBody; have e := Result.ok_injective hBody; subst e; cases hx'
  | some part =>
    simp only [] at hBody
    obtain ⟨hne, _⟩ := hAns
    obtain ⟨x1, -, hB1⟩ := bind_ok_inv' _ _ _ hBody
    obtain ⟨x2, -, hB2⟩ := bind_ok_inv' _ _ _ hB1
    obtain ⟨x3, -, hB3⟩ := bind_ok_inv' _ _ _ hB2
    obtain ⟨x4, -, hB4⟩ := bind_ok_inv' _ _ _ hB3
    have e := Result.ok_injective hB4
    subst e
    cases hx'
    exact ⟨hne, hDrop, hSz⟩

theorem hf0_body_exit (iter : core.slice.iter.Chunks aspis_core.field.M31)
    (state : Array aspis_core.field.M31 16#usize) (s : Nat)
    (r : ControlFlow (core.slice.iter.Chunks aspis_core.field.M31 × Array aspis_core.field.M31 16#usize)
      (Array aspis_core.field.M31 16#usize)) (s' : Nat)
    (hrun : (C.aspis_statement.poseidon2.hash_fields_loop0.body iter state).run s = Result.ok (r, s')) :
    (∀ b, r = ControlFlow.done b → s' ≤ s) ∧ (∀ x, r = ControlFlow.cont x → s' ≤ s + 1) := by
  unfold C.aspis_statement.poseidon2.hash_fields_loop0.body at hrun
  obtain ⟨p, s1, hs1, h1⟩ := inv_bind (CostLE.lift _) hrun
  obtain ⟨o, it1⟩ := p
  simp only [] at h1
  cases o with
  | none =>
    try simp only [] at h1
    obtain ⟨hlast, hs⟩ := run_lift_ok_inv h1
    have := Result.ok_injective hlast; subst this
    constructor
    · intro b _; omega
    · intro x hx; cases hx
  | some chunk =>
    try simp only [] at h1
    obtain ⟨_, s2, hs2, h2⟩ := inv_bind (CostLE.lift _) h1
    obtain ⟨_, s3, hs3, h3⟩ := inv_bind (CostLE.lift _) h2
    obtain ⟨_, s4, hs4, h4⟩ := inv_bind (CostLE.lift _) h3
    obtain ⟨_, s5, hs5, h5⟩ := inv_bind (costm_perm _) h4
    obtain ⟨hlast, hs6⟩ := run_lift_ok_inv h5
    have := Result.ok_injective hlast; subst this
    constructor
    · intro b hb; cases hb
    · intro x hx; omega

open AspisContracts.CoreSliceIteratorModel in
theorem sim_aspis_statement_poseidon2_hash_fields_loop0 (view : FieldView2) (proj : FieldProjection2 view)
    (iter : core.slice.iter.Chunks aspis_core.field.M31) (state : Array aspis_core.field.M31 16#usize)
    (h8 : (view iter).2 = 8) :
    SimCost (C.aspis_statement.poseidon2.hash_fields_loop0 iter state)
      (aspis_statement.poseidon2.hash_fields_loop0 iter state) (((view iter).1.length + 7) / 8) := by
  unfold C.aspis_statement.poseidon2.hash_fields_loop0 aspis_statement.poseidon2.hash_fields_loop0
  intro s b hb
  have key := loopC_simcost
    (fun p : core.slice.iter.Chunks aspis_core.field.M31 × Array aspis_core.field.M31 16#usize =>
      C.aspis_statement.poseidon2.hash_fields_loop0.body p.1 p.2)
    (fun p : core.slice.iter.Chunks aspis_core.field.M31 × Array aspis_core.field.M31 16#usize =>
      aspis_statement.poseidon2.hash_fields_loop0.body p.1 p.2)
    (fun p => ((view p.1).1.length + 7) / 8) (fun p => (view p.1).2 = 8) 1 0 ?_ _ (iter, state) rfl h8 b hb s
  · obtain ⟨s', h1, h2⟩ := key
    exact ⟨s', h1, by simpa using h2⟩
  · rintro ⟨it, st⟩ hP x hx s0
    obtain ⟨s1, h1, h2⟩ := sim_aspis_statement_poseidon2_hash_fields_loop0_body it st s0 x hx
    refine ⟨s1, h1, ?_, ?_⟩
    · intro x' hx'
      subst hx'
      obtain ⟨hne, hdrop, hsz⟩ := hf0_body_real view proj it st (by simp only [] at hP; omega) _ hx _ rfl
      simp only [] at hP hdrop hsz ⊢
      have hlen : 0 < ((view it).1).length := List.length_pos_of_ne_nil hne
      refine ⟨by omega, ?_, h2⟩
      rw [hdrop, List.length_drop]
      omega
    · intro b' hb'
      subst hb'
      have := (hf0_body_exit it st s0 _ s1 h1).1 b' rfl
      omega
open AspisContracts.CoreSliceIteratorModel in
theorem sim_aspis_statement_poseidon2_hash_fields (view : FieldView2) (proj : FieldProjection2 view)
    (domain : aspis_core.field.M31) (input : Slice aspis_core.field.M31) :
    SimCost (C.aspis_statement.poseidon2.hash_fields domain input)
      (aspis_statement.poseidon2.hash_fields domain input) (max 1 ((input.val.length + 7) / 8)) := by
  unfold C.aspis_statement.poseidon2.hash_fields aspis_statement.poseidon2.hash_fields
  have hRATE : aspis_statement.poseidon2.RATE = 8#usize := by
    unfold aspis_statement.poseidon2.RATE; rfl
  refine SimCost.bindS (N1 := 0) (SimCost.lift _) (fun state1 => ?_) (by omega)
  refine SimCost.bindS (N1 := 0) (SimCost.lift _) (fun i1 => ?_) (by omega)
  refine SimCost.bindS (N1 := 0) (SimCost.lift _) (fun i2 => ?_) (by omega)
  refine SimCost.bindS (N1 := 0) (SimCost.lift _) (fun p => ?_) (by omega)
  obtain ⟨junk, back⟩ := p
  simp only [Aeneas.Std.uncurry_apply_pair]
  refine SimCost.bindS (N1 := 0) (SimCost.lift _) (fun b => ?_) (by omega)
  refine SimCost.ite' ?_ ?_
  · simcost_auto [sim_aspis_statement_poseidon2_permute_optimized_untraced]
  · refine SimCost.bindV (N1 := 0) (N2 := (input.val.length + 7) / 8)
      (V := fun it => (view it).1 = input.val ∧ (view it).2 = 8) (SimCost.lift _) ?_ (fun it hv => ?_) (by omega)
    · intro it hit
      rw [hRATE] at hit
      have h1 := proj.1 input 8#usize it (by decide) hit
      refine ⟨by rw [h1], by rw [h1]; rfl⟩
    · refine SimCost.bindS (N1 := ((view it).1.length + 7) / 8)
        (sim_aspis_statement_poseidon2_hash_fields_loop0 view proj it _ hv.2) (fun st => ?_) (by rw [hv.1])
      simcost_auto []
theorem push_values'' {T : Type} {v out : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.push v x = .ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp only [alloc.vec.Vec.from_val, List.concat_eq_append]
  · exact False.elim (fail_not_ok h)

open AspisContracts.CoreSliceIteratorModel in
theorem sim_aspis_statement_spend_note_commitment (view : FieldView2) (proj : FieldProjection2 view)
    (owner_key : Array aspis_core.field.M31 8#usize) (value : Std.U32)
    (asset_id : aspis_core.field.M31) (salt : Array aspis_core.field.M31 8#usize) :
    SimCost (C.aspis_statement.spend.note_commitment owner_key value asset_id salt)
      (aspis_statement.spend.note_commitment owner_key value asset_id salt) 3 := by
  unfold C.aspis_statement.spend.note_commitment aspis_statement.spend.note_commitment
  have hown : owner_key.val.length = 8 := by simp
  have hsalt : salt.val.length = 8 := by simp
  refine SimCost.bindV (N1 := 0) (N2 := 3)
    (V := fun v => v.val = owner_key.val) (SimCost.lift _) ?_ (fun v1 hv1 => ?_) (by omega)
  · intro v hv
    obtain ⟨x, hx, hxv⟩ := spec_result (append_digest_spec (alloc.vec.Vec.with_capacity aspis_core.field.M31 18#usize)
      owner_key (by simp [alloc.vec.Vec.with_capacity]))
    rw [hx] at hv
    have := Result.ok_injective hv
    subst this
    simpa [alloc.vec.Vec.with_capacity] using hxv
  · refine SimCost.bindV (N1 := 0) (N2 := 3)
      (V := fun v => v.val = owner_key.val ++ [value]) (SimCost.lift _) ?_ (fun v2 hv2 => ?_) (by omega)
    · intro v hv
      rw [push_values'' hv, hv1]
    · refine SimCost.bindV (N1 := 0) (N2 := 3)
        (V := fun v => v.val = owner_key.val ++ [value, asset_id]) (SimCost.lift _) ?_ (fun v3 hv3 => ?_) (by omega)
      · intro v hv
        rw [push_values'' hv, hv2]; simp
      · refine SimCost.bindV (N1 := 0) (N2 := 3)
          (V := fun v => v.val = owner_key.val ++ [value, asset_id] ++ salt.val) (SimCost.lift _) ?_ (fun v4 hv4 => ?_) (by omega)
        · intro v hv
          obtain ⟨x, hx, hxv⟩ := spec_result (append_digest_spec v3 salt (by rw [hv3]; simp [hown]))
          rw [hx] at hv
          have := Result.ok_injective hv
          subst this
          rw [hxv, hv3]
        · have hlen : (alloc.vec.Vec.deref v4).val.length = 18 := by
            simp [alloc.vec.Vec.deref, hv4, hown, hsalt]
          have := sim_aspis_statement_poseidon2_hash_fields view proj aspis_statement.spend.DOMAIN_NOTE (alloc.vec.Vec.deref v4)
          refine SimCost.mono this ?_
          omega
theorem sim_aspis_statement_pool_v1_format_pool_v1_note_commitment (view : AspisContracts.CoreSliceIteratorModel.FieldView2) (proj : AspisContracts.CoreSliceIteratorModel.FieldProjection2 view) (owner_key : Array aspis_core.field.M31 8#usize) (value : Std.U32)
  (asset_id : aspis_core.field.M31) (salt : Array aspis_core.field.M31 8#usize) :
    SimCost (C.aspis_statement.pool_v1.format.pool_v1_note_commitment owner_key value asset_id salt) (aspis_statement.pool_v1.format.pool_v1_note_commitment owner_key value asset_id salt) 3 := by
  unfold C.aspis_statement.pool_v1.format.pool_v1_note_commitment aspis_statement.pool_v1.format.pool_v1_note_commitment
  try dsimp only
  simcost_auto [sim_aspis_statement_spend_note_commitment view proj]

theorem sim_aspis_statement_poseidon2_merkle_node_compress_v3 (left : Array aspis_core.field.M31 8#usize)
  (right : Array aspis_core.field.M31 8#usize) :
    SimCost (C.aspis_statement.poseidon2.merkle_node_compress_v3 left right) (aspis_statement.poseidon2.merkle_node_compress_v3 left right) 1 := by
  unfold C.aspis_statement.poseidon2.merkle_node_compress_v3 aspis_statement.poseidon2.merkle_node_compress_v3
  try dsimp only
  simcost_auto [sim_aspis_statement_poseidon2_permute_optimized_untraced]

theorem sim_aspis_statement_pool_v1_format_pool_v1_tree_parent (left : Array aspis_core.field.M31 8#usize)
  (right : Array aspis_core.field.M31 8#usize) :
    SimCost (C.aspis_statement.pool_v1.format.pool_v1_tree_parent left right) (aspis_statement.pool_v1.format.pool_v1_tree_parent left right) 1 := by
  unfold C.aspis_statement.pool_v1.format.pool_v1_tree_parent aspis_statement.pool_v1.format.pool_v1_tree_parent
  try dsimp only
  simcost_auto [sim_aspis_statement_poseidon2_merkle_node_compress_v3]

theorem sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_reconstruct_nonfull_root_from_level_loop_body (i : Std.U64) (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
  (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
  (iter : core.ops.range.Range Std.Usize)
  (node : Array aspis_core.field.M31 8#usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body i a empty iter node) (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body i a empty iter node) 1 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_format_pool_v1_tree_parent]

theorem rec_body_exit (i : U64) (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (iter : core.ops.range.Range Usize) (node : Array aspis_core.field.M31 8#usize)
    (s : Nat) (r : ControlFlow (core.ops.range.Range Usize × Array aspis_core.field.M31 8#usize)
        (Array aspis_core.field.M31 8#usize)) (s' : Nat)
    (hrun : (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
      i a empty iter node).run s = Result.ok (r, s')) :
    (∀ b, r = ControlFlow.done b → s' ≤ s) ∧ (∀ x, r = ControlFlow.cont x → s' ≤ s + 1) := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body at hrun
  obtain ⟨p, s1, hs1, h1⟩ := inv_bind (CostLE.lift _) hrun
  obtain ⟨o, it1⟩ := p
  simp only [] at h1
  cases o with
  | none =>
    try simp only [] at h1
    obtain ⟨hlast, hs⟩ := run_lift_ok_inv h1
    have := Result.ok_injective hlast; subst this
    constructor
    · intro b _; omega
    · intro x hx; cases hx
  | some level =>
    try simp only [] at h1
    obtain ⟨_, s2, hs2, h2⟩ := inv_bind (CostLE.lift _) h1
    obtain ⟨_, s3, hs3, h3⟩ := inv_bind (CostLE.lift _) h2
    obtain ⟨_, s4, hs4, h4⟩ := inv_bind (CostLE.lift _) h3
    split at h4
    · obtain ⟨_, s5, hs5, h5⟩ := inv_bind (CostLE.lift _) h4
      obtain ⟨_, s6, hs6, h6⟩ := inv_bind (costm_tp _ _) h5
      obtain ⟨hlast, hs7⟩ := run_lift_ok_inv h6
      have := Result.ok_injective hlast; subst this
      constructor
      · intro b hb; cases hb
      · intro x hx; omega
    · obtain ⟨_, s5, hs5, h5⟩ := inv_bind (CostLE.lift _) h4
      obtain ⟨_, s6, hs6, h6⟩ := inv_bind (costm_tp _ _) h5
      obtain ⟨hlast, hs7⟩ := run_lift_ok_inv h6
      have := Result.ok_injective hlast; subst this
      constructor
      · intro b hb; cases hb
      · intro x hx; omega

open Aeneas.Std.WP in
theorem rec_body_dec (i : U64) (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (iter : core.ops.range.Range Usize) (node : Array aspis_core.field.M31 8#usize)
    (iter' : core.ops.range.Range Usize) (node' : Array aspis_core.field.M31 8#usize)
    (h : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
      i a empty iter node = Result.ok (ControlFlow.cont (iter', node'))) :
    iter.start.val < iter.«end».val ∧ iter'.start.val = iter.start.val + 1 ∧ iter'.«end» = iter.«end» := by
  unfold aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body at h
  obtain ⟨⟨opt, it1⟩, hNext, hBody⟩ := bind_ok_inv' _ _ _ h
  simp only [Aeneas.Std.uncurry_apply_pair] at hBody
  have hNSpec : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      ⦃ fun (o, next) =>
          (if iter.start.val < iter.«end».val then o = some iter.start ∧ next.start.val = iter.start.val + 1
           else o = none ∧ next.start = iter.start) ∧ next.«end» = iter.«end» ⦄ :=
    core.iter.range.IteratorRange.next_UScalar_spec (fun _ => rfl) (fun _ _ => rfl) _
  obtain ⟨⟨opt', it1'⟩, hEq, ⟨hSpec, hEnd⟩⟩ := spec_result hNSpec
  have hPair : (opt', it1') = (opt, it1) := Result.ok_injective (hEq.symm.trans hNext)
  cases hPair
  by_cases hlt : iter.start.val < iter.«end».val
  · rw [if_pos hlt] at hSpec
    obtain ⟨rfl, hs⟩ := hSpec
    refine ⟨hlt, ?_⟩
    simp only [lift, bind_ok] at hBody
    split at hBody
    all_goals
      obtain ⟨x1, -, hB1⟩ := bind_ok_inv' _ _ _ hBody
      obtain ⟨x2, -, hB2⟩ := bind_ok_inv' _ _ _ hB1
      have e := Result.ok_injective hB2
      injection e with e1
      injection e1 with e2 e3
      subst e2
      exact ⟨hs, hEnd⟩
  · rw [if_neg hlt] at hSpec
    obtain ⟨rfl, _⟩ := hSpec
    simp only [] at hBody
    cases Result.ok_injective hBody

theorem sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_reconstruct_nonfull_root_from_level_loop
    (iter : core.ops.range.Range Usize) (i : U64)
    (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (node : Array aspis_core.field.M31 8#usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop iter i a empty node)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop iter i a empty node)
      (iter.«end».val - iter.start.val) := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
    aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
  intro s b hb
  have key := loopC_simcost
    (fun p : core.ops.range.Range Usize × Array aspis_core.field.M31 8#usize =>
      C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body i a empty p.1 p.2)
    (fun p : core.ops.range.Range Usize × Array aspis_core.field.M31 8#usize =>
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body i a empty p.1 p.2)
    (fun p => p.1.«end».val - p.1.start.val) (fun _ => True) 1 0 ?_ _ (iter, node) rfl trivial b hb s
  · obtain ⟨s', h1, h2⟩ := key
    exact ⟨s', h1, by simpa using h2⟩
  · rintro ⟨it, nd⟩ _ x hx s0
    obtain ⟨s1, h1, h2⟩ := sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_reconstruct_nonfull_root_from_level_loop_body i a empty it nd s0 x hx
    refine ⟨s1, h1, ?_, ?_⟩
    · intro x' hx'
      subst hx'
      obtain ⟨hl, hs, he⟩ := rec_body_dec i a empty it nd x'.1 x'.2 hx
      refine ⟨trivial, ?_, h2⟩
      have he' : x'.1.«end».val = it.«end».val := by rw [he]
      simp only []
      omega
    · intro b' hb'
      subst hb'
      have := (rec_body_exit i a empty it nd s0 _ s1 h1).1 b' rfl
      omega
theorem sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_reconstruct_nonfull_root_from_level
    (self : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) (start_level : Usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level self empty start_level)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level self empty start_level)
      (20 - start_level.val) := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
    aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
  have hD : (aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH).val = 20 := by
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH; rfl
  simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_reconstruct_nonfull_root_from_level_loop]
theorem sim_aspis_statement_pool_v1_incremental_merkle_append_one_core_v1_loop_body (leaf_index : Std.U64)
  (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
  (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
  (carry : Array aspis_core.field.M31 8#usize) (carry_level : Std.Usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leaf_index empty frontier carry carry_level) (aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leaf_index empty frontier carry carry_level) 1 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_format_pool_v1_tree_parent]

theorem app_body_real (n : U64) (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (f : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (c : Array aspis_core.field.M31 8#usize) (l : Usize)
    (cf : ControlFlow ((Array (Array aspis_core.field.M31 8#usize) 20#usize) × (Array aspis_core.field.M31 8#usize) × Usize)
      ((Array (Array aspis_core.field.M31 8#usize) 20#usize) × (Array aspis_core.field.M31 8#usize) × Usize))
    (h : aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body n empty f c l = Result.ok cf) :
    (∀ x', cf = ControlFlow.cont x' → l.val < 20 ∧ x'.2.2.val = l.val + 1) ∧
    (∀ y, cf = ControlFlow.done y → y.2.2 = l) := by
  unfold aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body at h
  have hD : (aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH).val = 20 := by
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH; rfl
  split at h
  · rename_i hlt
    have hl20 : l.val < 20 := by
      have := hlt; simp only [Aeneas.Std.UScalar.lt_equiv] at this; omega
    simp only [lift, bind_ok] at h
    split at h
    · obtain ⟨x1, -, hB1⟩ := bind_ok_inv' _ _ _ h
      obtain ⟨x2, -, hB2⟩ := bind_ok_inv' _ _ _ hB1
      obtain ⟨x3, -, hB3⟩ := bind_ok_inv' _ _ _ hB2
      obtain ⟨x4, -, hB4⟩ := bind_ok_inv' _ _ _ hB3
      have e := Result.ok_injective hB4
      subst e
      refine ⟨fun x' hx' => ?_, fun y hy => ?_⟩
      · cases hx'
        exact ⟨hl20, carry_next_val3 l hl20⟩
      · cases hy
    · have e := Result.ok_injective h
      subst e
      refine ⟨fun x' hx' => ?_, fun y hy => ?_⟩
      · cases hx'
      · cases hy; rfl
  · have e := Result.ok_injective h
    subst e
    refine ⟨fun x' hx' => ?_, fun y hy => ?_⟩
    · cases hx'
    · cases hy; rfl

theorem app_body_exit (n : U64) (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (f : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (c : Array aspis_core.field.M31 8#usize) (l : Usize) (s : Nat)
    (r : ControlFlow ((Array (Array aspis_core.field.M31 8#usize) 20#usize) × (Array aspis_core.field.M31 8#usize) × Usize)
      ((Array (Array aspis_core.field.M31 8#usize) 20#usize) × (Array aspis_core.field.M31 8#usize) × Usize))
    (s' : Nat)
    (hrun : (C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body n empty f c l).run s
      = Result.ok (r, s')) :
    (∀ b, r = ControlFlow.done b → s' ≤ s) ∧ (∀ x, r = ControlFlow.cont x → s' ≤ s + 1) := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body at hrun
  split at hrun
  · obtain ⟨_, s2, hs2, h2⟩ := inv_bind (CostLE.lift _) hrun
    obtain ⟨_, s3, hs3, h3⟩ := inv_bind (CostLE.lift _) h2
    obtain ⟨_, s4, hs4, h4⟩ := inv_bind (CostLE.lift _) h3
    split at h4
    · obtain ⟨_, s5, hs5, h5⟩ := inv_bind (CostLE.lift _) h4
      obtain ⟨_, s6, hs6, h6⟩ := inv_bind (costm_tp _ _) h5
      obtain ⟨_, s7, hs7, h7⟩ := inv_bind (CostLE.lift _) h6
      obtain ⟨_, s8, hs8, h8⟩ := inv_bind (CostLE.lift _) h7
      obtain ⟨_, s9, hs9, h9⟩ := inv_bind (CostLE.lift _) h8
      obtain ⟨hlast, hs10⟩ := run_lift_ok_inv h9
      have e := Result.ok_injective hlast; subst e
      refine ⟨fun b hb => ?_, fun x hx => ?_⟩
      · cases hb
      · omega
    · obtain ⟨hlast, hs10⟩ := run_lift_ok_inv h4
      have e := Result.ok_injective hlast; subst e
      refine ⟨fun b hb => ?_, fun x hx => ?_⟩
      · omega
      · cases hx
  · obtain ⟨hlast, hs10⟩ := run_lift_ok_inv hrun
    have e := Result.ok_injective hlast; subst e
    refine ⟨fun b hb => ?_, fun x hx => ?_⟩
    · omega
    · cases hx

theorem app_loop_aux (leaf_index : U64) (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    ∀ (n : Nat) (f : Array (Array aspis_core.field.M31 8#usize) 20#usize)
      (c : Array aspis_core.field.M31 8#usize) (l : Usize), 20 - l.val = n → l.val ≤ 20 →
      ∀ r, aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop leaf_index empty f c l
          = Result.ok r →
      ∀ s, ∃ s', (C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop leaf_index empty f c l).run s
          = Result.ok (r, s') ∧ s' + (20 - r.2.2.val) ≤ s + (20 - l.val) ∧ r.2.2.val ≤ 20 ∧ l.val ≤ r.2.2.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f c l hn hl r hr s
    unfold aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop at hr
    unfold C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop
    rw [loop.eq_1] at hr
    obtain ⟨cf, hBody, hCont⟩ := bind_ok_inv' _ _ _ hr
    have hBody' : aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leaf_index empty f c l = Result.ok cf := hBody
    obtain ⟨s1, hb, hcost⟩ := sim_aspis_statement_pool_v1_incremental_merkle_append_one_core_v1_loop_body leaf_index empty f c l s cf hBody'
    obtain ⟨hdone, hcont⟩ := app_body_exit leaf_index empty f c l s cf s1 hb
    obtain ⟨hrc, hrd⟩ := app_body_real leaf_index empty f c l cf hBody'
    cases cf with
    | cont x' =>
      obtain ⟨hl20, hnext⟩ := hrc x' rfl
      have hc1 := hcont x' rfl
      obtain ⟨f', c', l'⟩ := x'
      have hCont' : aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop leaf_index empty f' c' l' = Result.ok r := by
        unfold aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop
        exact hCont
      obtain ⟨s2, h2, c2, d2, e2⟩ := ih (20 - l'.val) (by simp only [] at hnext; omega) f' c' l' rfl (by simp only [] at hnext; omega) r hCont' s1
      refine ⟨s2, ?_, ?_, d2, ?_⟩
      · have := loopC_step_cont (body := fun p : _ × _ × _ => C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leaf_index empty p.1 p.2.1 p.2.2) (x := (f, c, l)) (x' := (f', c', l')) hb
        rw [this]
        unfold C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop at h2
        exact h2
      · simp only [] at hnext c2 e2 ⊢
        omega
      · simp only [] at hnext e2 ⊢
        omega
    | done y =>
      have hy := hrd y rfl
      have : y = r := by have := Result.ok_injective hCont; exact this
      subst this
      refine ⟨s1, ?_, ?_, ?_, ?_⟩
      · exact loopC_step_done (body := fun p : _ × _ × _ => C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leaf_index empty p.1 p.2.1 p.2.2) (x := (f, c, l)) hb
      · have := hdone y rfl; rw [hy]; omega
      · rw [hy]; exact hl
      · rw [hy]
theorem sim_aspis_statement_pool_v1_incremental_merkle_append_one_core_v1 (leaf_index : U64)
    (source_frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (leaf : Array aspis_core.field.M31 8#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1 leaf_index source_frontier leaf empty)
      (aspis_statement.pool_v1.incremental_merkle.append_one_core_v1 leaf_index source_frontier leaf empty) 20 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1
    aspis_statement.pool_v1.incremental_merkle.append_one_core_v1
  have hD : (aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH).val = 20 := by
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH; rfl
  refine SimCost.bindS (N1 := 0) (SimCost.lift _) (fun i => ?_) (by omega)
  refine SimCost.ite' ?_ ?_
  · exact SimCost.mono (SimCost.lift _) (by omega)
  · refine SimCost.bindD (P := fun x => x.2.2.val) (Q := fun x => 20 - x.2.2.val)
      (V := fun x => x.2.2.val ≤ 20) ?_ ?_ ?_
    · intro s x hx
      obtain ⟨s1, h1, h2, h3, h4⟩ := app_loop_aux leaf_index empty 20 source_frontier leaf 0#usize (by simp)
        (by simp) x hx s
      exact ⟨s1, h1, by omega, h3⟩
    · rintro ⟨fr, root, lvl⟩ hV
      simp only [Aeneas.Std.uncurry_apply_pair] at *
      simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_reconstruct_nonfull_root_from_level]
    · rintro ⟨fr, root, lvl⟩ hV
      simp only [] at hV ⊢
      omega
theorem sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_append_one_to_validated_with_empty_roots (self : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1)
  (leaf : Array aspis_core.field.M31 8#usize)
  (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots self leaf empty) (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots self leaf empty) 20 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_append_one_core_v1]

theorem sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_reconstruct_nonfull_root (self : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1)
  (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root self empty) (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root self empty) 20 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_reconstruct_nonfull_root_from_level]

theorem sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_validate_with_empty_roots (self : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1)
  (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots self empty) (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots self empty) 20 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_reconstruct_nonfull_root]

theorem sim0_validate_with_empty_roots
    (self : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (h : self.next_leaf_index = 0#u64) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots self empty)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots self empty) 0 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
    aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
  simcost_steps [sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_reconstruct_nonfull_root]
  all_goals first | omega | contradiction
theorem sim_aspis_statement_pool_v1_incremental_merkle_ValidatedIncrementalMerkleTreeV1_from_parts (next_leaf_index : Std.U64) (root : Array aspis_core.field.M31 8#usize)
  (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
  (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts next_leaf_index root frontier empty) (aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts next_leaf_index root frontier empty) 20 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_validate_with_empty_roots]

theorem sim_aspis_statement_pool_v1_incremental_merkle_ValidatedIncrementalMerkleTreeV1_decode (bytes : Slice Std.U8)
  (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.decode bytes empty) (aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.decode bytes empty) 20 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.decode aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.decode
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_ValidatedIncrementalMerkleTreeV1_from_parts]

theorem sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_decode_with_empty_roots (bytes : Slice Std.U8)
  (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.decode_with_empty_roots bytes empty) (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.decode_with_empty_roots bytes empty) 20 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.decode_with_empty_roots aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.decode_with_empty_roots
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_ValidatedIncrementalMerkleTreeV1_decode]

theorem sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_encode_with_empty_roots (self : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1)
  (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots self empty) (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots self empty) 20 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_validate_with_empty_roots]

theorem sim0_encode_with_empty_roots
    (self : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (h : self.next_leaf_index = 0#u64) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots self empty)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots self empty) 0 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots
    aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots
  simcost_steps [sim0_validate_with_empty_roots self empty h]
  all_goals first | omega | contradiction | assumption
theorem sim_aspis_statement_pool_v1_pair_forest_accounts_decode_pool_v1_pair_forest_lane_state_v1 (bytes : Slice Std.U8)
  (pair_empty_roots : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    SimCost (C.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 bytes pair_empty_roots) (aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 bytes pair_empty_roots) 20 := by
  unfold C.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_decode_with_empty_roots]

theorem sim_aspis_statement_pool_v1_pair_forest_accounts_encode_pool_v1_pair_forest_lane_state_v1 (lane :
  aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (pair_empty_roots : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    SimCost (C.aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 lane pair_empty_roots) (aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 lane pair_empty_roots) 20 := by
  unfold C.aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_encode_with_empty_roots]

theorem sim0_encode_lane
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (pair_empty_roots : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (h : lane.tree.next_leaf_index = 0#u64) :
    SimCost (C.aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 lane pair_empty_roots)
      (aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 lane pair_empty_roots) 0 := by
  unfold C.aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
  simcost_steps [sim0_encode_with_empty_roots lane.tree pair_empty_roots h]
  all_goals first | omega | contradiction | assumption
theorem sim_aspis_statement_pool_v1_pair_tree_profile_PoolV1PairLeafWitnessV1_leaf_digest (self : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1) :
    SimCost (C.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest self) (aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest self) 1 := by
  unfold C.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_format_pool_v1_tree_parent]

theorem sim_pair_forest_decode_lane_account (program_id : solana_pubkey.Pubkey) (master : solana_pubkey.Pubkey)
  (expected_lane : Std.U8) (account : solana_account_info.AccountInfo)
  (writable : Bool) :
    SimCost (C.pair_forest.decode_lane_account program_id master expected_lane account writable) (pair_forest.decode_lane_account program_id master expected_lane account writable) 20 := by
  unfold C.pair_forest.decode_lane_account pair_forest.decode_lane_account
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_pair_forest_accounts_decode_pool_v1_pair_forest_lane_state_v1]

theorem sim_pair_forest_decode_deposit_lane_box_v1 (program_id : solana_pubkey.Pubkey) (master : solana_pubkey.Pubkey)
  (lane_id : Std.U8) (lane_account : solana_account_info.AccountInfo) :
    SimCost (C.pair_forest.decode_deposit_lane_box_v1 program_id master lane_id lane_account) (pair_forest.decode_deposit_lane_box_v1 program_id master lane_id lane_account) 20 := by
  unfold C.pair_forest.decode_deposit_lane_box_v1 pair_forest.decode_deposit_lane_box_v1
  try dsimp only
  simcost_auto [sim_pair_forest_decode_lane_account]

theorem genesis_state_zero (master : solana_pubkey.Pubkey) (lane_id bump : Std.U8)
    (x : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : pair_forest.genesis_lane_state master lane_id bump = Result.ok x) :
    x.tree.next_leaf_index = 0#u64 := by
  unfold pair_forest.genesis_lane_state at h
  obtain ⟨x1, -, h1⟩ := bind_ok_inv' _ _ _ h
  obtain ⟨x2, -, h2⟩ := bind_ok_inv' _ _ _ h1
  obtain ⟨x3, -, h3⟩ := bind_ok_inv' _ _ _ h2
  obtain ⟨x4, -, h4⟩ := bind_ok_inv' _ _ _ h3
  have e := Result.ok_injective h4
  subst e
  rfl

theorem sim_pair_forest_genesis_lane_image_box_v1 (expected_master : solana_pubkey.Pubkey)
    (lane_id : Std.U8) (lane_bump : Std.U8) :
    SimCost (C.pair_forest.genesis_lane_image_box_v1 expected_master lane_id lane_bump)
      (pair_forest.genesis_lane_image_box_v1 expected_master lane_id lane_bump) 0 := by
  unfold C.pair_forest.genesis_lane_image_box_v1 pair_forest.genesis_lane_image_box_v1
  refine SimCost.bindV (N1 := 0) (N2 := 0)
    (V := fun x => x.tree.next_leaf_index = 0#u64) (SimCost.lift _) ?_ (fun x hx => ?_) (by omega)
  · intro x hx; exact genesis_state_zero _ _ _ x hx
  · simcost_steps [sim0_encode_lane x _ hx]
    all_goals first | omega | contradiction | assumption
theorem sim_pair_forest_genesis_lane_images_v1 (expected_master : solana_pubkey.Pubkey) (lane_bumps : Array Std.U8 8#usize) :
    SimCost (C.pair_forest.genesis_lane_images_v1 expected_master lane_bumps) (pair_forest.genesis_lane_images_v1 expected_master lane_bumps) 0 := by
  unfold C.pair_forest.genesis_lane_images_v1 pair_forest.genesis_lane_images_v1
  try dsimp only
  simcost_auto [sim_pair_forest_genesis_lane_image_box_v1]

theorem sim_pair_forest_prepare_deposit_append_v1 (lane :
  aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (lane_id : Std.U8) (pair_leaf : Array aspis_core.field.M31 8#usize) :
    SimCost (C.pair_forest.prepare_deposit_append_v1 lane lane_id pair_leaf) (pair_forest.prepare_deposit_append_v1 lane lane_id pair_leaf) 40 := by
  unfold C.pair_forest.prepare_deposit_append_v1 pair_forest.prepare_deposit_append_v1
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_append_one_to_validated_with_empty_roots, sim_aspis_statement_pool_v1_pair_forest_accounts_encode_pool_v1_pair_forest_lane_state_v1]

theorem sim_pair_forest_load_deposit_inputs_v1 (view : AspisContracts.CoreSliceIteratorModel.FieldView2) (proj : AspisContracts.CoreSliceIteratorModel.FieldProjection2 view) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) :
    SimCost (C.pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data) (pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data) 64 := by
  unfold C.pair_forest.load_deposit_inputs_v1 pair_forest.load_deposit_inputs_v1
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_format_pool_v1_note_commitment view proj, sim_aspis_statement_pool_v1_pair_tree_profile_PoolV1PairLeafWitnessV1_leaf_digest, sim_pair_forest_decode_deposit_lane_box_v1, sim_pair_forest_prepare_deposit_append_v1]

theorem sim_pair_forest_pool_v1_pair_forest_global_root_v1 (lane_roots : Array (Array aspis_core.field.M31 8#usize) 8#usize) :
    SimCost (C.pair_forest.pool_v1_pair_forest_global_root_v1 lane_roots) (pair_forest.pool_v1_pair_forest_global_root_v1 lane_roots) 7 := by
  unfold C.pair_forest.pool_v1_pair_forest_global_root_v1 pair_forest.pool_v1_pair_forest_global_root_v1
  try dsimp only
  simcost_auto [sim_aspis_statement_pool_v1_format_pool_v1_tree_parent]

theorem sim_pair_forest_plan_pair_forest_checkpoint_accounts_v1 (program_id : solana_pubkey.Pubkey)
  (master_account : solana_account_info.AccountInfo)
  (lane_accounts : Slice solana_account_info.AccountInfo)
  (checkpoint_account : solana_account_info.AccountInfo) :
    SimCost (C.pair_forest.plan_pair_forest_checkpoint_accounts_v1 program_id master_account lane_accounts checkpoint_account) (pair_forest.plan_pair_forest_checkpoint_accounts_v1 program_id master_account lane_accounts checkpoint_account) 7 := by
  unfold C.pair_forest.plan_pair_forest_checkpoint_accounts_v1 pair_forest.plan_pair_forest_checkpoint_accounts_v1
  try dsimp only
  simcost_auto [sim_pair_forest_pool_v1_pair_forest_global_root_v1]

theorem sim_pair_forest_process_pair_forest_checkpoint_with_runtime_v1 {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :
    SimCost (C.pair_forest.process_pair_forest_checkpoint_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime) (pair_forest.process_pair_forest_checkpoint_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime) 7 := by
  unfold C.pair_forest.process_pair_forest_checkpoint_with_runtime_v1 pair_forest.process_pair_forest_checkpoint_with_runtime_v1
  try dsimp only
  simcost_auto [sim_pair_forest_plan_pair_forest_checkpoint_accounts_v1]

theorem sim_pair_forest_process_pair_forest_deposit_with_runtime_v1 (view : AspisContracts.CoreSliceIteratorModel.FieldView2) (proj : AspisContracts.CoreSliceIteratorModel.FieldProjection2 view) {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :
    SimCost (C.pair_forest.process_pair_forest_deposit_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime) (pair_forest.process_pair_forest_deposit_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime) 64 := by
  unfold C.pair_forest.process_pair_forest_deposit_with_runtime_v1 pair_forest.process_pair_forest_deposit_with_runtime_v1
  try dsimp only
  simcost_auto [sim_pair_forest_load_deposit_inputs_v1 view proj]

theorem sim_pair_forest_process_pair_forest_native_initialize_with_runtime_v1 {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (initialization : state.PoolInitializationV1) (rent : solana_rent.Rent)
  (runtime : R) :
    SimCost (C.pair_forest.process_pair_forest_native_initialize_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts initialization rent runtime) (pair_forest.process_pair_forest_native_initialize_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts initialization rent runtime) 0 := by
  unfold C.pair_forest.process_pair_forest_native_initialize_with_runtime_v1 pair_forest.process_pair_forest_native_initialize_with_runtime_v1
  try dsimp only
  simcost_auto [sim_pair_forest_genesis_lane_images_v1]

theorem sim_pair_forest_process_pair_forest_initialize_with_runtime_v1 {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :
    SimCost (C.pair_forest.process_pair_forest_initialize_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime) (pair_forest.process_pair_forest_initialize_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime) 0 := by
  unfold C.pair_forest.process_pair_forest_initialize_with_runtime_v1 pair_forest.process_pair_forest_initialize_with_runtime_v1
  try dsimp only
  simcost_auto [sim_pair_forest_genesis_lane_images_v1, sim_pair_forest_process_pair_forest_native_initialize_with_runtime_v1]

theorem sim_processor_dispatch_pool_instruction_v1 (view : AspisContracts.CoreSliceIteratorModel.FieldView2) (proj : AspisContracts.CoreSliceIteratorModel.FieldProjection2 view) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) :
    SimCost (C.processor.dispatch_pool_instruction_v1 program_id accounts instruction_data) (processor.dispatch_pool_instruction_v1 program_id accounts instruction_data) 64 := by
  unfold C.processor.dispatch_pool_instruction_v1 processor.dispatch_pool_instruction_v1
  try dsimp only
  simcost_auto [sim_pair_forest_process_pair_forest_checkpoint_with_runtime_v1, sim_pair_forest_process_pair_forest_deposit_with_runtime_v1 view proj, sim_pair_forest_process_pair_forest_initialize_with_runtime_v1]

theorem sim_processor_process_instruction (view : AspisContracts.CoreSliceIteratorModel.FieldView2) (proj : AspisContracts.CoreSliceIteratorModel.FieldProjection2 view) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) :
    SimCost (C.processor.process_instruction program_id accounts instruction_data) (processor.process_instruction program_id accounts instruction_data) 64 := by
  unfold C.processor.process_instruction processor.process_instruction
  try dsimp only
  simcost_auto [sim_processor_dispatch_pool_instruction_v1 view proj]
