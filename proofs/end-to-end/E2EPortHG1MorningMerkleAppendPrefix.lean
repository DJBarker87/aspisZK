import E2EPortHG1MorningMerklePrefix

/-! Preserve the completed carry and root reconstruction charges through
the source append operation, with one shared depth budget. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.MerkleAppendPrefix

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisE2E.PoolCostF AspisE2E.PortH.G1.CheckpointPrefix.Retained
open AspisE2E.PortH.G1.MerklePrefix

private abbrev Digest := Array aspis_core.field.M31 8#usize
private abbrev Frontier := Array Digest 20#usize
private abbrev EmptyRoots := Array Digest 21#usize
private abbrev CarryState := Frontier × Digest × Usize
private abbrev Tree := aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1
private abbrev TreeError := aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError
private abbrev Reconstructed := core.result.Result Digest TreeError
private abbrev Appended :=
  core.result.Result (Tree × aspis_statement.pool_v1.incremental_merkle.AppendOneV1) TreeError

local notation "recLoop" =>
  aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
local notation "countRecLoop" =>
  C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
local notation "recFrom" =>
  aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
local notation "countRecFrom" =>
  C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
local notation "carryLoop" => aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop
local notation "countCarryLoop" => C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop

private theorem reconstruct_agrees (iter : core.ops.range.Range Usize)
    (leafIndex : U64) (frontier : Frontier) (empty : EmptyRoots) (node : Digest) :
    Agrees (iter.«end».val - iter.start.val)
      (reportReconstruct leafIndex frontier empty iter node)
      (countRecLoop iter leafIndex frontier empty node) (recLoop iter leafIndex frontier empty node) := by
  intro start report recorded
  obtain ⟨found, read, facts⟩ := reportReconstruct_exact leafIndex frontier empty iter node start
  exact (Option.some.inj (read.symm.trans recorded)) ▸ facts

private theorem reconstruct_total (iter : core.ops.range.Range Usize)
    (leafIndex : U64) (frontier : Frontier) (empty : EmptyRoots) (node : Digest) :
    Total (reportReconstruct leafIndex frontier empty iter node) := fun start =>
  let ⟨found, read, _⟩ := reportReconstruct_exact leafIndex frontier empty iter node start
  ⟨found, read⟩

private theorem carry_agrees (leafIndex : U64) (empty : EmptyRoots) (frontier : Frontier)
    (carry : Digest) (level : Usize) :
    Agrees (20 - level.val) (reportCarry leafIndex empty frontier carry level)
      (countCarryLoop leafIndex empty frontier carry level) (carryLoop leafIndex empty frontier carry level) := by
  intro start report recorded
  obtain ⟨found, read, facts⟩ := reportCarry_exact leafIndex empty frontier carry level start
  exact (Option.some.inj (read.symm.trans recorded)) ▸ facts

private theorem carry_total (leafIndex : U64) (empty : EmptyRoots) (frontier : Frontier)
    (carry : Digest) (level : Usize) :
    Total (reportCarry leafIndex empty frontier carry level) := fun start =>
  let ⟨found, read, _⟩ := reportCarry_exact leafIndex empty frontier carry level start
  ⟨found, read⟩

private theorem carry_remaining (leafIndex : U64) (empty : EmptyRoots) (frontier : Frontier)
    (carry : Digest) (level : Usize) (levelBound : level.val ≤ 20)
    (start : Nat) (answer : CarryState) (last : Nat)
    (recorded : reportCarry leafIndex empty frontier carry level start = some (.ok answer, last)) :
    last + (20 - answer.2.2.val) ≤ start + (20 - level.val) := by
  obtain ⟨source, counted, _⟩ := carry_agrees leafIndex empty frontier carry level
    start (.ok answer, last) recorded
  obtain ⟨other, _, run, budget⟩ := app_loop_aux leafIndex empty (20 - level.val)
    frontier carry level rfl levelBound start
  change countCarryLoop leafIndex empty frontier carry level start = outc (.ok answer) last at counted
  rw [source, outc_ok] at run
  rw [outc_ok] at counted
  have same := congrArg Prod.snd (Result.ok_injective (counted.symm.trans run))
  change last = other at same
  rw [same]
  exact (budget answer source).1

private theorem agrees_bind_remaining {α β : Type} {m : Prefix α} {c : CR α} {r : Result α}
    {f : α → Prefix β} {g : α → CR β} {h : α → Result β} {budget : Nat}
    (remaining : α → Nat) (head : Agrees budget m c r)
    (left : ∀ s a last, m s = some (.ok a, last) → last + remaining a ≤ s + budget)
    (tail : ∀ a, Agrees (remaining a) (f a) (g a) (h a)) :
    Agrees budget (m >>= f) (c >>= g) (r >>= h) := by
  intro s report recorded
  change ((m s).bind fun (answer, last) => match answer.match with
    | .ok a => f a last
    | .vis (.fail err) _ => some (.fail err, last)
    | .div => some (.div, last)) = some report at recorded
  cases read : m s with
  | none => simp [read] at recorded
  | some first =>
    obtain ⟨answer, last⟩ := first
    obtain ⟨source, counted, bound⟩ := head s (answer, last) read
    simp only [read, Option.bind_some] at recorded
    change r = answer at source
    change c s = outc answer last at counted
    change last ≤ s + budget at bound
    rcases result_trichotomy answer with ⟨a, rfl⟩ | ⟨err, rfl⟩ | rfl
    · simp only [Result.match.ok] at recorded
      obtain ⟨nextSource, nextCount, nextBound⟩ := tail a last report recorded
      have combined := left s a last read
      refine ⟨?_, ?_, by omega⟩
      · rw [source, bind_tc_ok, nextSource]
      · rw [bind_apply, counted, outc_ok, bind_ok, k_ok, nextCount]
    · change some (.fail err, last) = some report at recorded
      cases recorded
      refine ⟨?_, ?_, bound⟩
      · rw [source, bind_tc_fail]
      · rw [bind_apply, counted, outc_fail, bind_ok, k_error, outc_fail]
    · simp only [Result.match.div] at recorded
      cases recorded
      refine ⟨?_, ?_, bound⟩
      · rw [source, bind_tc_div]
      · rw [bind_apply, counted, outc_div, bind_div, outc_div]

private def reconstructFrom {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (self : Tree) (empty : EmptyRoots) (start_level : Usize)
    (reconstruct : core.ops.range.Range Usize → U64 → Frontier → EmptyRoots → Digest → M Digest) :
    M Reconstructed := do
  let i ← aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY
  if self.next_leaf_index >= i
  then
    pure (core.result.Result.Err
      aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError.TreeFull)
  else
    if start_level > aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    then
      pure (core.result.Result.Err
        aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError.IndexOutOfRange)
    else
      let node ← Array.index_usize empty start_level
      let node1 ←
        reconstruct
          {
            start := start_level,
            «end» := aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
          } self.next_leaf_index self.frontier empty node
      pure (core.result.Result.Ok node1)

private theorem depth_value :
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH.val = 20 := by
  unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  rfl

def reportReconstructFrom (self : Tree) (empty : EmptyRoots) (level : Usize) : Prefix Reconstructed :=
  reconstructFrom self empty level fun iter index frontier roots node =>
    reportReconstruct index frontier roots iter node

theorem reportReconstructFrom_agrees (self : Tree) (empty : EmptyRoots) (level : Usize) :
    Agrees (20 - level.val) (reportReconstructFrom self empty level)
      (countRecFrom self empty level) (recFrom self empty level) := by
  change Agrees (20 - level.val) (reportReconstructFrom self empty level)
    (reconstructFrom self empty level countRecLoop) (reconstructFrom self empty level recLoop)
  unfold reportReconstructFrom reconstructFrom
  repeat' first
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (v := 0) (reconstruct_agrees _ _ _ _ _) ?_ (by
        simp only [depth_value, Nat.add_zero]; omega)
    | dsimp only
    | split
    | intro _

theorem reportReconstructFrom_total (self : Tree) (empty : EmptyRoots) (level : Usize) :
    Total (reportReconstructFrom self empty level) := by
  unfold reportReconstructFrom reconstructFrom
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply reconstruct_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private def append {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (leaf_index : U64) (source_frontier : Frontier) (leaf : Digest) (empty : EmptyRoots)
    (carry : U64 → EmptyRoots → Frontier → Digest → Usize → M CarryState)
    (reconstruct : Tree → EmptyRoots → Usize → M Reconstructed) : M Appended := do
  let i ← aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY
  if leaf_index = i
  then
    pure (core.result.Result.Err
      aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError.TreeFull)
  else
    let (frontier, root, carry_level) ←
      carry
        leaf_index empty source_frontier leaf 0#usize
    let next_leaf_index ← lift (Std.U64.wrapping_add leaf_index 1#u64)
    if carry_level = aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    then
      let rhlv ←
        aspis_statement.pool_v1.root_history.root_history_location
          next_leaf_index
      pure (core.result.Result.Ok ({ next_leaf_index, root, frontier },
        { leaf_index, root_sequence := next_leaf_index, root, history := rhlv }))
    else
      let frontier1 ← Array.update frontier carry_level root
      let a := Array.repeat 8#usize aspis_core.field.M31.ZERO
      let r ←
        reconstruct
          { next_leaf_index, root := a, frontier := frontier1 } empty
          carry_level
      match r with
      | core.result.Result.Ok root1 =>
        let rhlv ←
          aspis_statement.pool_v1.root_history.root_history_location
            next_leaf_index
        pure (core.result.Result.Ok
          ({ next_leaf_index, root := root1, frontier := frontier1 },
          {
            leaf_index,
            root_sequence := next_leaf_index,
            root := root1,
            history := rhlv
          }))
      | core.result.Result.Err err => pure (core.result.Result.Err err)

def reportAppend (leafIndex : U64) (frontier : Frontier) (leaf : Digest) (empty : EmptyRoots) :
    Prefix Appended :=
  append leafIndex frontier leaf empty reportCarry reportReconstructFrom

theorem reportAppend_agrees (leafIndex : U64) (frontier : Frontier) (leaf : Digest) (empty : EmptyRoots) :
    Agrees 20 (reportAppend leafIndex frontier leaf empty)
      (C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1 leafIndex frontier leaf empty)
      (aspis_statement.pool_v1.incremental_merkle.append_one_core_v1 leafIndex frontier leaf empty) := by
  change Agrees 20 (reportAppend leafIndex frontier leaf empty)
    (append leafIndex frontier leaf empty countCarryLoop countRecFrom)
    (append leafIndex frontier leaf empty carryLoop recFrom)
  unfold reportAppend append
  apply agrees_lift_bind
  intro capacity
  split
  · apply agrees_pure
  · refine agrees_bind_remaining (fun value : CarryState => 20 - value.2.2.val) ?_ ?_ ?_
    · exact carry_agrees leafIndex empty frontier leaf 0#usize
    · intro start value last read
      exact carry_remaining leafIndex empty frontier leaf 0#usize (by decide) start value last read
    · rintro ⟨frontier, root, level⟩
      repeat' first
        | apply agrees_pure
        | apply agrees_lift_bind
        | refine agrees_bind (v := 0) (reportReconstructFrom_agrees _ _ _) ?_ (by omega)
        | dsimp only
        | split
        | intro _

theorem reportAppend_total (leafIndex : U64) (frontier : Frontier) (leaf : Digest) (empty : EmptyRoots) :
    Total (reportAppend leafIndex frontier leaf empty) := by
  unfold reportAppend append
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply carry_total
    | apply reportReconstructFrom_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

#print axioms reportAppend_agrees
#print axioms reportAppend_total

end AspisE2E.PortH.G1.MerkleAppendPrefix
