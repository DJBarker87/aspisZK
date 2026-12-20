import E2EPortHG1MorningCheckpointPlan

/-! Retained charges for the two bounded AS8D Merkle loops. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.MerklePrefix

open Aeneas Aeneas.Std Aeneas.Std.Result ControlFlow AspisX2
open AspisE2E.PoolCostF AspisE2E.PortH.G1.CheckpointPrefix.Retained

/-- Recur only after a source continuation whose measure decreases. The
other outcomes keep the count obtained by that step. -/
def reportLoop {α β : Type} (body : α → Prefix (ControlFlow α β))
    (remaining : α → Nat) (x : α) (start : Nat) : Option (Result β × Nat) :=
  (body x start).bind fun (answer, last) =>
    match answer.match with
    | .ok (.cont next) =>
      if remaining next < remaining x then reportLoop body remaining next last else none
    | .ok (.done value) => some (.ok value, last)
    | .vis (.fail err) _ => some (.fail err, last)
    | .div => some (.div, last)
termination_by remaining x

/-- Preserve the actual loop outcomes and bound the retained count even when
a body diverges. The zero-measure body has no charge. -/
theorem reportLoop_spec {α β : Type}
    (body : α → Prefix (ControlFlow α β)) (counted : α → CR (ControlFlow α β))
    (source : α → Result (ControlFlow α β)) (remaining : α → Nat) (valid : α → Prop)
    (total : ∀ x, Total (body x))
    (same : ∀ x, valid x → Agrees (min 1 (remaining x)) (body x) (counted x) (source x))
    (advance : ∀ x next, valid x → source x = .ok (.cont next) → valid next ∧ remaining next < remaining x) :
    ∀ x, valid x → ∀ start, ∃ report, reportLoop body remaining x start = some report ∧
      Aeneas.Std.loop source x = report.1 ∧ loopC counted x start = outc report.1 report.2 ∧
      report.2 ≤ start + remaining x := by
  intro x
  induction x using (measure remaining).wf.induction with
  | h x ih =>
    intro hx start
    obtain ⟨⟨answer, last⟩, entry⟩ := total x start
    obtain ⟨original, localMatch, localCost⟩ := same x hx start (answer, last) entry
    change source x = answer at original
    change counted x start = outc answer last at localMatch
    rw [← original] at localMatch
    obtain ⟨step, done, fail, div⟩ := loopC_step counted source x start last localMatch
    change last ≤ start + min 1 (remaining x) at localCost
    have stopCost : last ≤ start + remaining x := by omega
    rcases result_trichotomy answer with ⟨value, rfl⟩ | ⟨error, rfl⟩ | rfl
    · cases value with
      | cont next =>
        obtain ⟨hNext, decreases⟩ := advance x next hx original
        obtain ⟨report, ran, agrees, mirrored, bound⟩ := ih next decreases hNext last
        obtain ⟨stepCounted, stepSource⟩ := step next original
        refine ⟨report, ?_, stepSource.trans agrees, stepCounted.trans mirrored, by omega⟩
        rw [reportLoop, entry, Option.bind_some]
        change (if remaining next < remaining x then reportLoop body remaining next last else none) = some report
        rw [if_pos decreases, ran]
      | done value =>
        obtain ⟨stepCounted, stepSource⟩ := done value original
        refine ⟨(.ok value, last), ?_, stepSource, stepCounted, stopCost⟩
        rw [reportLoop, entry, Option.bind_some]
        rfl
    · obtain ⟨stepCounted, stepSource⟩ := fail error original
      refine ⟨(.fail error, last), ?_, stepSource, stepCounted, stopCost⟩
      rw [reportLoop, entry, Option.bind_some]
      rfl
    · obtain ⟨stepCounted, stepSource⟩ := div original
      refine ⟨(.div, last), ?_, stepSource, ?_, stopCost⟩
      · rw [reportLoop, entry, Option.bind_some]
        rfl
      · rw [stepCounted, outc_div]

open AspisE2E.PortH.G1.CheckpointPlan (reportParent parent_agrees parent_total)

private abbrev Digest := Array aspis_core.field.M31 8#usize
private abbrev Frontier := Array Digest 20#usize
private abbrev EmptyRoots := Array Digest 21#usize
private abbrev RangeState := core.ops.range.Range Usize × Digest
private abbrev CarryState := Frontier × Digest × Usize

private def reconstructBody {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (i : U64) (a : Frontier) (empty : EmptyRoots)
    (iter : core.ops.range.Range Usize) (node : Digest)
    (parent : Digest → Digest → M Digest) : M (ControlFlow RangeState Digest) := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => pure (done node)
  | some level =>
    let i1 ← lift (UScalar.cast .U32 level)
    let i2 ← lift (Std.U64.wrapping_shr i i1)
    let i3 ← lift (i2 &&& 1#u64)
    if i3 = 0#u64
    then
      let a1 ← Array.index_usize empty level
      let node1 ← parent node a1
      pure (cont (iter1, node1))
    else
      let a1 ← Array.index_usize a level
      let node1 ← parent a1 node
      pure (cont (iter1, node1))

private def carryBody {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (leaf_index : U64) (empty : EmptyRoots)
    (frontier : Frontier) (carry : Digest) (carry_level : Usize)
    (parent : Digest → Digest → M Digest) : M (ControlFlow CarryState CarryState) := do
  if carry_level < aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  then
    let i ← lift (UScalar.cast .U32 carry_level)
    let i1 ← lift (Std.U64.wrapping_shr leaf_index i)
    let i2 ← lift (i1 &&& 1#u64)
    if i2 = 1#u64
    then
      let a ← Array.index_usize frontier carry_level
      let carry1 ← parent a carry
      let a1 ← Array.index_usize empty carry_level
      let a2 ← Array.update frontier carry_level a1
      let carry_level1 ← lift (Std.Usize.wrapping_add carry_level 1#usize)
      pure (cont (a2, carry1, carry_level1))
    else pure (done (frontier, carry, carry_level))
  else pure (done (frontier, carry, carry_level))

private theorem reconstruct_body_one (leafIndex : U64) (frontier : Frontier) (empty : EmptyRoots)
    (iter : core.ops.range.Range Usize) (node : Digest) :
    Agrees 1 (reconstructBody leafIndex frontier empty iter node reportParent)
      (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
        leafIndex frontier empty iter node)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
        leafIndex frontier empty iter node) := by
  change Agrees 1 (reconstructBody leafIndex frontier empty iter node reportParent)
    (reconstructBody leafIndex frontier empty iter node C.aspis_statement.pool_v1.format.pool_v1_tree_parent)
    (reconstructBody leafIndex frontier empty iter node aspis_statement.pool_v1.format.pool_v1_tree_parent)
  unfold reconstructBody
  repeat' first
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 1) (v := 0) (parent_agrees _ _) ?_ (by omega)
    | dsimp only
    | split
    | intro _

private theorem carry_body_one (leafIndex : U64) (empty : EmptyRoots)
    (frontier : Frontier) (carry : Digest) (level : Usize) :
    Agrees 1 (carryBody leafIndex empty frontier carry level reportParent)
      (C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leafIndex empty frontier carry level)
      (aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leafIndex empty frontier carry level) := by
  change Agrees 1 (carryBody leafIndex empty frontier carry level reportParent)
    (carryBody leafIndex empty frontier carry level C.aspis_statement.pool_v1.format.pool_v1_tree_parent)
    (carryBody leafIndex empty frontier carry level aspis_statement.pool_v1.format.pool_v1_tree_parent)
  unfold carryBody
  repeat' first
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 1) (v := 0) (parent_agrees _ _) ?_ (by omega)
    | dsimp only
    | split
    | intro _

private theorem reconstruct_body_total (leafIndex : U64) (frontier : Frontier) (empty : EmptyRoots)
    (iter : core.ops.range.Range Usize) (node : Digest) :
    Total (reconstructBody leafIndex frontier empty iter node reportParent) := by
  unfold reconstructBody
  repeat' first
    | apply total_pure
    | apply total_lift
    | apply parent_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private theorem carry_body_total (leafIndex : U64) (empty : EmptyRoots)
    (frontier : Frontier) (carry : Digest) (level : Usize) :
    Total (carryBody leafIndex empty frontier carry level reportParent) := by
  unfold carryBody
  repeat' first
    | apply total_pure
    | apply total_lift
    | apply parent_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private def reconstructRemaining (p : RangeState) : Nat := p.1.«end».val - p.1.start.val

private def carryRemaining (p : CarryState) : Nat := 20 - p.2.2.val

private theorem agrees_zero_of_done {α β : Type} {reporter : Prefix (ControlFlow α β)}
    {counted : CR (ControlFlow α β)} {original : Result (ControlFlow α β)} {value : β}
    (one : Agrees 1 reporter counted original) (stopped : original = .ok (.done value))
    (free : ∀ start last, counted start = .ok (.ok (.done value), last) → last ≤ start) :
    Agrees 0 reporter counted original := by
  intro start report recorded
  obtain ⟨source, count, _⟩ := one start report recorded
  have found : report.1 = .ok (.done value) := source.symm.trans stopped
  have none : report.2 ≤ start := free start report.2 (by simpa only [found, outc_ok] using count)
  exact ⟨source, count, by omega⟩

private theorem reconstruct_body_bound (leafIndex : U64) (frontier : Frontier) (empty : EmptyRoots)
    (p : RangeState) :
    Agrees (min 1 (reconstructRemaining p))
      (reconstructBody leafIndex frontier empty p.1 p.2 reportParent)
      (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
        leafIndex frontier empty p.1 p.2)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
        leafIndex frontier empty p.1 p.2) := by
  have one := reconstruct_body_one leafIndex frontier empty p.1 p.2
  by_cases positive : p.1.start.val < p.1.«end».val
  · rwa [show min 1 (reconstructRemaining p) = 1 by unfold reconstructRemaining; omega]
  · rw [show min 1 (reconstructRemaining p) = 0 by unfold reconstructRemaining; omega]
    apply agrees_zero_of_done one (rec_body_zero leafIndex frontier empty p.1 p.2 positive)
    intro start last run
    exact (rec_body_exit leafIndex frontier empty p.1 p.2 start _ last run).1 p.2 rfl

private theorem carry_body_bound (leafIndex : U64) (empty : EmptyRoots) (p : CarryState) :
    Agrees (min 1 (carryRemaining p))
      (carryBody leafIndex empty p.1 p.2.1 p.2.2 reportParent)
      (C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leafIndex empty p.1 p.2.1 p.2.2)
      (aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leafIndex empty p.1 p.2.1 p.2.2) := by
  have one := carry_body_one leafIndex empty p.1 p.2.1 p.2.2
  by_cases positive : p.2.2.val < 20
  · rwa [show min 1 (carryRemaining p) = 1 by unfold carryRemaining; omega]
  · rw [show min 1 (carryRemaining p) = 0 by unfold carryRemaining; omega]
    apply agrees_zero_of_done one (app_body_ge leafIndex empty p.1 p.2.1 p.2.2 (by omega))
    intro start last run
    exact (app_body_exit leafIndex empty p.1 p.2.1 p.2.2 start _ last run).1 _ rfl

def reportReconstruct (leafIndex : U64) (frontier : Frontier) (empty : EmptyRoots)
    (iter : core.ops.range.Range Usize) (node : Digest) : Prefix Digest :=
  reportLoop (fun p => reconstructBody leafIndex frontier empty p.1 p.2 reportParent)
    reconstructRemaining (iter, node)

theorem reportReconstruct_exact (leafIndex : U64) (frontier : Frontier) (empty : EmptyRoots)
    (iter : core.ops.range.Range Usize) (node : Digest) (start : Nat) :
    ∃ report, reportReconstruct leafIndex frontier empty iter node start = some report ∧
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
        iter leafIndex frontier empty node = report.1 ∧
      C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
        iter leafIndex frontier empty node start = outc report.1 report.2 ∧
      report.2 ≤ start + (iter.«end».val - iter.start.val) := by
  refine reportLoop_spec
    (fun p : RangeState => reconstructBody leafIndex frontier empty p.1 p.2 reportParent)
    (fun p => C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
      leafIndex frontier empty p.1 p.2)
    (fun p => aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
      leafIndex frontier empty p.1 p.2)
    reconstructRemaining (fun _ => True) (fun p => reconstruct_body_total leafIndex frontier empty p.1 p.2)
    (fun p _ => reconstruct_body_bound leafIndex frontier empty p) ?_ (iter, node) trivial start
  intro p next _ returned
  refine ⟨trivial, ?_⟩
  obtain ⟨valid, inc, endpoint⟩ := AspisE2E.PoolCostF.rec_body_dec leafIndex frontier empty p.1 p.2 next.1 next.2 returned
  unfold reconstructRemaining
  rw [endpoint, inc]
  omega

def reportCarry (leafIndex : U64) (empty : EmptyRoots) (frontier : Frontier)
    (carry : Digest) (level : Usize) : Prefix CarryState :=
  reportLoop (fun p => carryBody leafIndex empty p.1 p.2.1 p.2.2 reportParent)
    carryRemaining (frontier, carry, level)

theorem reportCarry_exact (leafIndex : U64) (empty : EmptyRoots) (frontier : Frontier)
    (carry : Digest) (level : Usize) (start : Nat) :
    ∃ report, reportCarry leafIndex empty frontier carry level start = some report ∧
      aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop
        leafIndex empty frontier carry level = report.1 ∧
      C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop
        leafIndex empty frontier carry level start = outc report.1 report.2 ∧
      report.2 ≤ start + (20 - level.val) := by
  refine reportLoop_spec
    (fun p : CarryState => carryBody leafIndex empty p.1 p.2.1 p.2.2 reportParent)
    (fun p => C.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leafIndex empty p.1 p.2.1 p.2.2)
    (fun p => aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leafIndex empty p.1 p.2.1 p.2.2)
    carryRemaining (fun _ => True) (fun p => carry_body_total leafIndex empty p.1 p.2.1 p.2.2)
    (fun p _ => carry_body_bound leafIndex empty p) ?_ (frontier, carry, level) trivial start
  intro p next _ returned
  refine ⟨trivial, ?_⟩
  obtain ⟨ltDepth, inc⟩ := (AspisE2E.PoolCostF.app_body_real leafIndex empty p.1 p.2.1 p.2.2 _ returned).1 next rfl
  unfold carryRemaining
  omega

#print axioms reportReconstruct_exact
#print axioms reportCarry_exact

end AspisE2E.PortH.G1.MerklePrefix
