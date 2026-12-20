import E2EPortHL5SatFull
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable
open AspisRefine.State.Log5 AspisRefine.State.Fold8 AspisRefine.State.Runtime6
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open AspisE2E.LeafProvenance AspisE2E.LeafTreeCore AspisE2E.CheckpointRoots
open AspisRefine.State.MarkerFold33
namespace Nine.Input
variable {n : Nine} {x : Input n} {data : Slice U8} (y : x.Images data)

structure Outputs where
  im : Fin 8 → Array U8 768#usize
  imageAt : ∀ i, Slice.index_usize y.lanes.deref (laneId i) = .ok (im i)
  zero : pair_forest.require_initialize_accounts_zeroed_v1 n.pool x.accounts n.created x.rent =
    .ok (.Ok ())
  fit : pair_forest.initialize_writes_fit_v1 x.accounts n.created y.master y.lanes.deref =
    .ok (.Ok true)
  wm : account_write.write_account_data_v1 x.ma 0#usize 384#usize y.master.to_slice = .ok (.Ok ())
  wl : ∀ i, account_write.write_account_data_v1 (x.la i) 0#usize 768#usize (im i).to_slice = .ok (.Ok ())

namespace Outputs
variable {y} (z : Outputs y)
def master : FullImage := ⟨x.ma, 384#usize, y.master, z.wm⟩
def lane (i : Fin 8) : FullImage := ⟨x.la i, 768#usize, z.im i, z.wl i⟩
def images : List FullImage :=
  [z.master,z.lane 0,z.lane 1,z.lane 2,z.lane 3,z.lane 4,z.lane 5,z.lane 6,z.lane 7]
def log : List (Entry RS) := n.batch.entries n.jobs ++ z.images.map FullImage.record
def post := fold idInvokePost n.batch.signed idInvokePost concreteWritePost x.root.pre z.log

theorem targets : z.images.map FullImage.key = n.jobs.map Fixture.key := by
  rw [jobs_eq]
  simp only [images, List.map_cons, List.map_nil, FullImage.key, master, lane,
    x.masterInput.key, fun i => (x.laneInput i).key]

theorem fitAll : ∀ j ∈ z.images, j.Fits (n.batch.run x.root.pre n.jobs) := by
  have hf := x.ready.paid.fresh
  have hm : z.master.Fits (n.batch.run x.root.pre n.jobs) := by
    change (n.batch.run x.root.pre n.jobs x.ma.key).copied_data.deref.val.length = 384
    rw [x.masterInput.key, hf _ (List.mem_cons_self ..), Fixture.fresh_bytes, List.length_replicate]
    rfl
  have hl (i : Fin 8) : (z.lane i).Fits (n.batch.run x.root.pre n.jobs) := by
    change (n.batch.run x.root.pre n.jobs (x.la i).key).copied_data.deref.val.length = 768
    rw [(x.laneInput i).key, hf _ (n.atLane_mem i), Fixture.fresh_bytes, List.length_replicate]
    rfl
  simp only [images, List.forall_mem_cons, hm, hl, true_and]
  simp

theorem computed :
    (∀ j ∈ z.images, j.Complete (n.batch.run x.root.pre n.jobs) z.post) ∧
    (z.post n.payer).copied_lamports.val + cost n.jobs = n.budget.val ∧
    (∀ k, k ≠ n.payer → k ∉ n.jobs.map Fixture.key → z.post k = x.root.pre k) := by
  have hd : (z.images.map FullImage.key).Nodup := by rw [z.targets]; exact x.ready.distinct
  obtain ⟨ha,hf⟩ := FullImage.applied n.batch.signed z.images _ hd z.fitAll
  rw [z.targets] at hf
  have hn : n.payer ∉ n.jobs.map Fixture.key := by
    intro h
    obtain ⟨f,hm,he⟩ := List.mem_map.mp h
    exact f.apart ((n.batch.same f hm).2.2.trans he.symm)
  unfold post log
  rw [fold_append]
  refine ⟨ha, ?_, fun k hk h => (hf k h).trans (x.ready.paid.frame k hk h)⟩
  change (FullImage.run n.batch.signed (n.batch.run x.root.pre n.jobs) z.images n.payer).copied_lamports.val +
    cost n.jobs = _
  rw [hf _ hn, ← x.budget]
  exact x.ready.paid.balance

theorem forward (p : x.Addresses) :
    initializeTrace solana n.pool x.accounts data x.rent () [] = .ok ((.Ok (), ()), z.log) ∧
    LogRows n.pool n.sys idInvokePost n.batch.signed idInvokePost concreteWritePost x.root.pre z.log ∧
    InitializeCreatedCopyFaithful n.pool idInvokePost n.batch.signed idInvokePost concreteWritePost
      x.accounts data x.rent () () z.log x.root.pre := by
  have h : initializeTrace solana n.pool x.accounts data x.rent () [] = .ok ((.Ok (), ()), z.log) :=
    x.handler p y z.zero (x.writes y z.fit z.wm z.im z.imageAt z.wl _)
  exact ⟨h, x.realized y.native (x.planner p) h⟩

#print axioms computed
#print axioms forward
end Outputs
end Nine.Input
end AspisE2E.PortH.L5.Sat
