import E2EPortHL5SatLog
/-! Nine unseeded creations with a common payer, master and lane funding amounts. -/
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

/-- Inputs for an all-create master and lane prefix. The budget can
include a reserve for later instructions. Rent amounts and instruction
payloads are supplied, independently of the opaque external builders. -/
structure Nine where
  sys : solana_pubkey.Pubkey
  pool : solana_pubkey.Pubkey
  payer : solana_pubkey.Pubkey
  diff : sys ≠ pool
  master : {k : solana_pubkey.Pubkey // payer ≠ k}
  lanes : List {k : solana_pubkey.Pubkey // payer ≠ k}
  eight : lanes.length = 8
  nodup : (master.val :: lanes.map Subtype.val).Nodup
  budget : U64
  masterRent : U64
  laneRent : U64
  hm : 0 < masterRent.val
  hl : 0 < laneRent.val
  enough : masterRent.val + 8 * laneRent.val ≤ budget.val
  masterBytes : alloc.vec.Vec U8
  laneBytes : alloc.vec.Vec U8
  infos : Fixture → Infos
  seeds : Fixture → Seeds

namespace Nine
variable (n : Nine)

def first : Fixture :=
  Fixture.master n.sys n.pool n.payer n.master.val n.masterRent n.masterBytes n.diff n.master.property n.hm

def lane (k : {k : solana_pubkey.Pubkey // n.payer ≠ k}) : Fixture :=
  ⟨n.sys, n.pool, n.payer, k.val, n.laneRent, 768#u64, n.laneBytes, n.diff, k.property, n.hl,
    by decide, by scalar_tac⟩

def jobs : List Fixture := n.first :: n.lanes.map n.lane

theorem cost_lanes (ks : List {k : solana_pubkey.Pubkey // n.payer ≠ k}) :
    cost (ks.map n.lane) = ks.length * n.laneRent.val := by
  induction ks with
  | nil => simp [cost]
  | cons k ks ih =>
    rw [List.map_cons, cost, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    rfl

theorem total : cost n.jobs = n.masterRent.val + 8 * n.laneRent.val := by
  rw [jobs, cost, cost_lanes, n.eight]; rfl

theorem size_list (ks : List {k : solana_pubkey.Pubkey // n.payer ≠ k}) :
    (ks.map n.lane).map Fixture.space = List.replicate ks.length 768#u64 := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [List.map_cons, List.map_cons, ih, List.length_cons, List.replicate_succ]; rfl

def batch : Batch where
  sys := n.sys
  pool := n.pool
  payer := n.payer
  budget := n.budget
  jobs := n.jobs
  infos := n.infos
  seeds := n.seeds
  same := by
    intro f hf
    rcases List.mem_cons.mp hf with he | he
    · subst f; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      exact ⟨rfl, rfl, rfl⟩
  distinct := by
    rw [jobs, List.map_cons, List.map_map]
    exact n.nodup
  enough := by rw [n.total]; exact n.enough

theorem shape :
    n.batch.jobs.length = 9 ∧
    n.batch.jobs.map Fixture.space = 384#u64 :: List.replicate 8 768#u64 := by
  change n.jobs.length = 9 ∧ n.jobs.map Fixture.space = _
  rw [jobs, List.length_cons, List.length_map, n.eight, List.map_cons, size_list, n.eight]
  exact ⟨rfl, rfl⟩

theorem funded :
    let st := n.batch.run n.batch.start n.jobs
    (st n.payer).copied_lamports.val + (n.masterRent.val + 8 * n.laneRent.val) = n.budget.val ∧
    (st n.master.val).copied_owner = n.pool ∧
    (st n.master.val).copied_data.deref.val = List.replicate 384 0#u8 ∧
    (st n.master.val).copied_lamports = n.masterRent ∧
    ∀ k ∈ n.lanes, (st k.val).copied_owner = n.pool ∧
      (st k.val).copied_data.deref.val = List.replicate 768 0#u8 ∧
      (st k.val).copied_lamports = n.laneRent := by
  have hp := n.batch.paid
  have hb := hp.balance
  have hs : (n.batch.start n.batch.payer).copied_lamports = n.batch.budget := by simp [Batch.start]
  rw [hs] at hb
  have hm := hp.fresh n.first (List.mem_cons_self ..)
  change n.batch.run n.batch.start n.jobs n.master.val = n.first.fresh at hm
  dsimp only
  rw [hm, ← n.total]
  refine ⟨hb, rfl, n.first.fresh_bytes, rfl, ?_⟩
  intro k hk
  have he := hp.fresh (n.lane k) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, hk, rfl⟩))
  change n.batch.run n.batch.start n.jobs k.val = (n.lane k).fresh at he
  rw [he]
  exact ⟨rfl, (n.lane k).fresh_bytes, rfl⟩

theorem witness {decode : List U8 → Option (U64 × solana_pubkey.Pubkey)}
    (h : n.batch.Checks decode) :
    n.batch.jobs.length = 9 ∧
    n.batch.jobs.map Fixture.space = 384#u64 :: List.replicate 8 768#u64 ∧
    CopyOwnerAndAccountFrame n.batch.signed ∧
    PoolCpiOwnerWriteRow n.pool idInvokePost n.batch.signed idInvokePost ∧
    LogRows n.pool n.sys idInvokePost n.batch.signed idInvokePost concreteWritePost n.batch.start
      (n.batch.entries n.jobs) ∧
    (∀ f ∈ n.jobs, CreateRec n.sys n.payer f.key f.space n.pool (f.recOA (n.infos f) (n.seeds f))) ∧
    (∀ a z, n.jobs = a ++ z →
      n.batch.Paid n.batch.start a ∧ n.batch.Ready (n.batch.run n.batch.start a) z ∧
      (n.batch.run n.batch.start a n.payer).copied_lamports.val + cost a = n.budget.val) ∧
    n.batch.Paid n.batch.start n.jobs :=
  ⟨n.shape.1, n.shape.2, n.batch.copy_frame, n.batch.owner, h.all_rows, fun _ hf => h.source hf,
    n.batch.funded_prefix, n.batch.paid⟩

#print axioms funded
#print axioms witness
end Nine
end AspisE2E.PortH.L5.Sat
