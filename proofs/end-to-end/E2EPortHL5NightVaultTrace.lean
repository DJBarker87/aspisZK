import E2EPortHL5NightVaultPlan
import E2EPortHL5NightVaultJoin
import E2EPortHL5SatPost

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisRefine.State.Log5 AspisRefine.State.Fold8 AspisRefine.State.Runtime6

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {n : Nine} (x : Input n)

def freshVaultRecord (bump : U8) (bytes : alloc.vec.Vec U8) (minimum : U64) : CallRecord RS :=
  .invoke_signed_copy_owner_and_account_v1 () () (n.batch.vaultIx x.va.key bytes)
    (accountArgs x.pa x.va x.sy) (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize
    (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64)))

def freshVaultEntries (bump : U8) (bytes : alloc.vec.Vec U8) (minimum : U64) : List (Entry RS) :=
  n.batch.entries n.jobs ++ [.pool (x.freshVaultRecord bump bytes minimum)]

variable {x} {data : Slice U8} {y : x.Images data}

def Outputs.freshVaultLog (z : Outputs y) (bump : U8) (bytes : alloc.vec.Vec U8)
    (minimum : U64) : List (Entry RS) :=
  x.freshVaultEntries bump bytes minimum ++ z.images.map FullImage.record

private theorem finish_step {R A : Type} (a : A) (s : List (Entry R)) :
    (liftM (ok a) : Trace R A) s = .ok (a, s) := by
  change plain (ok a) s = _
  simp only [plain, bind_ok]

private theorem step {R A B : Type} (a : A) (f : A → Trace R B) (s : List (Entry R)) :
    (do let b ← liftM (ok a); f b) s = f a s := by
  change (do let (c, u) ← plain (ok a) s; f c u) = _
  simp only [plain, bind_tc_eq, bind_ok]

private theorem run_step {R A B : Type} (m : Trace R A) (f : A → Trace R B) (s t : List (Entry R))
    (a : A) (hm : m s = .ok (a, t)) :
    (do let b ← m; f b) s = f a t := by
  change (do let (c, u) ← m s; f c u) = _
  simp only [hm, bind_tc_eq, bind_ok]

/-- The translated handler produces ten signed creation records followed by
the master and lane writes. Its creation helper returns the original nine
copies for the zero checks and writes. -/
theorem Outputs.freshVaultTrace (z : Outputs y)
    {bump : U8} {minimum : U64} {bytes : alloc.vec.Vec U8}
    (planner : pair_forest.plan_native_initialize_accounts_v1 n.pool x.accounts x.rent =
      .ok (.Ok x.freshVaultPlan))
    (addr : vault.pool_v1_native_vault_address n.pool x.plan.expected_master = .ok (x.va.key, bump))
    (flags : PdaFlags x.va) (owner : x.va.owner = n.sys)
    (emptyData : solana_account_info.AccountInfo.data_is_empty x.va = .ok true)
    (zero : solana_account_info.AccountInfo.impl.lamports x.va = .ok 0#u64)
    (clones : Clones x.va)
    (rent : solana_rent.Rent.minimum_balance x.rent 0#usize = .ok minimum)
    (build : solana_system_interface.instruction.create_account x.pa.key x.va.key
      (core.cmp.impls.OrdU64.max minimum 1#u64) 0#u64 n.pool =
      .ok (n.batch.vaultIx x.va.key bytes))
    (readback : account_write.invoke_signed_copy_owner_and_account_v1
       (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
       (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize =
         .ok (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64)))) :
    initializeTrace solana n.pool x.accounts data x.rent () [] =
      .ok ((.Ok (), ()), z.freshVaultLog bump bytes minimum) := by
  have haccounts := x.accounts_with_fresh_vault (fresh_vault_call x.paFlags addr
    flags.writable flags.signer flags.executable owner emptyData zero x.refRead x.rentRead rent
    (clones_of_success x.clone x.paClone) clones (clones_of_success x.clone x.syClone)
    build readback)
  have hcreate :
      create_native_initialize_accounts_v1Trace solana n.pool x.accounts x.freshVaultPlan
        x.rent () [] = .ok ((.Ok n.created, ()), x.freshVaultEntries bump bytes minimum) := by
    unfold create_native_initialize_accounts_v1Trace collect
    rw [haccounts, bind_ok]
    change Result.ok ((core.result.Result.Ok n.created, ()),
      (n.batch.calls n.jobs ++ [x.freshVaultRecord bump bytes minimum]).map Entry.pool) =
        Result.ok ((core.result.Result.Ok n.created, ()), x.freshVaultEntries bump bytes minimum)
    simp only [freshVaultEntries, Batch.entries, List.map_append, List.map_cons, List.map_nil]
  have hc : pair_forest.require_exact_account_count x.accounts
      pair_forest.POOL_V1_PAIR_FOREST_NATIVE_INITIALIZE_ACCOUNT_COUNT = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count, y.count]
  have hw : initializeWrites x.accounts n.created y.master y.lanes.deref
      (x.freshVaultEntries bump bytes minimum) =
      .ok (.Ok (), z.freshVaultLog bump bytes minimum) :=
    x.writes y z.fit z.wm z.im z.imageAt z.wl _
  have master : x.freshVaultPlan.expected_master = x.plan.expected_master := rfl
  have bumpMaster : x.freshVaultPlan.master_bump = x.plan.master_bump := rfl
  have bumpLanes : x.freshVaultPlan.lane_bumps = x.plan.lane_bumps := rfl
  simp only [initializeTrace, y.native, step, ↓reduceIte, y.decode,
    core.result.Result.Insts.CoreOpsTry.branch, nativeInitializeTrace, hc, y.unique,
    x.paAt, x.syAt, x.payer_check, planner, master, bumpMaster, bumpLanes, y.buildMaster, y.buildLanes]
  rw [run_step _ _ _ _ _ hcreate]
  simp only [z.zero, step]
  rw [run_step _ _ _ _ _ hw]
  apply finish_step

#print axioms Outputs.freshVaultTrace

end AspisE2E.PortH.L5.Sat.Nine.Input
