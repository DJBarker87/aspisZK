import E2EHarvestInitRefresh
import E2EHarvestProducerReadback
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31 AspisRefine.BorrowFix6Corrected AspisRefine.State.Fold8
open AspisE2E.ForestBase AspisE2E.LeafTreeCore AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.Assembly.DS.PortS AspisE2E.PortH


open AspisRefine.Pool.VaultConfig



open Night.VmRefresh

/-- Observation of a completed wrapper at a reached creation or assign call.
The wrapper reads the second AccountInfo after both update loops. The
correspondence of these views and loaded accounts to execution is explicit. -/
def ObservedInitRefresh (key : solana_pubkey.Pubkey) (record : CallRecord RS)
    (post : PhysicalAccountState) : Prop :=
  match record with
  | .invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds oi ai _ =>
    ∃ (count : Nat) (keys : Fin count → solana_pubkey.Pubkey)
      (features : Features) (caller : List (Fin count)) (metadata : List Handles)
      (payer target system : InfoView count) (initial : Memory count)
      (create : Bool) (pass : List (Translation count))
      (pa dest sys : solana_account_info.AccountInfo) (owner : solana_pubkey.Pubkey),
      infos.val = [pa, dest, sys] ∧ keys payer.index = pa.key ∧
      keys target.index = dest.key ∧ dest.key = key ∧ keys system.index = sys.key ∧
      pa.key ≠ dest.key ∧
      (if create then ∃ amount space newOwner,
        solana_system_interface.instruction.create_account pa.key dest.key amount space newOwner = .ok ix
       else ∃ newOwner, solana_system_interface.instruction.assign dest.key newOwner = .ok ix) ∧
      translatedPass features caller metadata [payer, target, system]
        (initWritable create payer target) = some pass ∧
      let loaded := fun i => post (keys i)
      account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ai =
        .ok (.Ok (owner, (runPass loaded initial (pass.map Translation.update)).copy loaded target.handles))
  | _ => False

theorem produced_copy_eq_post {key : solana_pubkey.Pubkey} {record : CallRecord RS}
    {post : PhysicalAccountState} {copy : account_write.AccountCopyV1}
    (source : InitCopyRecord key copy record) (seen : ObservedInitRefresh key record post) :
    copy = post key := by
  obtain ⟨b, a, ix, infos, seeds, own, rfl, raw, _⟩ := source
  obtain ⟨count, keys, features, caller, metadata, payer, target, system, initial, create, pass,
    pa, dest, sys, owner, _, hp, ht, keyEq, _, diff, _, ok, wrapper⟩ := seen
  have apart : payer.index ≠ target.index := fun eq =>
    diff (hp.symm.trans ((congrArg keys eq).trans ht))
  have same := (Prod.mk.inj (core.result.Result.Ok.inj
    (Result.ok_injective (raw.symm.trans wrapper)))).2
  rw [same, read_init_target _ initial apart create ok]
  exact congrArg post (ht.trans keyEq)

theorem readback_of_observed_refresh
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    (st : PhysicalAccountState) (log : List (Entry Unit))
    (observed : ∀ earlier record later key copy,
      log = (earlier : List (CallRecord RS)).map Entry.pool ++ Entry.pool record :: later →
      InitCopyRecord key copy record →
      let before := fold rows.unsigned rows.signed rows.verifier rows.writePost st (earlier.map Entry.pool)
      ObservedInitRefresh key record (poolEffect rows.unsigned rows.signed before record)) :
    ProducerReadback rows st log := by
  intro earlier record later key copy split source
  have same := produced_copy_eq_post source (observed earlier record later key copy split source)
  rw [same]
  exact ⟨rfl, rfl⟩

#print axioms produced_copy_eq_post
#print axioms readback_of_observed_refresh
end AspisE2E.PortH.L5
