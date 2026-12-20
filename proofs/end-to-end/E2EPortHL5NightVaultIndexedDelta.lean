import E2EPortHL5NightLamportDelta
import E2EPortHL5NightVaultLoadedDebit

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- Interpret the physical balance map in loaded transaction-index order. -/
def indexedBalances {count : Nat} (keys : Fin count ↪ PK) (state : PhysicalAccountState) :
    Fin count → Nat :=
  fun i => (state (keys i)).copied_lamports.val

/-- The same distinct loaded keys project both snapshots of a child. The
zero-counter checks give exactly the sum used by the ten-readback proof. -/
theorem indexed_balance_conservation {count : Nat} (keys : Fin count ↪ PK)
    (child : Execution21)
    (updates : LamportWrites Finset.univ
      (indexedBalances keys child.pre) 0 (indexedBalances keys child.post) 0) :
    let loaded := Finset.univ.map keys
    (∑ key ∈ loaded, (child.post key).copied_lamports.val) =
      ∑ key ∈ loaded, (child.pre key).copied_lamports.val := by
  simpa only [Finset.sum_map, indexedBalances] using updates.conservation

/-- Use successful zero-delta push and pop checks on indexed balances of the
ten observed children, together with their indexed readbacks. -/
theorem Outputs.freshVaultDebitOfIndexedDeltas (z : Outputs y)
    {atom invoke} {ix accounts signers before after success body}
    (hr : x.root = .call ix accounts signers before after success body)
    (hv : x.root.Valid atom invoke) (hs : x.root.RootSuccess)
    (frames : InvokeRecord RS → FrameData) {bump : U8} {bytes : alloc.vec.Vec U8}
    {minimum : U64}
    (hmatch : rootChildren x.root =
      (invokes (z.freshVaultLog bump bytes minimum)).map (frameInvoke frames))
    {suffix : List Execution21}
    (horder : directSteps body = directCalls22 body ++ suffix)
    {w : WriteDataPostState} (frame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (writes : List.Forall₂ (FullImage.Writes w) z.images suffix)
    (entry : x.root.pre x.va.key = empty n.sys)
    {count : Nat} (keys : Fin count ↪ PK)
    (payerIn : n.payer ∈ Finset.univ.map keys)
    (vaultIn : x.va.key ∈ Finset.univ.map keys)
    (slots : ∀ (i : Nat) f, n.jobs[i]? = some f →
      let c := n.batch.framedCreate frames f
      AspisContracts.RuntimeCpi.unpassedAccountsAt18
        (rootChildren x.root) i f.ix (n.infos f) c ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
        (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
        (rootChildren x.root) i f.ix (n.infos f) (n.seeds f) 0#usize 1#usize c ∧
      f.key ∈ Finset.univ.map keys ∧
      LamportWrites Finset.univ (indexedBalances keys c.pre) 0 (indexedBalances keys c.post) 0)
    (copyAt : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
      (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
      (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize
      (freshVaultChild (x := x) frames bump bytes minimum))
    (readback : account_write.invoke_signed_copy_owner_and_account_v1
      (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize =
      .ok (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64))))
    (unpassed : AspisContracts.RuntimeCpi.unpassedAccountsAt18
      (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) (freshVaultChild (x := x) frames bump bytes minimum))
    (conserve :
      let c := freshVaultChild (x := x) frames bump bytes minimum
      LamportWrites Finset.univ (indexedBalances keys c.pre) 0 (indexedBalances keys c.post) 0) :
    let funding := core.cmp.impls.OrdU64.max minimum 1#u64
    x.root.post x.va.key = vaultCopy n.pool funding ∧
    (x.root.post n.payer).copied_lamports.val + funding.val + cost n.jobs = n.budget.val := by
  refine z.freshVaultDebitOfLoadedSums hr hv hs frames hmatch horder frame writes entry
    (Finset.univ.map keys) payerIn vaultIn ?_ copyAt readback unpassed
    (indexed_balance_conservation keys _ conserve)
  intro i f hi
  obtain ⟨slotFrame, copy, inDomain, updates⟩ := slots i f hi
  exact ⟨slotFrame, copy, inDomain, indexed_balance_conservation keys _ updates⟩

#print axioms indexed_balance_conservation
#print axioms Outputs.freshVaultDebitOfIndexedDeltas

end AspisE2E.PortH.L5.Sat.Nine.Input
