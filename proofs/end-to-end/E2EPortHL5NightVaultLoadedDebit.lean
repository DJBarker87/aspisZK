import E2EPortHL5NightVaultConservation

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- Use balance conservation on one loaded-account domain at all ten
matched child occurrences, together with the indexed readbacks. -/
theorem Outputs.freshVaultDebitOfLoadedSums (z : Outputs y)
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
    (loaded : Finset PK)
    (payerIn : n.payer ∈ loaded)
    (vaultIn : x.va.key ∈ loaded)
    (slots : ∀ (i : Nat) f, n.jobs[i]? = some f →
      let c := n.batch.framedCreate frames f
      AspisContracts.RuntimeCpi.unpassedAccountsAt18
        (rootChildren x.root) i f.ix (n.infos f) c ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
        (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
        (rootChildren x.root) i f.ix (n.infos f) (n.seeds f) 0#usize 1#usize c ∧
      f.key ∈ loaded ∧
      ((∑ key ∈ loaded, (c.post key).copied_lamports.val) =
        ∑ key ∈ loaded, (c.pre key).copied_lamports.val))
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
      (∑ key ∈ loaded, (c.post key).copied_lamports.val) =
        ∑ key ∈ loaded, (c.pre key).copied_lamports.val) :
    let funding := core.cmp.impls.OrdU64.max minimum 1#u64
    x.root.post x.va.key = vaultCopy n.pool funding ∧
    (x.root.post n.payer).copied_lamports.val + funding.val + cost n.jobs = n.budget.val := by
  refine z.freshVaultDebitOfReadbacks hr hv hs frames hmatch horder frame writes entry
    ?_ copyAt readback ?_
  · intro i f hi
    obtain ⟨slotFrame, copy, inDomain, sum⟩ := slots i f hi
    have member := List.mem_iff_getElem?.mpr ⟨i, hi⟩
    have p : f.payer ∈ loaded := by
      rw [(n.batch.same f member).2.2]
      exact payerIn
    exact ⟨slotFrame, copy, fun reached =>
      f.balance_of_loaded_sum loaded p inDomain reached slotFrame sum⟩
  · dsimp only
    intro reached
    exact fresh_vault_balance_of_loaded_sum loaded payerIn vaultIn
      (fresh_vault_separated y).1.symm reached unpassed conserve

#print axioms Outputs.freshVaultDebitOfLoadedSums

end AspisE2E.PortH.L5.Sat.Nine.Input
