import E2EPortHL5NightVaultSplice

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input
open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31 AspisE2E.PortH.G3 AspisE2E.PortH.M1

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- The exact readback reaches the initializer root post-state. The
transaction need only contain this root. Its other instructions can be
classified separately, starting at this physical state. -/
theorem Outputs.freshVaultRootReadback (z : Outputs y)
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
    (copyAt : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
      (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
      (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize
      (freshVaultChild (x := x) frames bump bytes minimum))
    (readback : account_write.invoke_signed_copy_owner_and_account_v1
      (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize =
      .ok (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64)))) :
    x.root.post x.va.key = vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64) := by
  obtain ⟨reached, _⟩ := z.freshVaultReached hr hv frames hmatch ⟨suffix, horder⟩
  have index : Slice.index_usize (accountArgs x.pa x.va x.sy) 1#usize = .ok x.va := by
    simp [accountArgs, Slice.index_usize, Array.to_slice, Array.make]
  have copy := copyAt reached _ _ _ readback index
  have suffixThread := z.freshVaultSuffix hr hv hs frames hmatch horder
  exact (FullImage.write_thread_frame frame writes suffixThread x.va.key
    (z.targets ▸ (fresh_vault_separated y).2)).trans copy

#print axioms Outputs.freshVaultRootReadback

end AspisE2E.PortH.L5.Sat.Nine.Input
