import E2EPortHL5NightVaultEffectLink
import E2EPortHL5NightVaultCommit
import contracts.RuntimeCpi_unpassedAccountsAt18

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat
open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1 AspisRefine.NativeSol
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

namespace FullImage

/-- Pair a physical direct atom with its source image write. -/
def Writes (w : WriteDataPostState) (im : FullImage) : Execution21 → Prop
  | .atom before after => after = w im.acc 0#usize im.dim im.bytes.to_slice before
  | _ => False

theorem write_thread_frame {w : WriteDataPostState}
    (frame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    {images : List FullImage} {steps : List Execution21} {before after : PhysicalAccountState}
    (matched : List.Forall₂ (Writes w) images steps)
    (thread : Thread21 steps before after) (key : PK)
    (outside : key ∉ images.map FullImage.key) : after key = before key := by
  induction matched generalizing before with
  | nil =>
    cases thread
    rfl
  | cons head tail ih =>
    rename_i im e images steps
    cases thread with
    | cons _ _ _ _ hp ht =>
      have different : im.key ≠ key := fun eq => outside (List.mem_cons.mpr (.inl eq.symm))
      have rest := ih ht (fun h => outside (List.mem_cons_of_mem _ h))
      cases e with
      | atom b a =>
        change a = w im.acc 0#usize im.dim im.bytes.to_slice b at head
        change b = before at hp
        change after key = a key at rest
        rw [rest, head, hp]
        exact frame _ _ _ _ _ _ different
      | call => exact False.elim head
      | seq => exact False.elim head

end FullImage

namespace Nine.Input
variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- On this exact instruction every addressed key is writable, so the
adopted unpassed-account row gives the physical child frame needed for
comparison to the shared signed interpretation. -/
theorem fresh_vault_child_frame
    (calls : List Execution21) (frames : InvokeRecord RS → FrameData)
    (bump : U8) (bytes : alloc.vec.Vec U8) (minimum : U64)
    (reached : ReachedCall calls n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) (freshVaultChild (x := x) frames bump bytes minimum))
    (unpassed : AspisContracts.RuntimeCpi.unpassedAccountsAt18
      calls n.jobs.length (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (freshVaultChild (x := x) frames bump bytes minimum)) :
    let child := freshVaultChild (x := x) frames bump bytes minimum
    ∀ key, ¬ instructionWritable (n.batch.vaultIx x.va.key bytes) key →
      child.post key = child.pre key := by
  dsimp only
  intro key outside
  apply unpassed reached key
  intro am hm eq
  have writable : am.is_writable = true := by
    rw [(fresh_vault_signer_requests (x := x) bytes).1] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · obtain rfl := List.mem_singleton.mp hm
      rfl
  exact outside ⟨am, hm, eq, writable⟩

/-- Use the observed vault readback to establish the funded committed cut.
The suffix consists of the physical atoms paired with the actual image
writes. No equality of the entire CPI effect with the shared fold is needed. -/
theorem Outputs.freshVaultReadbackCommit (z : Outputs y)
    {atom invoke} {ix accounts signers before after success body}
    (hr : x.root = .call ix accounts signers before after success body)
    (hv : x.root.Valid atom invoke) (hs : x.root.RootSuccess)
    (frames : InvokeRecord RS → FrameData) {bump : U8} {bytes : alloc.vec.Vec U8} {minimum : U64}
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
      .ok (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64))))
    {t : ObservedTransaction13} {pre rest : List ObservedTransaction13}
    {globalBefore globalAfter : PhysicalAccountState} {tail : List Execution21}
    (history : Transactions13 (pre ++ t :: rest) globalBefore globalAfter)
    (committed : t.1.committed = true)
    (insts : t.1.instructions = x.root :: tail)
    (thread : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (tailFrame : ∀ e ∈ tail, e.post x.va.key = e.pre x.va.key) :
    let funding := core.cmp.impls.OrdU64.max minimum 1#u64
    Transactions13 pre globalBefore t.1.before ∧ Transactions13 rest t.1.after globalAfter ∧
    t.1.after x.va.key = vaultCopy n.pool funding ∧
    NativeVaultSolvency n.pool minimum.val 0 (t.1.after x.va.key) := by
  obtain ⟨reached, _⟩ := z.freshVaultReached hr hv frames hmatch ⟨suffix, horder⟩
  have index : Slice.index_usize (accountArgs x.pa x.va x.sy) 1#usize = .ok x.va := by
    simp [accountArgs, Slice.index_usize, Array.to_slice, Array.make]
  have copy := copyAt reached _ _ _ readback index
  have suffixThread := z.freshVaultSuffix hr hv hs frames hmatch horder
  have same := FullImage.write_thread_frame frame writes suffixThread x.va.key
    (z.targets ▸ (fresh_vault_separated y).2)
  exact fresh_vault_committed_suffix history committed insts thread tailFrame
    (same.trans copy) (vault_funding minimum).2

#print axioms FullImage.write_thread_frame
#print axioms fresh_vault_child_frame
#print axioms Outputs.freshVaultReadbackCommit

end Nine.Input
end AspisE2E.PortH.L5.Sat
