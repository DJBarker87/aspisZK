import E2EPortHL5NightVaultDebit
import E2ERuntimeFaithfulVaultEffect
import E2EPortHL5SatEnd

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.Faithful31
open AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.FaithfulVaultEffect

attribute [local instance] Classical.propDecidable

/-- Conservation on the finite loaded domain implies conservation on its two
addressed keys once the other accounts are framed. The finite domain counts
a transaction account once even if an instruction mentions it multiple times. -/
theorem pair_balance_of_loaded_sum (loaded : Finset PK)
    {c : Execution21} {payer target : PK}
    (distinct : payer ≠ target) (payerIn : payer ∈ loaded) (targetIn : target ∈ loaded)
    (frame : ∀ key ∈ loaded, key ≠ payer → key ≠ target →
      c.post key = c.pre key)
    (conserve :
      (∑ key ∈ loaded, (c.post key).copied_lamports.val) =
        ∑ key ∈ loaded, (c.pre key).copied_lamports.val) :
    (c.post payer).copied_lamports.val + (c.post target).copied_lamports.val =
      (c.pre payer).copied_lamports.val + (c.pre target).copied_lamports.val := by
  have targetIn' : target ∈ loaded.erase payer :=
    Finset.mem_erase.mpr ⟨distinct.symm, targetIn⟩
  have unchanged :
      (∑ key ∈ (loaded.erase payer).erase target, (c.post key).copied_lamports.val) =
        ∑ key ∈ (loaded.erase payer).erase target, (c.pre key).copied_lamports.val := by
    apply Finset.sum_congr rfl
    intro key member
    obtain ⟨notTarget, member'⟩ := Finset.mem_erase.mp member
    obtain ⟨notPayer, member''⟩ := Finset.mem_erase.mp member'
    rw [frame key member'' notPayer notTarget]
  have split (state : PhysicalAccountState) :
      (∑ key ∈ (loaded.erase payer).erase target, (state key).copied_lamports.val) +
          (state target).copied_lamports.val + (state payer).copied_lamports.val =
        ∑ key ∈ loaded, (state key).copied_lamports.val := by
    rw [Finset.sum_erase_add _ _ targetIn', Finset.sum_erase_add _ _ payerIn]
  rw [← split c.post, ← split c.pre, unchanged] at conserve
  omega

theorem Fixture.balance_of_loaded_sum (f : Fixture) {c : Execution21}
    {calls : List Execution21} {i : Nat} {infos : Slice solana_account_info.AccountInfo}
    (loaded : Finset PK) (payerIn : f.payer ∈ loaded) (targetIn : f.key ∈ loaded)
    (reached : ReachedCall calls i f.ix infos c)
    (unpassed : AspisContracts.RuntimeCpi.unpassedAccountsAt18 calls i f.ix infos c)
    (conserve :
      (∑ key ∈ loaded, (c.post key).copied_lamports.val) =
        ∑ key ∈ loaded, (c.pre key).copied_lamports.val) :
    f.instructionBalance c.post = f.instructionBalance c.pre := by
  rw [f.instructionBalance_eq, f.instructionBalance_eq]
  refine pair_balance_of_loaded_sum loaded f.apart payerIn targetIn ?_ conserve
  intro key _ notPayer notTarget
  apply unpassed reached key
  intro m hm
  simp only [Fixture.ix, alloc.vec.Vec.from_val] at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact notPayer.symm
  · obtain rfl := List.mem_singleton.mp hm
    exact notTarget.symm

namespace Nine.Input

variable {n : Nine} {x : Input n} {data : Slice U8}

/-- The loaded-domain balance check gives the exact pair check consumed by
the tenth readback and payment proof. -/
theorem fresh_vault_balance_of_loaded_sum
    (loaded : Finset PK) (payerIn : n.payer ∈ loaded) (vaultIn : x.va.key ∈ loaded)
    (distinct : n.payer ≠ x.va.key)
    {calls : List Execution21} {frames : InvokeRecord RS → FrameData}
    {bump : U8} {bytes : alloc.vec.Vec U8} {minimum : U64}
    (reached : ReachedCall calls n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) (freshVaultChild (x := x) frames bump bytes minimum))
    (unpassed : AspisContracts.RuntimeCpi.unpassedAccountsAt18
      calls n.jobs.length (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (freshVaultChild (x := x) frames bump bytes minimum))
    (conserve :
      let c := freshVaultChild (x := x) frames bump bytes minimum
      (∑ key ∈ loaded, (c.post key).copied_lamports.val) =
        ∑ key ∈ loaded, (c.pre key).copied_lamports.val) :
    let c := freshVaultChild (x := x) frames bump bytes minimum
    n.batch.vaultInstructionBalance x.va.key bytes c.post =
      n.batch.vaultInstructionBalance x.va.key bytes c.pre := by
  dsimp only
  rw [Batch.vaultInstructionBalance_eq, Batch.vaultInstructionBalance_eq]
  refine pair_balance_of_loaded_sum loaded distinct payerIn vaultIn ?_ conserve
  intro key _ notPayer notVault
  apply unpassed reached key
  intro m hm
  rw [(fresh_vault_signer_requests (x := x) bytes).1] at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact fun eq => notPayer (eq.symm.trans x.paKey)
  · obtain rfl := List.mem_singleton.mp hm
    exact notVault.symm

/-- Use the same invocation Rent response as dispatch. Determinism identifies
the cluster row's minimum with the value used by the create call. -/
theorem fresh_vault_funding_of_cluster_rent (env : InvocationSyscalls7) {rentMin : Nat}
    (outer : Outputs.Outer (x := x) (data := data) env)
    (cluster : ClusterRentMinAt env rentMin) {minimum : U64}
    (read : solana_rent.Rent.minimum_balance x.rent 0#usize = .ok minimum) :
    rentMin ≤ (core.cmp.impls.OrdU64.max minimum 1#u64).val := by
  obtain ⟨r, hr, bound⟩ := cluster x.rent outer.rent
  rw [read] at hr
  rw [← Aeneas.Std.Result.ok_injective hr] at bound
  exact Nat.le_trans bound (vault_funding minimum).2

#print axioms pair_balance_of_loaded_sum
#print axioms Fixture.balance_of_loaded_sum
#print axioms fresh_vault_balance_of_loaded_sum
#print axioms fresh_vault_funding_of_cluster_rent

end Nine.Input
end AspisE2E.PortH.L5.Sat
