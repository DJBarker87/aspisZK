import E2EPortHL5NightVaultAccounts
import E2EPortHL5SatJoined

/-! A separate physical interpretation for the nine positive-size creates and
the final zero-byte vault create. The SDK builder and the checked readback
must still select this instruction. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.Faithful31 AspisE2E.PortH.G3 AspisE2E.PortH.M1

attribute [local instance] Classical.propDecidable

namespace Batch

variable (b : Batch)

def vaultIx (key : PK) (bytes : alloc.vec.Vec U8) : solana_instruction.Instruction :=
  ⟨b.sys, alloc.vec.Vec.from [⟨b.payer, true, true⟩, ⟨key, true, true⟩] (by simp; scalar_tac), bytes⟩

theorem vaultIx_ne {f : Fixture} {key : PK} (hne : f.key ≠ key) (bytes : alloc.vec.Vec U8) :
    f.ix ≠ b.vaultIx key bytes := by
  intro he
  apply hne
  have h := congrArg (fun i : solana_instruction.Instruction =>
    i.accounts.val[1]?.map (fun m => m.pubkey)) he
  simpa [Fixture.ix, vaultIx, alloc.vec.Vec.from_val] using h

def vaultReady (key : PK) (funding : U64) (st : PhysicalAccountState) : Prop :=
  key ≠ b.payer ∧ st key = empty b.sys ∧
  (st b.payer).copied_owner = b.sys ∧ (st b.payer).copied_data.deref.val = [] ∧
  funding.val ≤ (st b.payer).copied_lamports.val

def withVault (key : PK) (bytes : alloc.vec.Vec U8) (funding : U64) :
    SignedInvocationPostState :=
  fun ix infos seeds before =>
    if ix = b.vaultIx key bytes ∧ b.vaultReady key funding before then
      fun k =>
        if k = key then vaultCopy b.pool funding
        else if k = b.payer then
          { before k with copied_lamports := debit (before k).copied_lamports funding }
        else before k
    else b.signed ix infos seeds before

theorem withVault_agrees (st : PhysicalAccountState) (fs : List Fixture) {key : PK}
    (hf : key ∉ fs.map Fixture.key) (bytes : alloc.vec.Vec U8) (funding : U64) :
    b.Agrees (b.withVault key bytes funding) st fs := by
  intro pre f rest hsplit
  have hne : f.key ≠ key := by
    intro he
    exact hf (List.mem_map.mpr ⟨f, by rw [hsplit]; simp, he⟩)
  simp [withVault, b.vaultIx_ne hne bytes]

theorem payer_data {st : PhysicalAccountState} {fs : List Fixture} (h : b.Ready st fs) :
    (b.run st fs b.payer).copied_data = (st b.payer).copied_data := by
  induction fs generalizing st with
  | nil => rfl
  | cons f fs ih =>
    have hf := h.sub f (List.mem_cons_self ..)
    have hp := (b.same f hf).2.2
    have hne : b.payer ≠ f.key := hp ▸ f.apart
    rw [b.step hf h.head, ih h.tail]
    simp [applyPaid, hp, hne]

end Batch

namespace Nine.Input
variable {n : Nine} (x : Input n)

theorem withVault_funded {key : PK} (hkp : key ≠ n.payer)
    (hkj : key ∉ n.jobs.map Fixture.key) (hk : x.root.pre key = empty n.sys)
    (hp : (x.root.pre n.payer).copied_data.deref.val = [])
    (bytes : alloc.vec.Vec U8) (minimum : U64)
    (budget : cost n.jobs + (core.cmp.impls.OrdU64.max minimum 1#u64).val ≤ n.budget.val)
    (infos : Infos) (seeds : Seeds) :
    let funding := core.cmp.impls.OrdU64.max minimum 1#u64
    let before := n.batch.run x.root.pre n.jobs
    let signed := n.batch.withVault key bytes funding
    let after := signed (n.batch.vaultIx key bytes) infos seeds before
    n.batch.Agrees signed x.root.pre n.jobs ∧
    after key = vaultCopy n.pool funding ∧ minimum.val ≤ (after key).copied_lamports.val ∧
    0 < (after key).copied_lamports.val ∧
    (after n.payer).copied_lamports.val + funding.val + cost n.jobs = n.budget.val ∧
    (∀ f ∈ n.jobs, after f.key = f.fresh) ∧
    (∀ k, k ≠ n.payer → k ≠ key → k ∉ n.jobs.map Fixture.key → after k = x.root.pre k) := by
  dsimp only
  let funding := core.cmp.impls.OrdU64.max minimum 1#u64
  let before := n.batch.run x.root.pre n.jobs
  have paid := x.ready.paid
  have hb := paid.balance
  change (before n.payer).copied_lamports.val + cost n.jobs = (x.root.pre n.payer).copied_lamports.val at hb
  rw [x.budget] at hb
  have enough : funding.val ≤ (before n.payer).copied_lamports.val := by
    change cost n.jobs + funding.val ≤ n.budget.val at budget
    omega
  have hReady : n.batch.vaultReady key funding before := by
    exact ⟨hkp, (paid.frame key hkp hkj).trans hk, paid.owner, by rw [n.batch.payer_data x.ready]; exact hp, enough⟩
  have hupdate :
      n.batch.withVault key bytes funding (n.batch.vaultIx key bytes) infos seeds before =
        fun k => if k = key then vaultCopy n.pool funding
          else if k = n.payer then
            { before k with copied_lamports := debit (before k).copied_lamports funding }
          else before k := by
    unfold Batch.withVault
    rw [ite_eq_left ⟨rfl, hReady⟩]
    rfl
  have hfund := vault_funding minimum
  change 1 ≤ funding.val ∧ minimum.val ≤ funding.val at hfund
  rw [hupdate]
  refine ⟨n.batch.withVault_agrees _ _ hkj _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓reduceIte]; rfl
  · simpa only [↓reduceIte, vaultCopy] using hfund.2
  · have hpos : 0 < funding.val := hfund.1
    simpa only [↓reduceIte, vaultCopy] using hpos
  · simp only [hkp.symm, ↓reduceIte, debit_val]
    exact (congrArg (· + cost n.jobs) (Nat.sub_add_cancel enough)).trans hb
  · intro f hmem
    have hne : f.key ≠ key := fun h => hkj (List.mem_map.mpr ⟨f, hmem, h⟩)
    have hnp : f.key ≠ n.payer := by
      change f.key ≠ n.batch.payer
      rw [← (n.batch.same f hmem).2.2]
      exact f.apart.symm
    simpa only [hne, hnp, ↓reduceIte] using paid.fresh f hmem
  · intro k hnp hne hnj
    simpa only [hne, hnp, ↓reduceIte] using paid.frame k hnp hnj

#print axioms Batch.withVault_agrees
#print axioms Batch.payer_data
#print axioms withVault_funded
end Nine.Input
end AspisE2E.PortH.L5.Sat
