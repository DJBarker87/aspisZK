import E2EPortHL5NightVaultReached

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

namespace Batch
variable (b : Batch)

/-- Identify the entire pre-state of the next child. Each prior child is
checked in its own reached state using the System footprint and readback. -/
theorem paid_of_thread {sg : SignedInvocationPostState} {u : InvocationPostState}
    {start finish : PhysicalAccountState} {fs : List Fixture} {child : Fixture → Execution21}
    {decode : List U8 → Option (U64 × PK)}
    (ht : Thread21 (fs.map child) start finish)
    (checks : b.Checks decode) (ready : b.Ready start fs)
    (system : solana_sdk_ids.system_program.id = .ok b.sys)
    (systemRow : AspisContracts.RuntimeCpi.poolSystem u sg)
    (observations : ∀ (i : Nat) f, fs[i]? = some f →
      solana_program.program.invoke_signed f.ix (b.infos f) (b.seeds f) = .ok (.Ok ()) ∧
      (child f).post = sg f.ix (b.infos f) (b.seeds f) (child f).pre ∧
      (child f).post f.key = f.fresh ∧
      f.instructionBalance (child f).post = f.instructionBalance (child f).pre) :
    finish = b.run start fs := by
  induction fs generalizing start with
  | nil =>
    cases ht
    rfl
  | cons f rest ih =>
    cases ht with
    | cons _ _ _ _ hpre hthread =>
      obtain ⟨raw, effect, copy, sums⟩ := observations 0 f rfl
      rw [f.instructionBalance_eq, f.instructionBalance_eq, effect, hpre] at sums
      rw [effect, hpre] at copy
      have hf := ready.sub f (List.mem_cons_self ..)
      have hsys : solana_sdk_ids.system_program.id = .ok f.sys := by
        rwa [(b.same f hf).1]
      have hpay := f.applyPaid_of_runtime _ _ start systemRow hsys (checks.build f hf)
        raw ready.head copy sums
      have hchild : (child f).post = applyPaid f start := by
        rwa [hpre, hpay] at effect
      rw [hchild] at hthread
      rw [b.step hf ready.head]
      exact ih hthread ready.tail (fun i g hi => observations (i + 1) g hi)

def vaultInstructionBalance (key : PK) (bytes : alloc.vec.Vec U8) (st : PhysicalAccountState) : Nat :=
  ((b.vaultIx key bytes).accounts.val.map (fun m => (st m.pubkey).copied_lamports.val)).sum

theorem vaultInstructionBalance_eq (key : PK) (bytes : alloc.vec.Vec U8) (st : PhysicalAccountState) :
    b.vaultInstructionBalance key bytes st =
      (st b.payer).copied_lamports.val + (st key).copied_lamports.val := by
  simp [vaultInstructionBalance, vaultIx, alloc.vec.Vec.from_val]

end Batch

namespace Nine.Input
variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

private theorem selected_for_job {f : Fixture} (hf : f ∈ n.jobs) :
    ∃ idx seed a, n.Selected x.accounts x.pa x.sy x.cells idx seed f a := by
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨_, _, _, x.masterInput⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hk
    have h8 : i < 8 := n.eight ▸ hi
    have he : n.atLane ⟨i, h8⟩ = n.lane k := by
      unfold atLane
      rw [hik]
    exact ⟨_, _, _, he ▸ x.laneInput ⟨i, h8⟩⟩

/-- For the matched tenth reached child, recover the empty System target
at CPI entry, its funded Pool copy at CPI return and the full payer debit
across all ten System instructions. -/
theorem Outputs.freshVaultPayment (z : Outputs y)
    {atom invoke} {ix accounts signers before after success body}
    (hr : x.root = .call ix accounts signers before after success body)
    (hv : x.root.Valid atom invoke)
    (frames : InvokeRecord RS → FrameData) {bump : U8} {bytes : alloc.vec.Vec U8} {minimum : U64}
    (hmatch : rootChildren x.root =
      (invokes (z.freshVaultLog bump bytes minimum)).map (frameInvoke frames))
    (horder : ∃ suffix, directSteps body = directCalls22 body ++ suffix)
    (sg : SignedInvocationPostState) (u : InvocationPostState)
    (systemRow : AspisContracts.RuntimeCpi.poolSystem u sg)
    (owner : x.va.owner = n.sys)
    (zero : solana_account_info.AccountInfo.impl.lamports x.va = .ok 0#u64)
    (noBytes : (x.cells x.va.data).val = [])
    (slots : ∀ (i : Nat) f, n.jobs[i]? = some f →
      let child := n.batch.framedCreate frames f
      ReachedCall (rootChildren x.root) i f.ix (n.infos f) child →
      solana_program.program.invoke_signed f.ix (n.infos f) (n.seeds f) = .ok (.Ok ()) ∧
      child.post = sg f.ix (n.infos f) (n.seeds f) child.pre ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
        (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
        (rootChildren x.root) i f.ix (n.infos f) (n.seeds f) 0#usize 1#usize child ∧
      f.instructionBalance child.post = f.instructionBalance child.pre)
    (vaultReadback :
      account_write.invoke_signed_copy_owner_and_account_v1 (n.batch.vaultIx x.va.key bytes)
        (accountArgs x.pa x.va x.sy) (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize =
        .ok (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64))))
    (vaultLocal :
      let child := freshVaultChild (x := x) frames bump bytes minimum
      ReachedCall (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
        (accountArgs x.pa x.va x.sy) child →
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
          (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
          (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
          (accountArgs x.pa x.va x.sy) (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize child ∧
      n.batch.vaultInstructionBalance x.va.key bytes child.post =
        n.batch.vaultInstructionBalance x.va.key bytes child.pre) :
    let child := freshVaultChild (x := x) frames bump bytes minimum
    let funding := core.cmp.impls.OrdU64.max minimum 1#u64
    child.pre = n.batch.run x.root.pre n.jobs ∧ child.pre x.va.key = empty n.sys ∧
    child.post x.va.key = vaultCopy n.pool funding ∧
    minimum.val ≤ (child.post x.va.key).copied_lamports.val ∧
    (child.post n.payer).copied_lamports.val + funding.val + cost n.jobs = n.budget.val := by
  dsimp only
  let child := freshVaultChild (x := x) frames bump bytes minimum
  obtain ⟨reached, thread⟩ := z.freshVaultReached hr hv frames hmatch horder
  have children := hmatch.trans (z.freshVaultInvokes frames bump bytes minimum)
  have observations (i : Nat) f (hi : n.jobs[i]? = some f) :
      let c := n.batch.framedCreate frames f
      solana_program.program.invoke_signed f.ix (n.infos f) (n.seeds f) = .ok (.Ok ()) ∧
      c.post = sg f.ix (n.infos f) (n.seeds f) c.pre ∧
      c.post f.key = f.fresh ∧ f.instructionBalance c.post = f.instructionBalance c.pre := by
    have hreach : ReachedCall (rootChildren x.root) i f.ix (n.infos f)
        (n.batch.framedCreate frames f) := by
      refine ⟨?_, ⟨_, _, _, _, rfl⟩⟩
      have hil := List.getElem?_eq_some_iff.mp hi
      rw [children, List.getElem?_append_left (by simpa using hil.1), List.getElem?_map, hi]
      rfl
    obtain ⟨raw, effect, readback, balance⟩ := slots i f hi hreach
    have hf := List.mem_of_getElem? hi
    obtain ⟨idx, seed, a, selected⟩ := selected_for_job (x := x) hf
    have copy := slot_copy_of_reached hf selected hreach readback effect
    rw [← effect] at copy
    exact ⟨raw, effect, copy, balance⟩
  have pre : child.pre = n.batch.run x.root.pre n.jobs :=
    n.batch.paid_of_thread thread x.checks x.ready x.paFlags.id systemRow observations
  have sep := fresh_vault_separated y
  have emptyTarget : child.pre x.va.key = empty n.sys := by
    rw [pre, x.ready.paid.frame x.va.key sep.1 sep.2]
    exact fresh_vault_entry (x := x) owner zero noBytes
  obtain ⟨readback, balances⟩ := vaultLocal reached
  have index : Slice.index_usize (accountArgs x.pa x.va x.sy) 1#usize = .ok x.va := by
    simp [accountArgs, Slice.index_usize, Array.to_slice, Array.make]
  have copy := readback reached _ _ _ vaultReadback index
  rw [Batch.vaultInstructionBalance_eq, Batch.vaultInstructionBalance_eq, copy,
    emptyTarget] at balances
  have hb := x.ready.paid.balance
  change (n.batch.run x.root.pre n.jobs n.payer).copied_lamports.val + cost n.jobs =
    (x.root.pre n.payer).copied_lamports.val at hb
  rw [x.budget] at hb
  change (child.post n.payer).copied_lamports.val +
      (core.cmp.impls.OrdU64.max minimum 1#u64).val =
      (child.pre n.payer).copied_lamports.val + 0 at balances
  rw [pre, Nat.add_zero] at balances
  refine ⟨pre, emptyTarget, copy, ?_, ?_⟩
  · rw [copy]
    exact (vault_funding minimum).2
  · rw [balances]
    exact hb

#print axioms Batch.paid_of_thread
#print axioms Outputs.freshVaultPayment
end Nine.Input
end AspisE2E.PortH.L5.Sat
