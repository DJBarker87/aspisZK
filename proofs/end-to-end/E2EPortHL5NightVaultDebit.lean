import E2EPortHL5NightVaultPayment
import E2EPortHL5NightVaultOccurrences
import E2EPortHL5NightVaultRootReadback

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31 AspisE2E.PortH.G3 AspisE2E.PortH.M1

namespace Batch

/-- Sum the payer's debits along the physical CPI thread. A target starts
unfunded at its own call because it is outside all preceding writable pairs. -/
theorem payer_debit_of_thread {payer : PK}
    {fs : List Fixture} {child : Fixture → Execution21} {start finish : PhysicalAccountState}
    (thread : Thread21 (fs.map child) start finish)
    (distinct : (fs.map Fixture.key).Nodup)
    (samePayer : ∀ f ∈ fs, f.payer = payer)
    (zero : ∀ f ∈ fs, (start f.key).copied_lamports.val = 0)
    (outside : ∀ f ∈ fs, ∀ key, key ≠ f.key → key ≠ f.payer →
      (child f).post key = (child f).pre key)
    (funded : ∀ f ∈ fs, ((child f).post f.key).copied_lamports.val = f.funding.val)
    (conserve : ∀ f ∈ fs, f.instructionBalance (child f).post =
      f.instructionBalance (child f).pre) :
    (finish payer).copied_lamports.val + cost fs = (start payer).copied_lamports.val := by
  induction fs generalizing start with
  | nil =>
    cases thread
    rfl
  | cons f rest ih =>
    cases thread with
    | cons _ _ _ _ entry tail =>
      have hf : f ∈ f :: rest := List.mem_cons_self
      have pair := conserve f hf
      rw [f.instructionBalance_eq, f.instructionBalance_eq, funded f hf, entry,
        zero f hf, Nat.add_zero, samePayer f hf] at pair
      obtain ⟨separated, restDistinct⟩ := List.nodup_cons.mp distinct
      have hmem (g : Fixture) (hg : g ∈ rest) : g ∈ f :: rest :=
        List.mem_cons_of_mem _ hg
      have hzero (g : Fixture) (hg : g ∈ rest) :
          ((child f).post g.key).copied_lamports.val = 0 := by
        have different : g.key ≠ f.key := fun eq =>
          separated (List.mem_map.mpr ⟨g, hg, eq⟩)
        have notPayer : g.key ≠ f.payer := by
          rw [samePayer f hf, ← samePayer g (hmem g hg)]
          exact g.apart.symm
        rw [outside f hf _ different notPayer, entry, zero g (hmem g hg)]
      have paid := ih tail restDistinct (fun g hg => samePayer g (hmem g hg)) hzero
        (fun g hg => outside g (hmem g hg)) (fun g hg => funded g (hmem g hg))
        (fun g hg => conserve g (hmem g hg))
      simp only [cost]
      omega

end Batch

namespace Nine.Input

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

private theorem slot_selected {f : Fixture} (hf : f ∈ n.jobs) :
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

/-- Recover the root's funded vault and payer debit from indexed target
readbacks, two-account balance checks and the physical write suffix. -/
theorem Outputs.freshVaultDebitOfReadbacks (z : Outputs y)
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
    (slots : ∀ (i : Nat) f, n.jobs[i]? = some f →
      let c := n.batch.framedCreate frames f
      AspisContracts.RuntimeCpi.unpassedAccountsAt18
        (rootChildren x.root) i f.ix (n.infos f) c ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
        (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
        (rootChildren x.root) i f.ix (n.infos f) (n.seeds f) 0#usize 1#usize c ∧
      (ReachedCall (rootChildren x.root) i f.ix (n.infos f) c →
        f.instructionBalance c.post = f.instructionBalance c.pre))
    (copyAt : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
      (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
      (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize
      (freshVaultChild (x := x) frames bump bytes minimum))
    (readback : account_write.invoke_signed_copy_owner_and_account_v1
      (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize =
      .ok (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64))))
    (balance : let c := freshVaultChild (x := x) frames bump bytes minimum
      ReachedCall (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
        (accountArgs x.pa x.va x.sy) c →
      n.batch.vaultInstructionBalance x.va.key bytes c.post =
        n.batch.vaultInstructionBalance x.va.key bytes c.pre) :
    let funding := core.cmp.impls.OrdU64.max minimum 1#u64
    x.root.post x.va.key = vaultCopy n.pool funding ∧
    (x.root.post n.payer).copied_lamports.val + funding.val + cost n.jobs = n.budget.val := by
  dsimp only
  let child := freshVaultChild (x := x) frames bump bytes minimum
  obtain ⟨reached, thread⟩ := z.freshVaultReached hr hv frames hmatch ⟨suffix, horder⟩
  have children := hmatch.trans (z.freshVaultInvokes frames bump bytes minimum)
  have hlocal (f : Fixture) (hf : f ∈ n.jobs) :
      let c := n.batch.framedCreate frames f
      (∀ key, key ≠ f.key → key ≠ f.payer → c.post key = c.pre key) ∧
      (c.post f.key).copied_lamports.val = f.funding.val ∧
      f.instructionBalance c.post = f.instructionBalance c.pre := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hf
    have hit : ReachedCall (rootChildren x.root) i f.ix (n.infos f)
        (n.batch.framedCreate frames f) := by
      refine ⟨?_, ⟨_, _, _, _, rfl⟩⟩
      rw [children, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hi).1),
        List.getElem?_map, hi]
      rfl
    obtain ⟨unpassed, copy, sum⟩ := slots i f hi
    refine ⟨?_, ?_, sum hit⟩
    · intro key distinct notPayer
      apply unpassed hit key
      intro m hm
      simp only [Fixture.ix, alloc.vec.Vec.from_val] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact notPayer.symm
      · obtain rfl := List.mem_singleton.mp hm
        exact distinct.symm
    · obtain ⟨idx, seed, a, selected⟩ := slot_selected (x := x) hf
      have atOne : Slice.index_usize (n.infos f) 1#usize = .ok a := by
        rw [selected.infos]
        simp [accountArgs, Slice.index_usize, Array.to_slice, Array.make]
      have physical := copy hit _ _ _ (x.checks.copy f hf) atOne
      rw [selected.key] at physical
      exact congrArg (fun a : account_write.AccountCopyV1 => a.copied_lamports.val) physical
  have prior := Batch.payer_debit_of_thread thread n.batch.distinct
    (fun f hf => (n.batch.same f hf).2.2)
    (fun f hf => by rw [x.emptyTargets f hf]; rfl)
    (fun f hf => (hlocal f hf).1) (fun f hf => (hlocal f hf).2.1)
    (fun f hf => (hlocal f hf).2.2)
  have emptyVault := z.freshVaultPre_of_unpassed hr hv frames hmatch ⟨suffix, horder⟩
    (fun i f hi => (slots i f hi).1) entry
  have atOne : Slice.index_usize (accountArgs x.pa x.va x.sy) 1#usize = .ok x.va := by
    simp [accountArgs, Slice.index_usize, Array.to_slice, Array.make]
  have vault := copyAt reached _ _ _ readback atOne
  have pair := balance reached
  rw [Batch.vaultInstructionBalance_eq, Batch.vaultInstructionBalance_eq, vault, emptyVault] at pair
  have payerOutside : n.payer ∉ z.images.map FullImage.key := by
    rw [z.targets]
    intro h
    obtain ⟨f, hf, eq⟩ := List.mem_map.mp h
    exact f.apart ((n.batch.same f hf).2.2.trans eq.symm)
  have suffixThread := z.freshVaultSuffix hr hv hs frames hmatch horder
  have payer := FullImage.write_thread_frame frame writes suffixThread n.payer payerOutside
  refine ⟨z.freshVaultRootReadback hr hv hs frames hmatch horder frame writes copyAt readback, ?_⟩
  rw [payer]
  change (child.post n.payer).copied_lamports.val +
    (core.cmp.impls.OrdU64.max minimum 1#u64).val =
    (child.pre n.payer).copied_lamports.val + 0 at pair
  change (child.pre n.payer).copied_lamports.val + cost n.jobs =
    (x.root.pre n.payer).copied_lamports.val at prior
  rw [x.budget] at prior
  exact (congrArg (fun amount : Nat => amount + cost n.jobs)
    (pair.trans (Nat.add_zero _))).trans prior

#print axioms Batch.payer_debit_of_thread
#print axioms Outputs.freshVaultDebitOfReadbacks

end Nine.Input
end AspisE2E.PortH.L5.Sat
