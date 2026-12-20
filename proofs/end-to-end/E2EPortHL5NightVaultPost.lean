import E2EPortHL5NightVaultPayment

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat
open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.Faithful32 AspisRefine.NativeSol
open AspisRefine.Pool.InvocationEnv7.PortS AspisX2.PortS AspisRefine.State.MarkerFold33
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisRefine.State.Log5 AspisRefine.State.Fold8 AspisRefine.State.Runtime6

namespace Batch

/-- Replay only the signed effects at the actual threaded predecessor states. -/
theorem fold_of_thread (b : Batch) (u v : InvocationPostState)
    (sg : SignedInvocationPostState) (w : WriteDataPostState)
    {start finish : PhysicalAccountState} {fs : List Fixture} {child : Fixture → Execution21}
    (ht : Thread21 (fs.map child) start finish)
    (effects : ∀ (i : Nat) f, fs[i]? = some f →
      (child f).post = sg f.ix (b.infos f) (b.seeds f) (child f).pre) :
    fold u sg v w start (b.entries fs) = finish := by
  induction fs generalizing start with
  | nil =>
    cases ht
    rfl
  | cons f rest ih =>
    cases ht with
    | cons _ _ _ _ hp htail =>
      have he := effects 0 f rfl
      rw [hp] at he
      change fold u sg v w (sg f.ix (b.infos f) (b.seeds f) start) (b.entries rest) = finish
      rw [← he]
      exact ih htail (fun i g hi => effects (i + 1) g hi)

end Batch

namespace FullImage

/-- The existing write frame fixes an account outside the image targets. -/
theorem fold_frame (u v : InvocationPostState) (sg : SignedInvocationPostState)
    {w : WriteDataPostState} (frame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (images : List FullImage) (start : PhysicalAccountState) (key : PK)
    (outside : key ∉ images.map FullImage.key) :
    fold u sg v w start (images.map FullImage.record) key = start key := by
  induction images generalizing start with
  | nil => rfl
  | cons im rest ih =>
    have h : key ≠ im.key ∧ key ∉ rest.map FullImage.key := by
      simpa only [List.map_cons, List.mem_cons, not_or] using outside
    change fold u sg v w (w im.acc 0#usize im.dim im.bytes.to_slice start)
      (rest.map FullImage.record) key = start key
    rw [ih _ h.2]
    exact frame _ _ _ _ _ _ (Ne.symm h.1)

end FullImage

namespace Nine.Input

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- Carry the full vault and payer records from the reached tenth child
through the exact initializer log at the same root. -/
theorem Outputs.freshVaultPost (z : Outputs y)
    {atom invoke} {ix accounts signers before after success body}
    (hr : x.root = .call ix accounts signers before after success body)
    (hv : x.root.Valid atom invoke)
    (frames : InvokeRecord RS → FrameData) {bump : U8} {bytes : alloc.vec.Vec U8} {minimum : U64}
    (hmatch : rootChildren x.root =
      (invokes (z.freshVaultLog bump bytes minimum)).map (frameInvoke frames))
    (horder : ∃ suffix, directSteps body = directCalls22 body ++ suffix)
    (u v : InvocationPostState) (sg : SignedInvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) (sp : TerminalSpec) (env : InvocationSyscalls7)
    (run : processTraceAt7S (sp := sp) env n.pool x.accounts data [] =
      .ok (.Ok (), (z.freshVaultLog bump bytes minimum).map liftEntry30))
    (hs : x.root.RootSuccess)
    (faithful : RuntimeFaithfulPool33S sp env n.pool x.accounts data u sg v w lp x.root)
    (frame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (slots : ∀ (i : Nat) f, n.jobs[i]? = some f →
      let child := n.batch.framedCreate frames f
      ReachedCall (rootChildren x.root) i f.ix (n.infos f) child →
      child.post = sg f.ix (n.infos f) (n.seeds f) child.pre)
    (vault : let child := freshVaultChild (x := x) frames bump bytes minimum
      ReachedCall (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
        (accountArgs x.pa x.va x.sy) child →
      child.post = sg (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
        (seedArgs (vaultSeeds x.masterRef bump)) child.pre) :
    let child := freshVaultChild (x := x) frames bump bytes minimum
    x.root.post x.va.key = child.post x.va.key ∧
    x.root.post n.payer = child.post n.payer := by
  dsimp only
  let child := freshVaultChild (x := x) frames bump bytes minimum
  obtain ⟨reached, thread⟩ := z.freshVaultReached hr hv frames hmatch horder
  have children := hmatch.trans (z.freshVaultInvokes frames bump bytes minimum)
  have hpfx : fold u sg v w x.root.pre (n.batch.entries n.jobs) = child.pre := by
    apply n.batch.fold_of_thread u v sg w thread
    intro i f hi
    apply slots i f hi
    refine ⟨?_, ⟨_, _, _, _, rfl⟩⟩
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    rw [children, List.getElem?_append_left (by simpa using hil), List.getElem?_map, hi]
    rfl
  have effect := vault reached
  have endpoint := faithful hs _ run
  unfold Endpoint32 at endpoint
  rw [fold32_map_liftEntry30] at endpoint
  unfold Outputs.freshVaultLog freshVaultEntries at endpoint
  rw [fold_append, fold_append, hpfx] at endpoint
  change x.root.post = fold u sg v w
    (sg (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (seedArgs (vaultSeeds x.masterRef bump)) child.pre) (z.images.map FullImage.record)
    at endpoint
  rw [← effect] at endpoint
  have payerOutside : n.payer ∉ n.jobs.map Fixture.key := by
    intro h
    obtain ⟨f, hm, he⟩ := List.mem_map.mp h
    exact f.apart ((n.batch.same f hm).2.2.trans he.symm)
  rw [endpoint]
  exact ⟨FullImage.fold_frame u v sg frame _ _ _ (z.targets ▸ (fresh_vault_separated y).2),
    FullImage.fold_frame u v sg frame _ _ _ (z.targets ▸ payerOutside)⟩

#print axioms Batch.fold_of_thread
#print axioms FullImage.fold_frame
#print axioms Outputs.freshVaultPost

end Nine.Input
end AspisE2E.PortH.L5.Sat
