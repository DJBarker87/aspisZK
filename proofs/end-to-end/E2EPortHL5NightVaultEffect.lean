import E2EPortHL5NightVaultEndpoint

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat
open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisX2.PortS AspisRefine.State.MarkerFold33 AspisRefine.State.Log5
open AspisRefine.NativeSol AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.G3 AspisE2E.PortH.M1

private theorem thread_drop (front : List Execution21) (last : Execution21)
    {tail : List Execution21} {start finish : PhysicalAccountState}
    (h : Thread21 (front ++ last :: tail) start finish) :
    Thread21 tail last.post finish := by
  induction front generalizing start with
  | nil =>
    cases h with
    | cons _ _ _ _ _ ht => exact ht
  | cons e rest ih =>
    cases h with
    | cons _ _ _ _ _ ht => exact ih ht

namespace Nine.Input
variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- Recover the part of the actual execution after the vault CPI, with its
endpoints fixed by validity and the successful root. -/
theorem Outputs.freshVaultSuffix (z : Outputs y)
    {atom invoke} {ix accounts signers before after success body}
    (hr : x.root = .call ix accounts signers before after success body)
    (hv : x.root.Valid atom invoke) (hs : x.root.RootSuccess)
    (frames : InvokeRecord RS → FrameData) {bump : U8} {bytes : alloc.vec.Vec U8} {minimum : U64}
    (hmatch : rootChildren x.root =
      (invokes (z.freshVaultLog bump bytes minimum)).map (frameInvoke frames))
    {suffix : List Execution21}
    (horder : directSteps body = directCalls22 body ++ suffix) :
    Thread21 suffix (freshVaultChild (x := x) frames bump bytes minimum).post x.root.post := by
  have hroot := hr ▸ hv
  have hsuccess := hr ▸ hs
  have hchildren := hmatch.trans (z.freshVaultInvokes frames bump bytes minimum)
  rw [hr] at hchildren
  change directCalls22 body = _ at hchildren
  have ht := directSteps_thread hroot.2.1
  rw [horder, hchildren, List.append_assoc] at ht
  change Thread21 (n.jobs.map (n.batch.framedCreate frames) ++
    freshVaultChild (x := x) frames bump bytes minimum :: suffix) body.pre body.post at ht
  have htail := thread_drop _ _ ht
  rw [hr]
  change success = true at hsuccess
  simpa only [Execution21.post, hsuccess, ite_true, hroot.2.2.2] using htail

/-- Read the signed effect at every unwritten key from the faithful root
endpoint. The vault child's own post-state is not an input to the equation. -/
theorem Outputs.freshVaultEffectAtUnwritten (z : Outputs y)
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
    (key : PK) (outside : key ∉ z.images.map FullImage.key) :
    x.root.post key = sg (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (seedArgs (vaultSeeds x.masterRef bump))
      (freshVaultChild (x := x) frames bump bytes minimum).pre key := by
  obtain ⟨_, ht⟩ := z.freshVaultReached hr hv frames hmatch horder
  have children := hmatch.trans (z.freshVaultInvokes frames bump bytes minimum)
  have hpfx := n.batch.fold_of_thread u v sg w ht (by
    intro i f hi
    apply slots i f hi
    refine ⟨?_, ⟨_, _, _, _, rfl⟩⟩
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    rw [children, List.getElem?_append_left (by simpa using hil), List.getElem?_map, hi]
    rfl)
  have endpoint := faithful hs _ run
  unfold Endpoint32 at endpoint
  rw [fold32_map_liftEntry30] at endpoint
  unfold Outputs.freshVaultLog freshVaultEntries at endpoint
  rw [fold_append, fold_append, hpfx] at endpoint
  rw [endpoint]
  exact FullImage.fold_frame u v sg frame _ _ _ outside

#print axioms Outputs.freshVaultSuffix
#print axioms Outputs.freshVaultEffectAtUnwritten

end Nine.Input
end AspisE2E.PortH.L5.Sat
