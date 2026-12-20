import E2EPortHL5NightVaultSplice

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

private theorem record_of_thread
    {steps : List Execution21} {before after : PhysicalAccountState}
    (thread : Thread21 steps before after) (key : PK)
    (frame : ∀ e ∈ steps, e.post key = e.pre key) : after key = before key := by
  induction thread with
  | nil => rfl
  | cons e es _ _ hp _ ih =>
    rw [ih (fun f hf => frame f (List.mem_cons_of_mem _ hf)),
      frame e (List.mem_cons_self ..), hp]

namespace Nine.Input
variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- The preceding children cannot alter the vault's empty entry record:
it is absent from each of their two-meta instructions. This does not use
the modeled paid prefix, earlier readbacks or their signed effects. -/
theorem Outputs.freshVaultPre_of_unpassed (z : Outputs y)
    {atom invoke} {ix accounts signers before after success body}
    (hr : x.root = .call ix accounts signers before after success body)
    (hv : x.root.Valid atom invoke)
    (frames : InvokeRecord RS → FrameData) {bump : U8} {bytes : alloc.vec.Vec U8} {minimum : U64}
    (hmatch : rootChildren x.root =
      (invokes (z.freshVaultLog bump bytes minimum)).map (frameInvoke frames))
    (horder : ∃ suffix, directSteps body = directCalls22 body ++ suffix)
    (unpassed : ∀ (i : Nat) f, n.jobs[i]? = some f →
      AspisContracts.RuntimeCpi.unpassedAccountsAt18 (rootChildren x.root) i f.ix (n.infos f)
        (n.batch.framedCreate frames f))
    (entry : x.root.pre x.va.key = empty n.sys) :
    (freshVaultChild (x := x) frames bump bytes minimum).pre x.va.key = empty n.sys := by
  obtain ⟨_, thread⟩ := z.freshVaultReached hr hv frames hmatch horder
  have separate := fresh_vault_separated y
  have children := hmatch.trans (z.freshVaultInvokes frames bump bytes minimum)
  have same := record_of_thread thread x.va.key (by
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hf
    have reached : ReachedCall (rootChildren x.root) i f.ix (n.infos f)
        (n.batch.framedCreate frames f) := by
      refine ⟨?_, ⟨_, _, _, _, rfl⟩⟩
      have hil := (List.getElem?_eq_some_iff.mp hi).1
      rw [children, List.getElem?_append_left (by simpa using hil), List.getElem?_map, hi]
      rfl
    apply unpassed i f hi reached x.va.key
    intro am hm
    change am ∈ f.ix.accounts.val at hm
    simp only [Fixture.ix, alloc.vec.Vec.from_val] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (n.batch.same f hf).2.2.symm ▸ Ne.symm separate.1
    · obtain rfl := List.mem_singleton.mp hm
      intro eq
      exact separate.2 (List.mem_map.mpr ⟨f, hf, eq⟩))
  exact same.trans entry

/-- Derive the full physical-to-signed effect at the reached tenth call
from the existing CPI frame and the physical occurrences of the image
writes, with the root endpoint taken from the same translated run. -/
theorem Outputs.freshVaultEffect_of_occurrences (z : Outputs y)
    {atom invoke} {ix accounts signers before after success body}
    (hr : x.root = .call ix accounts signers before after success body)
    (hv : x.root.Valid atom invoke)
    (frames : InvokeRecord RS → FrameData) {bump : U8} {bytes : alloc.vec.Vec U8} {minimum : U64}
    (hmatch : rootChildren x.root =
      (invokes (z.freshVaultLog bump bytes minimum)).map (frameInvoke frames))
    {suffix : List Execution21}
    (horder : directSteps body = directCalls22 body ++ suffix)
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
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame sg)
    (raw : solana_program.program.invoke_signed (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) (seedArgs (vaultSeeds x.masterRef bump)) = .ok (.Ok ()))
    (unpassed : AspisContracts.RuntimeCpi.unpassedAccountsAt18
      (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (freshVaultChild (x := x) frames bump bytes minimum))
    (writes : List.Forall₂ (FullImage.Writes w) z.images suffix) :
    let child := freshVaultChild (x := x) frames bump bytes minimum
    child.post = sg (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (seedArgs (vaultSeeds x.masterRef bump)) child.pre := by
  obtain ⟨reached, _⟩ := z.freshVaultReached hr hv frames hmatch ⟨suffix, horder⟩
  have childFrame := fresh_vault_child_frame _ _ _ _ _ reached unpassed
  have suffixThread := z.freshVaultSuffix hr hv hs frames hmatch horder
  have payerOutside : x.pa.key ∉ z.images.map FullImage.key := by
    rw [z.targets, x.paKey]
    intro h
    obtain ⟨f, hf, eq⟩ := List.mem_map.mp h
    exact f.apart ((n.batch.same f hf).2.2.trans eq.symm)
  have vaultOutside : x.va.key ∉ z.images.map FullImage.key :=
    z.targets ▸ (fresh_vault_separated y).2
  exact (z.freshVaultEffect_iff hr hv frames hmatch ⟨suffix, horder⟩
    u v sg w lp sp env run hs faithful frame slots signedFrame raw childFrame).mpr
    ⟨FullImage.write_thread_frame frame writes suffixThread x.pa.key payerOutside,
      FullImage.write_thread_frame frame writes suffixThread x.va.key vaultOutside⟩

#print axioms Outputs.freshVaultPre_of_unpassed
#print axioms Outputs.freshVaultEffect_of_occurrences

end Nine.Input
end AspisE2E.PortH.L5.Sat
