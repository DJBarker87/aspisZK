import E2EPortHL5NightVaultEffect
import E2EPortHL5NightVaultAuthority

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

namespace Nine.Input
variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

private theorem fresh_vault_writable {bytes : alloc.vec.Vec U8} {key : PK}
    (hw : instructionWritable (n.batch.vaultIx x.va.key bytes) key) :
    key = x.pa.key ∨ key = x.va.key := by
  obtain ⟨accountMeta, hm, hk, _⟩ := hw
  change accountMeta ∈ (n.batch.vaultIx x.va.key bytes).accounts.val at hm
  rw [(fresh_vault_signer_requests (x := x) bytes).1] at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact Or.inl hk.symm
  · have he := List.mem_singleton.mp hm
    rw [he] at hk
    exact Or.inr hk.symm

/-- Once the two CPI frames are justified, equality with the shared effect
is equivalent to preservation of the two writable records between the
reached child's return and the root's return. -/
theorem Outputs.freshVaultEffect_iff (z : Outputs y)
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
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame sg)
    (raw : solana_program.program.invoke_signed (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) (seedArgs (vaultSeeds x.masterRef bump)) = .ok (.Ok ()))
    (childFrame : let child := freshVaultChild (x := x) frames bump bytes minimum
      ∀ key, ¬ instructionWritable (n.batch.vaultIx x.va.key bytes) key →
        child.post key = child.pre key) :
    let child := freshVaultChild (x := x) frames bump bytes minimum
    child.post = sg (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (seedArgs (vaultSeeds x.masterRef bump)) child.pre ↔
    x.root.post x.pa.key = child.post x.pa.key ∧ x.root.post x.va.key = child.post x.va.key := by
  dsimp only
  have payerOutside : x.pa.key ∉ z.images.map FullImage.key := by
    rw [z.targets, x.paKey]
    intro h
    obtain ⟨f, hm, he⟩ := List.mem_map.mp h
    exact f.apart ((n.batch.same f hm).2.2.trans he.symm)
  have vaultOutside : x.va.key ∉ z.images.map FullImage.key :=
    z.targets ▸ (fresh_vault_separated y).2
  have atKey := z.freshVaultEffectAtUnwritten hr hv frames hmatch horder
    u v sg w lp sp env run hs faithful frame slots
  have payer := atKey x.pa.key payerOutside
  have vault := atKey x.va.key vaultOutside
  constructor
  · intro effect
    rw [effect]
    exact ⟨payer, vault⟩
  · rintro ⟨hp, hvault⟩
    funext key
    by_cases writable : instructionWritable (n.batch.vaultIx x.va.key bytes) key
    · rcases fresh_vault_writable writable with rfl | rfl
      · exact hp.symm.trans payer
      · exact hvault.symm.trans vault
    · exact (childFrame key writable).trans (signedFrame _ _ _ _ raw key writable).symm

#print axioms Outputs.freshVaultEffect_iff

end Nine.Input
end AspisE2E.PortH.L5.Sat
