import E2EPortHL5NightVaultPost

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1 AspisRefine.NativeSol AspisRefine.PoolHash3
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisX2.PortS AspisRefine.State.MarkerFold33 AspisRefine.State.Log5
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.G3 AspisE2E.PortH.M1

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

private theorem finish_step {R A : Type} (a : A) (s : List (Entry32 R)) :
    (liftM (ok a) : Trace32 R A) s = .ok (a, s) := by
  change plain32 (ok a) s = _
  simp only [plain32, bind_ok]

private theorem step {R A B : Type} (a : A) (f : A → Trace32 R B) (s : List (Entry32 R)) :
    (do let b ← liftM (ok a); f b) s = f a s := by
  change (do let (c, u) ← plain32 (ok a) s; f c u) = _
  simp only [plain32, bind_tc_eq, bind_ok]

private theorem run_step {R A B : Type} (m : Trace32 R A) (f : A → Trace32 R B) (s t : List (Entry32 R))
    (a : A) (hm : m s = .ok (a, t)) :
    (do let b ← m; f b) s = f a t := by
  change (do let (c, u) ← m s; f c u) = _
  simp only [hm, bind_tc_eq, bind_ok]


/-- Lift the checked initializer run through dispatch without another assumed
equation for the entrypoint log. -/
theorem process_of_initialize (sp : TerminalSpec) (env : InvocationSyscalls7)
    (outer : Outputs.Outer (x := x) (data := data) env)
    {log : List (Entry RS)}
    (init : initializeTrace solana n.pool x.accounts data x.rent () [] = .ok ((.Ok (), ()), log)) :
    processTraceAt7S (sp := sp) env n.pool x.accounts data [] =
      .ok (.Ok (), log.map liftEntry30) := by
  obtain ⟨height, hh, htop⟩ := outer.top
  have ht : processor.require_transaction_level_invocation_v1 height = .ok (.Ok ()) := by
    simp [processor.require_transaction_level_invocation_v1, htop, bind_ok]
  have tag := Outputs.cut env outer
  have magic : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) Outputs.initTag () =
        .ok Outputs.initTag.to_slice := rfl
  have lifted : initializeTrace32 solana n.pool x.accounts data x.rent () [] =
      .ok ((.Ok (), ()), log.map liftEntry30) := by
    simp only [initializeTrace32, liftTrace30, init, bind_ok, List.nil_append]
    rfl
  have dispatch : dispatchTraceAt7S sp env n.pool x.accounts data [] =
      .ok (.Ok (.Ok ()), log.map liftEntry30) := by
    unfold Outputs.initTag at tag magic
    simp only [dispatchTraceAt7S, tag, magic, step, byte_slice_eq3, decide_true, ↓reduceIte,
      outer.rent, core.result.Result.Insts.CoreOpsTry.branch]
    rw [run_step _ _ _ _ _ lifted]
    apply finish_step
  simp only [processTraceAt7S, lift, step, outer.clear, hh, ht,
    core.result.Result.Insts.CoreOpsTry.branch, Outputs.len env outer, ↓reduceIte]
  rw [run_step _ _ _ _ _ dispatch]
  apply finish_step

/-- At one matched successful native initializer root, carry the fresh vault
copy and the total ten-create debit to the root endpoint. -/
theorem Outputs.freshVaultEndpoint (z : Outputs y)
    {atom invoke} {ix accounts signers before after success body}
    (hr : x.root = .call ix accounts signers before after success body)
    (hv : x.root.Valid atom invoke)
    (frames : InvokeRecord RS → FrameData) {bump : U8} {bytes : alloc.vec.Vec U8} {minimum : U64}
    (hmatch : rootChildren x.root =
      (invokes (z.freshVaultLog bump bytes minimum)).map (frameInvoke frames))
    (horder : ∃ suffix, directSteps body = directCalls22 body ++ suffix)
    (u v : InvocationPostState) (sg : SignedInvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) (sp : TerminalSpec) (env : InvocationSyscalls7)
    (outer : Outputs.Outer (x := x) (data := data) env)
    (init : initializeTrace solana n.pool x.accounts data x.rent () [] =
      .ok ((.Ok (), ()), z.freshVaultLog bump bytes minimum))
    (hs : x.root.RootSuccess)
    (faithful : RuntimeFaithfulPool33S sp env n.pool x.accounts data u sg v w lp x.root)
    (frame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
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
        n.batch.vaultInstructionBalance x.va.key bytes child.pre ∧
      child.post = sg (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
        (seedArgs (vaultSeeds x.masterRef bump)) child.pre) :
    let funding := core.cmp.impls.OrdU64.max minimum 1#u64
    (freshVaultChild (x := x) frames bump bytes minimum).pre x.va.key = empty n.sys ∧
    x.root.post x.va.key = vaultCopy n.pool funding ∧
    minimum.val ≤ (x.root.post x.va.key).copied_lamports.val ∧
    (x.root.post n.payer).copied_lamports.val + funding.val + cost n.jobs = n.budget.val := by
  have run := process_of_initialize sp env outer init
  obtain ⟨hVault, hPayer⟩ := z.freshVaultPost hr hv frames hmatch horder u v sg w lp sp env run
    hs faithful frame (fun i f hi reached => (slots i f hi reached).2.1)
    (fun reached => (vaultLocal reached).2.2)
  obtain ⟨_, hEmpty, hCopy, hRent, hDebit⟩ := z.freshVaultPayment hr hv frames hmatch horder
    sg u systemRow owner zero noBytes slots vaultReadback
    (fun reached => ⟨(vaultLocal reached).1, (vaultLocal reached).2.1⟩)
  rw [hVault, hPayer]
  exact ⟨hEmpty, hCopy, hRent, hDebit⟩

#print axioms process_of_initialize
#print axioms Outputs.freshVaultEndpoint

end AspisE2E.PortH.L5.Sat.Nine.Input
