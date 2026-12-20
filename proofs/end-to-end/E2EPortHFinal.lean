import E2EPortH5Agree
import E2EPortHGate

/-!
# E2EPortHFinal — M-F1-6 at every oracle `H`, and the native headline with no real-host M-F1-6 premise

TARGET: landing `1fe32599635` + asm-glue `18b083f6a59` + f16-hparam `fa0e6ea0913` + e2e-close
`373f4f1abf5`; QUICK prover translation, 32-bit wasm page; Pool translation `AspisX2`.
Branch `codex/f16-porth-20261210`.

1. The real-host M-F1-6 premise bundle is the `solanaSpec` instance of the ported one
   (`f16_toS`: every `F16SequenceHyps` gives `F16SequenceHypsS solanaSpec`), so the port generalises
   M-F1-6 and does not change it at the deployed runtime.
2. At world `H` (`oracleSpec dc lc H`) the entrypoint premise of every Pool root is e2e-close's `ProcAtH`
   (`procAtH_of_entry`), and every committed Pool terminal root of a master's sequence makes an
   ACCEPTED world-`H` verifier call that carries its request (`master_terminals_accepted`): the
   acceptance content of `hSubmitted` for the root's own call is a consequence of `hF16` at `H`.
3. `e2e_funds_theorem_native_porth`: e2e-close's closed native headline with each master's M-F1-6
   premise at the oracle spec of the world (`MasterLedgerH dc lc`), no premise at the real host.

No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Payment AspisRefine.Pool
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.State.Fold8
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisSequenceInvariants.NativeBounds32
open AspisE2E.ForestBase AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary

/-! ## 1. The real-host premise bundle is the `solanaSpec` instance -/

theorem readonlySuffixS_solana_iff {R : Type} (initial out : List (Entry R)) :
    AspisRefine.State.MarkerFold33.PortS.ReadonlySuffixS solanaSpec initial out ↔
      AspisRefine.State.MarkerFold33.ReadonlySuffix initial out := by
  unfold AspisRefine.State.MarkerFold33.PortS.ReadonlySuffixS AspisRefine.State.MarkerFold33.ReadonlySuffix
  constructor
  · rintro ⟨ix, infos, p, d, h, ho, hr⟩
    refine ⟨ix, infos, p, d, ?_, ho, hr⟩
    have h' : pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1
        () ix infos = _ := h
    unfold pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1 at h'
    obtain ⟨r, hr', he⟩ := bind_ok_inv _ _ _ h'
    have hrEq := congrArg Prod.fst (Result.ok_injective he)
    simp only at hrEq
    rw [hr', hrEq]
  · rintro ⟨ix, infos, p, d, h, ho, hr⟩
    refine ⟨ix, infos, p, d, ?_, ho, hr⟩
    show pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1
        () ix infos = _
    unfold pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1
    rw [h]
    exact bind_ok _ _

theorem nestedPoolGate_toS (pool : solana_pubkey.Pubkey) :
    ∀ t : Execution21, NestedPoolGate pool t → AspisE2E.ForestBase.PortS.NestedPoolGateS solanaSpec pool t
  | .atom _ _, _ => by unfold AspisE2E.ForestBase.PortS.NestedPoolGateS; trivial
  | .seq x y, h => by
    unfold NestedPoolGate at h
    unfold AspisE2E.ForestBase.PortS.NestedPoolGateS
    exact ⟨nestedPoolGate_toS pool x h.1, nestedPoolGate_toS pool y h.2⟩
  | .call ix infos sg b a s body, h => by
    unfold NestedPoolGate at h
    unfold AspisE2E.ForestBase.PortS.NestedPoolGateS
    exact ⟨fun hP => h.1 hP, nestedPoolGate_toS pool body h.2⟩

/-- The nested-Pool gate copy at the deployed runtime is the original gate. -/
theorem nestedPoolGateS_solana_iff (pool : solana_pubkey.Pubkey) (t : Execution21) :
    AspisE2E.ForestBase.PortS.NestedPoolGateS solanaSpec pool t ↔ NestedPoolGate pool t :=
  ⟨nestedPoolGateS_orig pool t, nestedPoolGate_toS pool t⟩

theorem entry_toS {env : InvocationSyscalls7} {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState} {root : Execution21}
    (h : PoolRootEntrypointF16 env pool cellBytes cellLamports u s v w lp root) :
    AspisE2E.CheckpointRoots.PortS.PoolRootEntrypointF16S solanaSpec env pool cellBytes cellLamports
      u s v w lp root := by
  cases h with
  | mk ix infos sg b a ok body hEq hProg hProc hFaith hBounds hEO hED hEL =>
    exact .mk ix infos sg b a ok body hEq hProg hProc hFaith hBounds hEO hED hEL

theorem rootClass_toS {pool : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState} {r : Execution21}
    (h : RootClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
      pool cellBytes cellLamports u s v w lp r) :
    AspisE2E.CheckpointRoots.PortS.RootClassF16PS solanaSpec
      (fun env r' => AspisE2E.LeafTreeCore.PortS.TerminalRootAppendSoundS solanaSpec env pool masterBytes r')
      pool cellBytes cellLamports u s v w lp r := by
  cases h with
  | poolRoot env _ hSucc hEp hExtra => exact .poolRoot env _ hSucc (entry_toS hEp) hExtra
  | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate =>
    exact .nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero (nestedPoolGate_toS pool body hGate)

theorem txClass_toS {pool sys : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    {t : ObservedTransaction13}
    (h : TxClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
      pool sys cellBytes cellLamports u s v w lp t) :
    AspisE2E.CheckpointRoots.PortS.TxClassF16PS solanaSpec
      (fun env r' => AspisE2E.LeafTreeCore.PortS.TerminalRootAppendSoundS solanaSpec env pool masterBytes r')
      pool sys cellBytes cellLamports u s v w lp t := by
  cases h with
  | committed hC hP hT hRoots => exact .committed hC hP hT (fun r hr => rootClass_toS (hRoots r hr))
  | failed hF hRow => exact .failed hF hRow

/-- **The real-host M-F1-6 premise bundle is the `solanaSpec` instance of the ported bundle.** -/
def f16_toS {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHyps pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    AspisE2E.F16BoundCorollary.PortS.F16SequenceHypsS solanaSpec pool token system master masterBytes
      cellBytes cellLamports initTx rest before after where
  hMasterBytes := h.hMasterBytes
  eqRow := h.eqRow
  bytesRow := h.bytesRow
  boxFromVec := h.boxFromVec
  clone := h.clone
  metas := h.metas
  createExecute := h.createExecute
  createBoundary := h.createBoundary
  createMeta := h.createMeta
  allocateMeta := h.allocateMeta
  assignMeta := h.assignMeta
  transferMeta := h.transferMeta
  invoke := h.invoke
  verifierBoundary := solanaSpec_boundary h.invoke h.verifierBoundary
  carried := h.carried
  lamportsCarried := h.lamportsCarried
  builders := h.builders
  systemId := h.systemId
  tokenId := h.tokenId
  hPoolNeSys := h.hPoolNeSys
  hPoolNeTok := h.hPoolNeTok
  u := h.u
  s := h.s
  v := h.v
  w := h.w
  lamportPost := h.lamportPost
  ownerRow := h.ownerRow
  zeroAssign := h.zeroAssign
  unsignedFrame := h.unsignedFrame
  signedFrame := h.signedFrame
  createFrame := h.createFrame
  verifierFrame := h.verifierFrame
  writeData := h.writeData
  writeFrame := h.writeFrame
  lamportBoundary := h.lamportBoundary
  hSeq := h.hSeq
  hClean := h.hClean
  initRoot := h.initRoot
  initTail := h.initTail
  hInitCommitted := h.hInitCommitted
  hInitPreprocess := h.hInitPreprocess
  hInitInsts := h.hInitInsts
  hInitThread := h.hInitThread
  initEnv := h.initEnv
  initIx := h.initIx
  initInfos := h.initInfos
  initSg := h.initSg
  initB := h.initB
  initA := h.initA
  initOk := h.initOk
  initBody := h.initBody
  hInitEq := h.hInitEq
  hInitProg := h.hInitProg
  hInitSucc := h.hInitSucc
  hInitProc := h.hInitProc
  hInitFaith := h.hInitFaith
  hInitBounds := h.hInitBounds
  hInitMagic := h.hInitMagic
  hInitCopy := h.hInitCopy
  hInitMasterKey := h.hInitMasterKey
  hInitTailRoots := fun r hr => rootClass_toS (h.hInitTailRoots r hr)
  hRestClass := fun t ht => txClass_toS (h.hRestClass t ht)

/-! ## 2. World `H` -/

/-- M-F1-6's premise bundle at world `H`. -/
abbrev F16SequenceHypsH (dc : DataCells) (lc : LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) :=
  AspisE2E.F16BoundCorollary.PortS.F16SequenceHypsS (oracleSpec dc lc H)

/-- A master's ledger record with its M-F1-6 premise bundle at every world `H`. -/
abbrev MasterLedgerH (dc : DataCells) (lc : LamportCells) :=
  AspisE2E.AsmGlue.PortS.MasterLedgerS (oracleSpec dc lc)

/-- At world `H` the entrypoint premise of a Pool root is e2e-close's `ProcAtH`. -/
theorem procAtH_of_entry {dc : DataCells} {lc : LamportCells}
    {H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State}
    {env : InvocationSyscalls7} {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (h : AspisE2E.CheckpointRoots.PortS.PoolRootEntrypointF16S (oracleSpec dc lc H) env pool
      cellBytes cellLamports u s v w lp (.call ix infos sg b a ok body)) :
    AspisE2E.OracleRow.ProcAtH dc lc H env pool infos ix.data.slice := by
  cases h with
  | mk ix' infos' sg' b' a' ok' body' hEq hProg hProc hFaith hBounds hEO hED hEL =>
    cases hEq
    unfold AspisE2E.OracleRow.ProcAtH
    rw [← oracleSpec_host]
    exact hProc

/-- A Pool terminal root classified at world `H` makes an accepted world-`H` verifier call that carries
its request (derived from its entrypoint premise; no identification premise involved). -/
theorem rootClass_terminal_accepted {dc : DataCells} {lc : LamportCells}
    {H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State}
    {poolExtra : InvocationSyscalls7 → Execution21 → Prop} {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (hR : AspisE2E.CheckpointRoots.PortS.RootClassF16PS (oracleSpec dc lc H) poolExtra pool
      cellBytes cellLamports u s v w lp (.call ix infos sg b a ok body))
    (hProg : ix.program_id = pool) {inputs : pair_forest.TerminalInputsV1}
    (hL : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)) :
    ∃ c, AspisE2E.Close.RequestSubmittedAt H inputs.request c := by
  cases hR with
  | poolRoot env _ _ hEp _ =>
    have hP := procAtH_of_entry hEp
    obtain ⟨inputs', c, hL', hc⟩ := AspisE2E.Close.requestSubmittedAt_of_procAtH dc lc H env pool infos
      ix.data.slice hP (AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hL)
    have hi : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hL'.symm.trans hL))
    subst hi
    exact ⟨c, hc⟩
  | nonPoolRoot _ _ _ _ _ _ _ hNe _ _ _ _ _ => exact absurd hProg hNe

/-- **Acceptance half, derived.**  For a master whose M-F1-6 premise holds at world `H`, every committed
Pool terminal root of its sequence makes an accepted world-`H` verifier call that carries its request. -/
theorem master_terminals_accepted {dc : DataCells} {lc : LamportCells}
    {pool token system : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (L : MasterLedgerH dc lc pool token system cellBytes cellLamports)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) :
    ∀ t ∈ L.initTx H :: L.rest H, t.1.committed = true →
      ∀ ix infos sg b a ok body, Execution21.call ix infos sg b a ok body ∈ t.1.instructions →
        ix.program_id = pool →
        ∀ inputs : pair_forest.TerminalInputsV1,
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
          ∃ c, AspisE2E.Close.RequestSubmittedAt H inputs.request c := by
  intro t ht hC ix infos sg b a ok body hmem hProg inputs hL
  have h := L.hF16 H
  rcases List.mem_cons.mp ht with rfl | htr
  · rw [h.hInitInsts] at hmem
    rcases List.mem_cons.mp hmem with hEq | hTail
    · exfalso
      have hIx : ix = h.initIx := by
        have := h.hInitEq.symm.trans hEq.symm
        cases this; rfl
      have hMagT := AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hL
      rw [hIx, h.hInitMagic] at hMagT
      have hByte2 := congrArg (fun l => l[2]?) hMagT
      simp at hByte2
    · exact rootClass_terminal_accepted (h.hInitTailRoots _ hTail) hProg hL
  · cases h.hRestClass t htr with
    | failed hF _ => rw [hF] at hC; cases hC
    | committed _ _ _ hRoots => exact rootClass_terminal_accepted (hRoots _ hmem) hProg hL

/-! ## 3. Satisfiability of the new boundary fields at world `H` -/

/-- The SDK-boundary field and the verifier frame field of the world-`H` bundle are satisfiable
outright: `invoke := oracleInvoke dc lc H` and the identity verifier post-state. -/
theorem oracle_boundary_and_frame (dc : DataCells) (lc : LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) :
    VRBoundary (oracleSpec dc lc H).vr (oracleInvoke dc lc H) ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame (oracleInvoke dc lc H) idVerifierPost :=
  ⟨oracleSpec_boundary dc lc H, idVerifierPost_frame _⟩

#print axioms readonlySuffixS_solana_iff
#print axioms nestedPoolGateS_solana_iff
#print axioms f16_toS
#print axioms procAtH_of_entry
#print axioms master_terminals_accepted
#print axioms oracle_boundary_and_frame
#print axioms AspisE2E.F16BoundCorollary.PortS.checkpoint_tree_sequence_invariant_boundS
#print axioms AspisE2E.PoolLedgerRefinement.PortS.pool_authentic_anchors_refinesS
#print axioms AspisE2E.LeafProvenance.PortS.terminal_preserves_tree_invS
#print axioms AspisE2E.AsmGlue.PortS.campaign_conservation_multi_master_relativeS

end AspisE2E.PortH
