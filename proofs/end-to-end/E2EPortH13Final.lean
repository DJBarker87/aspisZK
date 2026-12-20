import E2EPortH12Agree
import E2EPortHFinal

/-!
# E2EPortH13Final — Stage-2 agreement, real-host specialization, and world-`H` non-vacuity

TARGET: landing `1fe32599635` + asm-glue `18b083f6a59` + f16-hparam `fa0e6ea0913` + e2e-close
`373f4f1abf5` + f16-porth `cea6379772e`; QUICK prover translation, 32-bit wasm page; Pool
translation `AspisX2`.  Branch `codex/f16-porth-20261210` (job gm-q1porth2).

1. `verifierSuffixS_solana_iff`: equivalence of `VerifierSuffixS solanaSpec` and `VerifierSuffix`
   (the one stage-2 definition not `rfl`-equal because it routes through `sp.vr`).
2. Real-host specialization (`solanaSpec`): every real-host premise of stage 2 (`DoubleSpendRowsE2E`,
   `RootClassE2E`, `TxClassSharedE2E`, `FaithfulPoolVaultBundle`, `NativeVaultIxModelE2E`,
   `TxClassE2E`, `QueryAccountAll`) is an instance of its ported counterpart at `solanaSpec`.
   Thus `e2e_funds_theorem_native_closedS2` at `spOf := fun _ => solanaSpec` recovers the
   real-host headline without changing it.
3. World-`H` non-vacuity:
   * `oracle_ds_verifier_boundary_and_frame`: `DoubleSpendRowsE2ES (oracleSpec dc lc H)`'s
     `verifierBoundary` and `verifierFrame` fields are satisfiable outright (`VerifierAccepts :=
     fun _ _ _ => True`, `response := oracleInvoke dc lc H`, `verifier := idVerifierPost`).
   * `oracle_queryAccountAll_nonvacuous`: `∃ H, QueryAccountAllS (oracleSpec dc lc H) Q_P k …`
     is satisfiable outright for every campaign run `r`.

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
open AspisE2E.ForestBase AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
open AspisE2E.AsmGlue AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody AspisE2E.Assembly.DS
open AspisE2E.FaithfulVaultEffect AspisE2E.FaithfulJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustCampW2 AspisRefine.Stage2

/-! ## 1. Equivalence of `VerifierSuffixS solanaSpec` and `VerifierSuffix` -/

theorem verifierSuffixS_solana_iff {R : Type} (initial out : List (Entry R)) :
    AspisRefine.Pool.Combined30.PortS.VerifierSuffixS solanaSpec initial out ↔
      AspisRefine.Pool.Combined30.VerifierSuffix initial out := by
  unfold AspisRefine.Pool.Combined30.PortS.VerifierSuffixS AspisRefine.Pool.Combined30.VerifierSuffix
  constructor
  · rintro ⟨ix, infos, p, d, h, ho⟩
    refine ⟨ix, infos, p, d, ?_, ho⟩
    have h' : pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1
        () ix infos = _ := h
    unfold pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1 at h'
    obtain ⟨r, hr', he⟩ := bind_ok_inv _ _ _ h'
    have hrEq := congrArg Prod.fst (Result.ok_injective he)
    simp only at hrEq
    rw [hr', hrEq]
  · rintro ⟨ix, infos, p, d, h, ho⟩
    refine ⟨ix, infos, p, d, ?_, ho⟩
    show pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1
        () ix infos = _
    unfold pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1
    rw [h]
    exact bind_ok _ _

/-! ## 2. Real-host specialization at `solanaSpec` -/

def doubleSpendRows_toS {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (r : DoubleSpendRowsE2E pool token system cellBytes cellLamports) :
    AspisE2E.Assembly.DS.PortS.DoubleSpendRowsE2ES solanaSpec pool token system cellBytes cellLamports where
  systemId := r.systemId
  tokenId := r.tokenId
  hPoolNeSys := r.hPoolNeSys
  hPoolNeTok := r.hPoolNeTok
  eqRow := r.eqRow
  bytesRow := r.bytesRow
  clone := r.clone
  metas := r.metas
  builders := r.builders
  createExecute := r.createExecute
  createBoundary := r.createBoundary
  unsigned := r.unsigned
  signed := r.signed
  createMeta := r.createMeta
  allocateMeta := r.allocateMeta
  assignMeta := r.assignMeta
  transferMeta := r.transferMeta
  unsignedFrame := r.unsignedFrame
  signedFrame := r.signedFrame
  createFrame := r.createFrame
  VerifierAccepts := r.VerifierAccepts
  response := r.response
  verifier := r.verifier
  verifierBoundary := solanaSpec_boundary _ r.verifierBoundary
  verifierFrame := r.verifierFrame
  execute := r.execute
  boundary := r.boundary
  frame := r.frame
  writePost := r.writePost
  writeBoundary := r.writeBoundary
  writeFrame := r.writeFrame
  lamportPost := r.lamportPost
  lamportBoundary := r.lamportBoundary
  ownerRow := r.ownerRow
  hBorrowCarried := r.hBorrowCarried
  hLamportsCarried := r.hLamportsCarried

theorem rootClassE2E_toS {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState} {r : Execution21}
    (h : RootClassE2E pool cellBytes cellLamports createExecute u s v w lp r) :
    AspisE2E.AsmGlue.Class.PortS.RootClassE2ES solanaSpec pool cellBytes cellLamports
      createExecute u s v w lp r := by
  cases h with
  | poolRoot env _ hSucc hEp hAppend hCreateVis =>
    exact .poolRoot env r hSucc (entry_toS hEp) hAppend hCreateVis
  | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate =>
    exact .nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero (nestedPoolGate_toS pool body hGate)

theorem txClassSharedE2E_toS {pool sys : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState} {t : ObservedTransaction13}
    (h : TxClassSharedE2E pool sys cellBytes cellLamports createExecute u s v w lp t) :
    AspisE2E.AsmGlue.Class.PortS.TxClassSharedE2ES solanaSpec pool sys cellBytes cellLamports
      createExecute u s v w lp t := by
  cases h with
  | committed hC hPre hTh hRoots =>
    exact .committed hC hPre hTh (fun r hr => rootClassE2E_toS (hRoots r hr))
  | failed hF hRow => exact .failed hF hRow

def faithfulPoolVaultBundle_toS {env : InvocationSyscalls7}
    {program_id vaultKey : solana_pubkey.Pubkey} {rentMin : Nat}
    {accounts : Slice solana_account_info.AccountInfo} {instruction_data : Slice U8}
    {root : Execution21}
    (b : FaithfulPoolVaultBundle env program_id vaultKey rentMin accounts instruction_data root) :
    AspisE2E.FaithfulVaultEffect.PortS.FaithfulPoolVaultBundleS solanaSpec env program_id vaultKey
      rentMin accounts instruction_data root where
  u := b.u
  s := b.s
  v := b.v
  w := b.w
  lamportPost := b.lamportPost
  faithful33 := b.faithful33
  lamportBoundary := b.lamportBoundary
  writeFrame := b.writeFrame
  ownerRow := b.ownerRow
  eqRow := b.eqRow
  clone := b.clone
  metas := b.metas
  builders := b.builders
  createExecute := b.createExecute
  createBoundary := b.createBoundary
  createMeta := b.createMeta
  allocateMeta := b.allocateMeta
  assignMeta := b.assignMeta
  transferMeta := b.transferMeta
  unsignedFrame := b.unsignedFrame
  signedFrame := b.signedFrame
  createFrame := b.createFrame
  invoke := b.invoke
  verifierBoundary := solanaSpec_boundary b.invoke b.verifierBoundary
  verifierFrame := b.verifierFrame
  system := b.system
  token := b.token
  systemId := b.systemId
  tokenId := b.tokenId
  hPoolNeSys := b.hPoolNeSys
  hPoolNeTok := b.hPoolNeTok
  entryOwner := b.entryOwner
  cellBytes := b.cellBytes
  borrowCarried := b.borrowCarried
  entryData := b.entryData
  cellLamports := b.cellLamports
  entryLamports := b.entryLamports
  lamportsCarried := b.lamportsCarried
  hRentEq := b.hRentEq
  hDepositReadback := b.hDepositReadback

theorem runtimeMultiIxFaithfulIxModel_toS {H : Bytes → State}
    {program_id vaultKey : solana_pubkey.Pubkey} {rentMin : Nat} {e : Execution21}
    {runs : List (Submission Bytes State EntryContext Bool)}
    (h : RuntimeMultiIxFaithfulIxModel H program_id vaultKey rentMin e runs) :
    AspisE2E.FaithfulJoin.PortS.RuntimeMultiIxFaithfulIxModelS solanaSpec H program_id vaultKey
      rentMin e runs where
  hOutside := h.hOutside
  hPoolCall := fun hNo => by
    obtain ⟨accounts, data, hSucc, hOk, ⟨b⟩, hCpi⟩ := h.hPoolCall hNo
    exact ⟨accounts, data, hSucc, hOk, ⟨faithfulPoolVaultBundle_toS b⟩, hCpi⟩

theorem nativeVaultIxModelE2E_toS {H : Bytes → State}
    {program_id vaultKey : solana_pubkey.Pubkey} {rentMin : Nat}
    {t : ObservedTransaction13} {runs : List (Submission Bytes State EntryContext Bool)}
    (h : NativeVaultIxModelE2E H program_id vaultKey rentMin t runs) :
    AspisE2E.AsmGlue.Custody.PortS.NativeVaultIxModelE2ES solanaSpec H program_id vaultKey
      rentMin t runs where
  hRollback := h.hRollback
  hPreprocess := h.hPreprocess
  hIxs := fun hC e he => runtimeMultiIxFaithfulIxModel_toS (h.hIxs hC e he)

theorem txClassE2E_toS {H : Bytes → State} {pool sys : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    {natives : List NativeVaultSpec} {runs : List (Submission Bytes State EntryContext Bool)}
    {t : ObservedTransaction13}
    (h : TxClassE2E H pool sys cellBytes cellLamports createExecute u s v w lp natives runs t) :
    AspisE2E.AsmGlue.PortS.TxClassE2ES solanaSpec H pool sys cellBytes cellLamports
      createExecute u s v w lp natives runs t where
  shared := txClassSharedE2E_toS h.shared
  native := fun nv hnv => nativeVaultIxModelE2E_toS (h.native nv hnv)

theorem queryAccountAll_solana_iff (Q_P k Q_P_tot : Nat) :
    (∃ _ : Bytes → State, AspisE2E.PoolCostF.PortS.QueryAccountAllS solanaSpec Q_P k Q_P_tot) ↔
      AspisE2E.PoolCostF.QueryAccountAll Q_P k Q_P_tot := by
  rw [AspisE2E.PortH.Agreement2.QueryAccountAllS_solana]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => default, h⟩⟩

/-! ## 3. Non-vacuity of the stage-2 world-`H` fields -/

theorem verifierInvocation_true (resp : InvocationSemantics) :
    verifierInvocation (fun _ _ _ => True) resp = resp := by
  funext ix infos init
  unfold verifierInvocation
  conv_rhs => rw [← Aeneas.Std.bind_pure (resp ix infos init)]
  congr 1
  funext x
  cases x <;> simp

/-- `DoubleSpendRowsE2ES (oracleSpec dc lc H)`'s verifier boundary and frame fields are satisfiable
outright (no premise): `VerifierAccepts := fun _ _ _ => True`, `response := oracleInvoke dc lc H`,
`verifier := idVerifierPost`. -/
theorem oracle_ds_verifier_boundary_and_frame (dc : DataCells) (lc : LamportCells)
    (H : Bytes → State) :
    VRBoundary (oracleSpec dc lc H).vr
      (verifierInvocation (fun _ _ _ => True) (oracleInvoke dc lc H)) ∧
    AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation (fun _ _ _ => True) (oracleInvoke dc lc H)) idVerifierPost := by
  rw [verifierInvocation_true]
  exact oracle_boundary_and_frame dc lc H

/-- `QueryAccountAllS` at world `H` is satisfiable outright for every campaign run `r`. -/
theorem oracle_queryAccountAll_nonvacuous (dc : DataCells) (lc : LamportCells)
    (H : Bytes → State) {k : Nat} (r : AspisE2E.PoolCostF.CampaignRun k) (Q_P : Nat) :
    ∃ H', AspisE2E.PoolCostF.PortS.QueryAccountAllS (oracleSpec dc lc H') Q_P k
      (AspisE2E.PoolCostF.PortS.CampaignRun.reductionQueriesS (oracleSpec dc lc H) r Q_P) :=
  ⟨H, r, le_refl _⟩

#print axioms verifierSuffixS_solana_iff
#print axioms doubleSpendRows_toS
#print axioms txClassE2E_toS
#print axioms queryAccountAll_solana_iff
#print axioms oracle_ds_verifier_boundary_and_frame
#print axioms oracle_queryAccountAll_nonvacuous
#print axioms AspisE2E.Assembly.DS.PortS.DoubleSpendRowsE2ES.nodup
#print axioms AspisE2E.FaithfulJoin.PortS.multiIx33_seq_exhaust_and_solvencyS
#print axioms AspisE2E.PoolCostF.PortS.QueryAccountAllS.bound

end AspisE2E.PortH
