import E2ESplTheoremA5
import E2ETheoremB6

/-!
# E2ESplTheoremB6 — Theorem B6-SPL: Unified Synchronised End-to-End Soundness for SPL Token Pools

Extends `theoremB6_unified` and `theoremB6_inMemory` (`E2ETheoremB6.lean`, left untouched) from
native SOL vaults to **legacy SPL Token vaults** on the same frozen HVZK release pin
(`1b85fbcc301`), with the same event structure, shared SHA-256 budget `Q = b.work + honestCallShaCap * b.calls`,
verifier invocation cap `kV = b.submissions`, Poseidon2 collision budgets `Q_P_f1` and `Q_P_theft`,
and exact sharp/legacy bounds (`b6SharpBound`, `b5ExactBound`, `b5D4Bound`).

## Exact Differences from Native-SOL `theoremB6_unified`

- Replaces `natives : List NativeVaultSpec`, `hNatRent`, `hNatInit`, and `PreprocessFeePayerOwnerRow`
  by `spls : List SplVaultSpec`, `hSplValid : ∀ sv ∈ spls, SplVaultSpecValid pool token system sv`, and
  `hSplInit : ∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc, ∀ sv ∈ spls, ∀ H,
    SplVaultShape token sv (initialState i seeds rc H)`.
- Instantiates `AdoptedTxRows` with `natives := []` (native SOL vault rows are not needed for SPL;
  `preprocess13` already preserves `copied_owner` and `copied_data` for every `token`-owned account).
- Adds the five **ADOPTED (owner, 20 Dec 2026)** SPL runtime rows (scope: legacy Tokenkeg only,
  `SPL3-S1` SHA-256 PDA non-collision, `SPL3-S2` four pre-genesis deployment premises on
  `*_from_as8i_genesis`; documented in `docs/end-to-end/SPL-ROWS-PROPOSED.md` with exact
  `solana-program/token` and Agave citations):
  1. **SPL-R1**: `SignedCopyTwoCpiReadbackRow32` on committed Pool roots in `campTxs`;
  2. **SPL-R2**: `TokenCpiOwnerWriteRow` (narrowed to System CPIs);
  3. **SPL-R3**: `SplTokenProgramPoolCpiRow` (narrowed legacy `Tokenkeg` semantics on Pool CPIs);
  4. **SPL-R4**: `NonPoolSplTokenCustodyRow` on committed roots in `campTxs`;
  5. **SPL-R5**: `RootPdaNonSignerRow` on committed roots in `campTxs`.
- Replaces `TheoremA3Bad` by `TheoremA3BadSpl` (combining `UnauthenticatedRootHistory`,
  `SameNoteDoubleSpend`, and `UnearnedSplPayout` with M-F2-7 payout binding to `splPaid`), and
  preserves the identical F2 honest-note-theft event `poolTheftWin` and explicit non-adopted prover
  allocation premise `hAlloc : HonestProverAllocSucceeds` (owner 16 & 19 Dec 2026).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.Spl

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Combined32 AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisR1 OraclePortStoredExperimentC4 SpendRelation AspisWideTower CompPoly
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.AsmGlue.Custody
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha (ShaCall ShaHistory ShaFrame TerminalCall canonicalShaCampaign replayAdversary)
open AspisE2E.PortH.G1 AspisE2E.PortH.G3
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime
open AspisE2E.DriverReplay (project)
open AspisE2E.Bounded
open AspisE2E.Adopted20261219
open AspisE2E.TheoremA
open AspisE2E.TheoremB2Repair
open AspisE2E.TheoremB3 (toHonestProg callReceiptContext extractedPoolCalls)
open AspisE2E.TheoremB4
open AspisE2E.TheoremB5
open AspisE2E.TheoremB6
open AspisE2E.TheoremB6AbortCapped
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2WitnessIdeal (KDFRandomOracle realKDF)
open AspisE2E.F2Keyed
open AspisE2E.F2Night (traceInputKey)
open AspisE2E.F2Morning (traceMaskSalts PreparedWalletPlan)
open AspisE2E.F2Morning.Driver (OwnDriver)
open AspisE2E.HKDFKeyIndep (HKDFKeyIndependence epsSha256Prf idealKeyProduct pushLaw)
open AspisE2E.F2Average AspisE2E.F2Morning.Probe
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure PTOP.R2L.FixWrap
open PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.AspisPrivacyCertificate50P (PC50)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem ManySpend.RrFix
open ManySpend.RrFinalM2 (tableLawExp)
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRREnv AspisRROwnFree AspisRRIdxGame AspisRRIdxFinal
open AspisRRPage AspisRRFastDec AspisRRPageOut AspisRRPageOut2Call AspisRRPageOut3Call AspisRRPageOut3Final7

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal compiledRow
  compactProofVecOfPublication Finset.univ Fintype.card Finset.biUnion idxTableCarrier
  realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
  MultiTable.provider MultiRpl.provider restoreView witnessPacket
  campaignEscapes Law.sigmaD AspisE2E.HKDFKeyIndep.uniformKeys idealKeyProduct pushLaw
  observeTheftPkProbeQAlg5 observeTheftCollisionStrategy5 observeCommonLaw

private theorem listExpect_mono_b6_spl {T : Type} (ws : List (T × ℚ))
    (hnn : ∀ p ∈ ws, 0 ≤ p.2) (f g : T → ℚ) (h : ∀ x, f x ≤ g x) :
    (ws.map fun p => p.2 * f p.1).sum ≤ (ws.map fun p => p.2 * g p.1).sum := by
  induction ws with
  | nil => exact le_rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h p.1) (hnn p List.mem_cons_self))
      (ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq)))

private theorem expectation_mono_b6_spl {T : Type} (L : Law T) (f g : T → ℚ) (h : ∀ x, f x ≤ g x) :
    expectation L f ≤ expectation L g :=
  listExpect_mono_b6_spl L.weights (fun p hp => L.nonnegative p hp) f g h

private theorem law_mass_eq_expectation_b6_spl {T : Type} (L : Law T) (P : T → Prop) :
    L.mass P = expectation L (fun x => if P x then (1 : ℚ) else 0) := by
  have hsum : ∀ ws : List (T × ℚ),
      (ws.map fun p => if P p.1 then p.2 else 0).sum =
      (ws.map fun p => p.2 * if P p.1 then (1 : ℚ) else 0).sum := by
    intro ws
    induction ws with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases hP : P p.1 <;> simp [hP]
  exact hsum L.weights

private theorem uploadSeedLaw_mass_mono_on_real6_spl
    {F E_f : Type} [Field F] [Field E_f] [Fintype F] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : Nat}
    {P : Fin m → V1Close.PublicProtocol pivot F E_f}
    {D : Finset Bytes} {n : Nat}
    {rest : MultiCampaign.Rest P} {base program : Fin n → State}
    {E1 E2 : UploadSeedSample n (MultiRpl.Seed P) → Prop}
    (h : ∀ (seeds : Fin n → Fin 8 → Seed32) (H : Bytes → State) (rc : Fin n → PC50),
      E1 (seeds, rc, drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc) →
      E2 (seeds, rc, drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc)) :
    (uploadSeedLaw P D n rest base program).mass E1 ≤
      (uploadSeedLaw P D n rest base program).mass E2 := by
  rw [law_mass_eq_expectation_b6_spl, law_mass_eq_expectation_b6_spl]
  unfold uploadSeedLaw
  rw [expectation_bind, expectation_bind]
  apply expectation_mono_b6_spl
  intro seeds
  rw [expectation_bind, expectation_bind]
  apply expectation_mono_b6_spl
  intro H
  rw [expectation_push, expectation_push]
  apply expectation_mono_b6_spl
  intro rc
  by_cases h1 : E1 (seeds, rc, drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc)
  · simp [h1, h seeds H rc h1]
  · by_cases h2 : E2 (seeds, rc, drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc)
    · simp [h1, h2]
    · simp [h1, h2]

private theorem mean_mono_b6_spl {α : Type} [Fintype α] (f g : α → ℚ) (h : ∀ a, f a ≤ g a) :
    AspisV8R19.OracleResampling.mean f ≤ AspisV8R19.OracleResampling.mean g := by
  unfold AspisV8R19.OracleResampling.mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

private theorem tableLawExp_mono_b6_spl {T : Type} (law : Law T) (f g : T → ℚ)
    (h : ∀ x ∈ law.weights.map Prod.fst, f x ≤ g x) :
    tableLawExp law f ≤ tableLawExp law g := by
  have hsum : ∀ ws : List (T × ℚ), (∀ p ∈ ws, 0 ≤ p.2) → (∀ p ∈ ws, f p.1 ≤ g p.1) →
      (ws.map fun p => p.2 * f p.1).sum ≤ (ws.map fun p => p.2 * g p.1).sum := by
    intro ws
    induction ws with
    | nil => intro _ _; exact le_rfl
    | cons p rest ih =>
      intro hnn hfg
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hfg p List.mem_cons_self) (hnn p List.mem_cons_self))
        (ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
          (fun q hq => hfg q (List.mem_cons_of_mem _ hq)))
  exact hsum law.weights (fun p hp => law.nonnegative p hp)
    (fun p hp => h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-- **Theorem B6-SPL (Unified Synchronised End-to-End Soundness for Legacy SPL Token Pools)**:
Extends `theoremB6_unified` to SPL Token vaults on the frozen HVZK release pin `1b85fbcc301`
with the same failure-event structure, shared SHA-256 budget `Q`, verifier cap `kV`, Poseidon2
collision budgets `Q_P_f1` / `Q_P_theft`, and exact sharp/legacy bounds (`b6SharpBound`,
`b5ExactBound`, `b5D4Bound`). Uses the five **ADOPTED (owner, 20 Dec 2026)** SPL runtime
rows (`SignedCopyTwoCpiReadbackRow32`, `TokenCpiOwnerWriteRow`, `SplTokenProgramPoolCpiRow`,
`NonPoolSplTokenCustodyRow`, `RootPdaNonSignerRow`; scope: legacy Tokenkeg only, `SPL3-S1`) plus
the explicit non-adopted prover allocation premise `hAlloc : HonestProverAllocSucceeds`. -/
theorem theoremB6_SPL_unified
    {Base I S_pre S_st UA W ViewAux Aux : Type}
    (NU : Nat)
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (hBox8 : StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12)
    (deployState : PhysicalAccountState)
    (spls : List SplVaultSpec)
    (Phi_real : Law I) (baseLaw : Law Base)
    (mkI : Base × (Fin NU → Key) → I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key)
    (extra : I → List (Key × Key))
    (nNotes : Nat)
    (view : Fin NU → I → ViewAux)
    (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan)
    (aux : I → Aux)
    (preSelect : I → S_pre → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (preStep : I → S_pre → (c : ShaCall Unit) → c.Answer → S_pre)
    (sPre0 : I → S_pre)
    (nPre nCamp : Nat) (padding : EntryContext)
    (runner : I → CampaignValidatorRunner pool)
    (rootEnv : I → (Bytes → State) → Execution21 → InvocationSyscalls7)
    (stStore : StateOnlyMaskNonceStore S_st) (seen : S_st → Finset State)
    (availState : S_st → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S_st) (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (zRow : ZeroizingArray32Row)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    -- Explicit premise, not adopted (owner 19 Dec 2026); exact finite prover allocations up to 16 MiB (16,777,216 B):
    (hAlloc : HonestProverAllocSucceeds)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (AspisWideTower.WideExact × AspisWideTower.WideExact) →
      Option (CompPoly.CBivariate AspisWideTower.WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (uadv : List TypedPublic → Aux → UnifiedAdversary4 W)
    (b : Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (base program : I → Fin b.calls → State)
    (t Q_hkdf QA Q_P_adv Q_P_hon : Nat) :
    let Q_P_f1_ext : Nat := Q_P_adv + Q_P_hon + 64 * (nPre + nCamp) + 8000 * (nPre + nCamp)
    let Q_P_f1 : Nat := poseidonBudgetF1B5 Q_P_adv Q_P_hon nPre nCamp
    let Q_P_theft_ext : Nat := Q_P_adv + Q_P_hon + 8000 * b.submissions
    let Q_P_theft : Nat := poseidonBudgetTheftB5 Q_P_adv Q_P_hon NU nNotes b.submissions
    let Q : Nat := b.work + honestCallShaCap * b.calls
    let kV : Nat := b.submissions
    let Phi_ideal := pushLaw (idealKeyProduct baseLaw NU) mkI
    let inSupp := fun i : I => i ∈ Phi_ideal.weights.map Prod.fst ∨ i ∈ Phi_real.weights.map Prod.fst
    let own := fun xs a o c x w => (ownDrv xs a o c x w).sha realKDF
    let fullAdv : I → UnifiedAdversary4 W := fun i =>
      UnifiedAdversary4.withPreHistory (preSelect i) (preStep i) nPre (sPre0 i) []
        (uadv (publicSchedule (sched i)) (aux i))
    let fullDrv : I → OwnDriver W EntryContext Unit := fun i =>
      toOwnDriver6 dc lc padding (fullAdv i)
    let rngCap := rngCapOf5 avail
    let select := fun (i : I) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      UnifiedAdversary4.select4 (sched i) (hnonempty i) rngCap (aCap fullAttemptAvail5)
        ioOk ioNext (base i) (program i) seeds rc (own (publicSchedule (sched i)) (aux i))
        system (availState s0) (fullAdv i)
    let driver := fun (i : I) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      canonicalShaCampaign dc lc (select i seeds rc) UnifiedAdversary4.step4 (nPre + nCamp) [] []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := fun (i : I) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      replayAdversary (project (driver i seeds rc) contexts) padding
    let fullProject := fun i => campaignTxLog pool (runner i) deployState
    let campProject := fun i stream => (campaignTxLog pool (runner i) deployState stream).drop nPre
    let fullTs := fun i seeds rc H => visibleTransactions (fullProject i) (eval H (driver i seeds rc)).2
    let campTxs := fun i seeds rc H => visibleTransactions (campProject i) (eval H (driver i seeds rc)).2
    let initialState := fun i seeds rc H =>
      campaignFinalState pool (runner i) deployState
        (((eval H (driver i seeds rc)).2.map ShaFrame.visible).take nPre)
    let after := fun i seeds rc H =>
      campaignFinalState pool (runner i) deployState
        ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let calls := fun i seeds rc H =>
      extractedPoolCalls pool ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let protectedKeys := fun i => ((List.finRange NU).map (key i), protectedInputs (sched i) (extra i))
    let serialize := payloadSerializer compactProofVecOfPublication
    let initial := emptyModelStore5 initHist
    let simInitial := emptyModelStore5 simInitHist
    let lawPage := fun i : I =>
      uploadLawInd (MultiTable.protocols (compiledRows (sched i))) dom b.calls (rest i) (base i) (program i)
    let lawSeed := fun i : I =>
      uploadSeedLaw (MultiTable.protocols (compiledRows (sched i))) dom b.calls (rest i) (base i) (program i)
    let f1Strat : I × ((Fin b.calls → Fin 8 → Seed32) × (Fin b.calls → PC50) × CampaignSample) →
        Bounded.Queries NotePreimage :=
      fun z => f1CollisionStrategy D d0 ContractAny (adv z.1 z.2.1 z.2.2.1) kV dc lc
        cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
        (fullTs z.1 z.2.1 z.2.2.1) nPre nCamp z.2.2.2
    1 ≤ NU →
    1 ≤ nCamp →
    b.submissions = nPre + nCamp →
    b.work + 1526 * b.calls ≤ 2 ^ 100 →
    b.submissions ≤ 2 ^ 100 →
    b.calls ≤ 2 ^ 20 →
    ∀ (hc1 : 1 ≤ b.calls)
      (hNotesCap : ∀ i ∈ Phi_ideal.weights.map Prod.fst, (protectedInputs (sched i) (extra i)).length ≤ nNotes)
      (fullDrvFn : List TypedPublic → Aux → OwnDriver W EntryContext Unit),
    (∀ i, inSupp i → fullDrv i = fullDrvFn (publicSchedule (sched i)) (aux i)) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds,
      ∀ rc ∈ (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) b.calls).weights.map Prod.fst,
      domV D d0 (adv i seeds rc) kV ⊆ dom ∪ cwsSet (base i) (program i) seeds) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports []
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H) tx) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, AgaveExecutesPoolEntrypointRow pool (rootEnv i H r) r) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- Owner-adopted 19 Dec 2026 (V2): post-CPI owner/lamports/data readback for committed Pool `AS8I` root calls:
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- Adopted 11/13 Dec 2026 Solana runtime rows used to discharge SPL-R2(c) empty-data on `AS8I`:
    AspisE2E.PortH.L5.UnseededWritableRow →
    AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed →
    (∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink (cellBytes1 ∘ dc) ac) →
    (∀ st (log : List (AspisRefine.Pool.Combined30.Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log) →
    -- ADOPTED (owner, 20 Dec 2026) SPL-R1: Agave signed-CPI two-account readback (and `invoke_copy_v1`) on committed Pool roots in `campTxs`:
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ campTxs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- ADOPTED (owner, 20 Dec 2026) SPL-R2: Agave System-CPI non-owner write exclusion & SafeAuthorityOwner preservation:
    TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed →
    -- ADOPTED (owner, 20 Dec 2026) SPL-R3: Legacy SPL Token program semantics on Pool CPIs:
    SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed →
    -- ADOPTED (owner, 20 Dec 2026; scope SPL3-S1) SPL-R4: Non-Pool root SPL Token custody on committed roots in `campTxs`:
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ campTxs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, NonPoolSplTokenCustodyRow pool token system r) →
    -- ADOPTED (owner, 20 Dec 2026) SPL-R5: Root PDA authority non-signer on committed roots in `campTxs`:
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ campTxs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, RootPdaNonSignerRow pool token system r) →
    -- Pure deployment-history premise (`SourceStartClean`; zero `boxFromVec`, zero `hInitBody`):
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty (SourceStartClean pool master masterBytes initTx)) →
    (∀ sv ∈ spls, SplVaultSpecValid pool token system sv) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc, ∀ sv ∈ spls, ∀ H,
      SplVaultShape pool token system sv (initialState i seeds rc H)) →
    Bounded.CollisionBound
      (fun E => unifiedSeedMass b.calls Phi_real lawSeed
        (fun i x coins => E (i, (x.1, x.2.1, x.2.2.oracle, coins))))
      NotePreimage.commit 3 Q_P_f1_ext (f1CollisionAllowance nPre nCamp) f1Strat →
    ∀ (hA_avail : ∀ i, inSupp i → ∀ (j : Fin (sched i).length) (k : Fin 8),
        (((sched i)[j.val]'j.isLt).effects.data k.val).available = fullAttemptAvail5 k.val)
      (hdistinct : ∀ i, inSupp i →
        Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
      (hreturned : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
      (hwt : ∀ i, inSupp i → ∀ (j : Fin (sched i).length) m k,
        ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
      (het : ∀ i, inSupp i → ∀ (j : Fin (sched i).length) q,
        ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
      (hmu : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
      (hnu : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
      (hguards : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
        ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
        ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
      (hC : ∀ i, inSupp i →
        OwnInClass (own (publicSchedule (sched i)) (aux i)) b
          ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF))
      (hdom : ∀ i (hi : i ∈ Phi_ideal.weights.map Prod.fst),
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i (Or.inl hi))
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i (Or.inl hi)) (hwt i (Or.inl hi)) (het i (Or.inl hi)) walletMu walletNu
          (hmu i (Or.inl hi)) (hnu i (Or.inl hi)) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        idxTableCarrier rows_i fb en side0 initial simInitial cost charges serialize exposed D d0 pad (rest i)
          (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b)
          (pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
            rngCap (aCap fullAttemptAvail5) ioOk ioNext
            ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF) 0 (availState s0)) ⊆ dom)
      (hWithin : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        OwnDriver.Within (ownDrv (publicSchedule (sched i)) (aux i))
          (fullDrvFn (publicSchedule (sched i)) (aux i)) QA)
      (hKey : ∀ u b0 ks, key (mkI (b0, ks)) u = ks u)
      (hRowKey : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ row : Fin (sched i).length,
        traceInputKey (sched i)[row].compiled = key i (ownerOf i row))
      (hViewIndep : ∀ u b0 (ks ks' : Fin NU → Key), (∀ v, v ≠ u → ks v = ks' v) →
        (view u (mkI (b0, ks)), aux (mkI (b0, ks))) =
        (view u (mkI (b0, ks')), aux (mkI (b0, ks'))))
      (hPlanOf : ∀ u, ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        planOf (view u i) (R0P.ownerKey (key i u)) = userMaskPlan sched hnonempty ownerOf u i)
      (hSaltsOf : ∀ u, ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        saltsOf (view u i) = traceMaskSalts (sched i)),
    let theftContractWin := fun (i : I)
        (d : Draw Unit Bytes State (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        HonestNoteTheftContractFor wireIStatement (protectedKeys i)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows_i => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF) d)
      else False
    let poolTheftWin := fun (i : I)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        E2EPoolHonestNoteTheft5 (protectedKeys i) (calls i x.1 x.2.1 x.2.2.oracle)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows_i => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF) x.2.2)
      else False
    let unifiedBadSpl := fun (i : I)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i))))
        (coins : GSConcreteByteDecoderBank.RawCoins) =>
      TheoremA3BadSpl D d0 ContractAny (adv i x.1 x.2.1) kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports
        (fullTs i x.1 x.2.1) (campTxs i x.1 x.2.1) spls x.2.2.oracle coins ∨
      poolTheftWin i x
    HKDFKeyIndependence (Law.sigmaD Phi_real lawPage) (Law.sigmaD Phi_ideal lawPage)
      epsSha256Prf NU t Q_hkdf (fun z => theftContractWin z.1 z.2) →
    (∀ s c' u,
      KDFRandomOracle (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s))
        (fun z => key z.1 u)
        (fun z => ((view u z.1, aux z.1), z.2))
        (observeTheftPkProbeQAlg5 Phi_ideal sched saltsOf planOf availState ioOk ioNext s0 fullAttemptAvail5 rngCap
          initial simInitial D d0 x0 interp hok ownDrv fullDrvFn b hc1 dom outside s c' QA)) →
    (∀ s c',
      Bounded.CollisionBound
        (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s)).mass
        nullifierPair 2 Q_P_theft_ext (theftCollisionAllowance NU nNotes b.submissions)
        (observeTheftCollisionStrategy5 Phi_ideal sched hnonempty key extra aux availState ioOk ioNext s0
          contents_exact htz fullAttemptAvail5 rngCap initial simInitial cost charges exposed
          D d0 x0 interp hok rest ownDrv fullDrvFn b dom outside
          (fun i hi => hdistinct i (Or.inl hi)) (fun i hi => hreturned i (Or.inl hi))
          (fun i hi => hwt i (Or.inl hi)) (fun i hi => het i (Or.inl hi))
          (fun i hi => hmu i (Or.inl hi)) (fun i hi => hnu i (Or.inl hi)) s c')) →
    let badMassSpl : ℚ :=
      unifiedSeedMass b.calls Phi_real lawSeed unifiedBadSpl
    -- 1. All deterministic and probabilistic F1-SPL + F2 conclusions (exact same bounds as B6):
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs i seeds rc H)).Nodup) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc, ∀ sv ∈ spls, ∀ H,
      SplVaultShape pool token system sv (after i seeds rc H)) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true →
      ∀ r ∈ tx.1.instructions, ∀ env ix accounts sg b0 a0 ok body log,
        r = .call ix accounts sg b0 a0 ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
    badMassSpl ≤ b5ExactBound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b ∧
    (NU ≤ 2 ^ 20 → Q_P_theft ≤ 2 ^ 114 →
      badMassSpl ≤ b5D4Bound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf b) ∧
    -- 2. Derived `Reached.PathLedger` for the tracked deployed master `(master, masterBytes)`:
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty { L : Reached.PathLedger D d0 (adv i seeds rc) kV dc lc cellBytes1
            pool token system (cellBytes1 ∘ dc) cellLamports H //
          L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    -- 3. Universal derived `Reached.PathLedger` for any master initialized with `SourceStartClean`:
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H
        (m : solana_pubkey.Pubkey) (mB : Array U8 32#usize)
        (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13),
      fullTs i seeds rc H = pre ++ initTx :: rest →
      SourceStartClean pool m mB initTx →
      Nonempty { L : Reached.PathLedger D d0 (adv i seeds rc) kV dc lc cellBytes1
          pool token system (cellBytes1 ∘ dc) cellLamports H //
        L.master = m ∧ L.masterBytes = mB ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    badMassSpl ≤ b6SharpBound NU Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b := by
  intro Q_P_f1_ext Q_P_f1 Q_P_theft_ext Q_P_theft Q kV Phi_ideal inSupp own fullAdv fullDrv rngCap
    select driver contexts adv fullProject campProject fullTs campTxs initialState after calls
    protectedKeys serialize initial simInitial lawPage lawSeed f1Strat
    hNU1 hnCamp1 hSubEq hw hs hc hc1 hNotesCap
    fullDrvFn hFullDrvEq hDomV adoptedTx hPoolExec hRetAttr hCopyVis hInitCopyVis
    hUnseeded hCopyOA hDataEmpty hTransferPres hCopyTwo hTokOwner hSplCpi hNonPool hNonSig
    hInit hSplValid hSplInit hF1CR
    hA_avail hdistinct hreturned hwt het hmu hnu hguards hC hdom hWithin
    hKey hRowKey hViewIndep hPlanOf hSaltsOf theftContractWin poolTheftWin unifiedBadSpl
    hHKDF hROM hCR badMassSpl
  have hkV1 : 1 ≤ kV := by
    dsimp only [kV]
    omega
  -- Step 1: Discharge F1-SPL deterministic invariants + explicit bounded reduction
  -- `TheoremA3BadSpl → BadExtractV ∨ Bounded.wins`.
  have hF1Per : ∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc,
      (∀ H, ∀ m : solana_pubkey.Pubkey,
        (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs i seeds rc H)).Nodup) ∧
      (∀ sv ∈ spls, ∀ H, SplVaultShape pool token system sv (after i seeds rc H)) ∧
      (∀ H, ∀ tx ∈ fullTs i seeds rc H, tx.1.committed = true → ∀ r ∈ tx.1.instructions,
        ∀ env ix accounts sg b0 a0 ok body log,
          r = .call ix accounts sg b0 a0 ok body → ix.program_id = pool →
          processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
          OnReplies log (fun _ infos' _ =>
            (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
            (AspisE2E.ReleaseIds.ReturnedIds →
              AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
              AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
      (∀ H coins,
        TheoremA3BadSpl D d0 ContractAny (adv i seeds rc) kV dc lc cellBytes1 refBytes borrow deref
          pool token system (cellBytes1 ∘ dc) cellLamports
          (fullTs i seeds rc) (campTxs i seeds rc) spls H coins →
        BadExtractV D d0 (adv i seeds rc) kV H coins ∨
        Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
          (f1Strat (i, (seeds, rc, H, coins)))) ∧
      (∀ g : Bytes → State,
        campaignMass (domV D d0 (adv i seeds rc) kV) g (BadExtractV D d0 (adv i seeds rc) kV) ≤
          min (exactSoundCost Q kV) (((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100)) := by
    intro i hi seeds rc
    have hCi : OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        ((toOwnDriver6 dc lc padding (fullAdv i)).project realKDF) := by
      have hEq := hFullDrvEq i (Or.inr hi)
      dsimp only [fullDrv] at hEq
      rw [hEq]
      exact hC i (Or.inr hi)
    have hBud : ∀ H, (eval H (driver i seeds rc)).1.length ≤ Q ∧
        ((eval H (driver i seeds rc)).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV := by
      intro H
      have hb := driver4_sha_budget_le_of_toOwnDriver6 dc lc padding
        (sched i) (hnonempty i) rngCap (aCap fullAttemptAvail5) ioOk ioNext
        (base i) (program i) seeds rc (own (publicSchedule (sched i)) (aux i))
        system (availState s0) b (fullAdv i) hCi H
      dsimp only [UnifiedAdversary4.driver4] at hb
      dsimp only [driver, select, Q, kV]
      rw [← hSubEq]
      exact hb
    have hCore := theoremA4_SPL_imp_badExtract_or_boundedWins dc lc D d0 ContractAny cellBytes1 refBytes
      borrow deref (select i seeds rc) UnifiedAdversary4.step4 nPre nCamp [] padding kV
      pool token system cellLamports rows deployState (runner i) (rootEnv i) spls
      (fun H => (hBud H).2)
      (adoptedTx i hi seeds rc) (hPoolExec i hi seeds rc)
      (hRetAttr i hi seeds rc) (hCopyVis i hi seeds rc)
      hUnseeded hCopyOA hDataEmpty hTransferPres
      (hCopyTwo i hi seeds rc) hTokOwner hSplCpi (hNonPool i hi seeds rc) (hNonSig i hi seeds rc)
      hSplValid (hSplInit i hi seeds rc)
    have hExt : ∀ g : Bytes → State,
        campaignMass (domV D d0 (adv i seeds rc) kV) g (BadExtractV D d0 (adv i seeds rc) kV) ≤
          min (exactSoundCost Q kV) (((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100) := by
      intro g
      refine le_min ?_ ?_
      · rw [campaignMass_eq_rustCampaignMass]
        exact rust_exact_sound D d0 ContractAny ContractReserve (adv i seeds rc) kV Q
          (replay_adversary_budget_of_shared_counter dc lc (select i seeds rc)
            UnifiedAdversary4.step4 (nPre + nCamp) [] padding Q kV (fun H => (hBud H).1)) g
      exact badExtract_bound_d4_of_shared_sha dc lc D d0 ContractAny ContractReserve
        (select i seeds rc) UnifiedAdversary4.step4 (nPre + nCamp) [] padding Q kV hkV1
        (fun H => (hBud H).1) g
    exact ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2, hExt⟩
  -- Step 2: Apply direct `Fwallet` F2 theft bound `honest_note_theft_b6_bounded` (asset-agnostic).
  have hF2 := honest_note_theft_b6_bounded NU Phi_real baseLaw mkI sched hnonempty ownerOf key extra nNotes
    view saltsOf planOf aux stStore seen availState ioOk ioNext wc s0 hseen0
    contents_exact hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted
    zRow revBits wrap32 wrap64 row32 row64 hasref32 hAlloc
    avail failure dupAbort
    initial simInitial (emptyModelStore5_nonces initHist) cost charges exposed D d0 pad x0 interp hok
    rest ownDrv fullDrvFn b dom outside base program ContractAny ContractReserve hw hs hc
    (emptyModelStore5_nonces_length_le simInitHist) hc1 t Q_hkdf QA Q_P_adv Q_P_hon
    hNotesCap (fun i hi => hA_avail i (Or.inl hi)) hdistinct hreturned hwt het hmu hnu
    (fun i hi => hguards i (Or.inl hi)) (fun i hi => hC i (Or.inl hi)) hdom hWithin
    hKey hRowKey hViewIndep hPlanOf hSaltsOf hHKDF hROM hCR
  -- Step 3: Split `unifiedBadSpl` on the SINGLE unified measure `unifiedSeedMass`.
  have hBadSplit :
      badMassSpl ≤
        unifiedSeedMass b.calls Phi_real lawSeed
          (fun i x coins =>
            BadExtractV D d0 (adv i x.1 x.2.1) kV x.2.2.oracle coins ∨
            Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
              (f1Strat (i, (x.1, x.2.1, x.2.2.oracle, coins)))) +
        unifiedSeedMass b.calls Phi_real lawSeed (fun i x _ => poolTheftWin i x) := by
    refine (unifiedSeedMass_mono Phi_real lawSeed unifiedBadSpl
      (fun i x coins =>
        (BadExtractV D d0 (adv i x.1 x.2.1) kV x.2.2.oracle coins ∨
          Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
            (f1Strat (i, (x.1, x.2.1, x.2.2.oracle, coins)))) ∨
        poolTheftWin i x) ?_).trans (unifiedSeedMass_union_le Phi_real lawSeed _ _)
    intro i hi x coins hBad
    rcases hBad with hA3 | hTheft
    · exact Or.inl ((hF1Per i hi x.1 x.2.1).2.2.2.1 x.2.2.oracle coins hA3)
    · exact Or.inr hTheft
  -- Step 4: Bound F1-SPL component (`BadExtractV ∨ Bounded.wins`) on `unifiedSeedMass`.
  have hMassMin :
      unifiedSeedMass b.calls Phi_real lawSeed
        (fun i x coins =>
          BadExtractV D d0 (adv i x.1 x.2.1) kV x.2.2.oracle coins ∨
          Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
            (f1Strat (i, (x.1, x.2.1, x.2.2.oracle, coins)))) ≤
        min (exactSoundCost Q kV) (((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100) + epsP2Coll Q_P_f1 := by
    refine (unifiedSeedMass_union_le Phi_real lawSeed _ _).trans ?_
    refine add_le_add ?_ hF1CR
    exact unifiedSeedMass_f1_param_le Phi_real sched dom b.calls rest base program
      (fun i seeds rc => domV D d0 (adv i seeds rc) kV)
      (fun i seeds rc => BadExtractV D d0 (adv i seeds rc) kV)
      (min (exactSoundCost Q kV) (((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100))
      hDomV (fun i hi seeds rc _ => (hF1Per i hi seeds rc).2.2.2.2)
  have hA4Mass := hMassMin.trans (add_le_add (min_le_right _ _) le_rfl)
  have hA4Tight := hMassMin.trans (add_le_add (min_le_left _ _) le_rfl)
  -- Step 5: Bound `poolTheftWin` via `e2e_pool_honest_note_theft6_imp_contract` (asset-agnostic).
  have hPoolTheftLe :
      unifiedSeedMass b.calls Phi_real lawSeed (fun i x _ => poolTheftWin i x) ≤
        unifiedSeedMass b.calls Phi_real lawSeed (fun i x _ => theftContractWin i x.2.2) +
        unifiedSeedMass b.calls Phi_real lawSeed
          (fun i x _ => ¬ (KeysFresh (seen s0) (uploadKeys x.2.2.oracle (base i) (program i) x.1) ∧
            AllBatchNonZeroTape0 (uploadKeys x.2.2.oracle (base i) (program i) x.1) x.2.1)) := by
    refine le_trans ?_ (unifiedSeedMass_union_le Phi_real lawSeed _ _)
    unfold unifiedSeedMass
    apply tableLawExp_mono_b6_spl Phi_real
    intro i hi
    apply mean_mono_b6_spl
    intro _coins
    apply uploadSeedLaw_mass_mono_on_real6_spl
    intro seeds H rc hPT
    by_cases hFN : KeysFresh (seen s0) (uploadKeys H (base i) (program i) seeds) ∧
        AllBatchNonZeroTape0 (uploadKeys H (base i) (program i) seeds) rc
    · left
      have hS : inSupp i := Or.inr hi
      dsimp only [poolTheftWin, theftContractWin] at hPT ⊢
      rw [dite_eq_left hS] at hPT ⊢
      have hCi : OwnInClass (own (publicSchedule (sched i)) (aux i)) b
          ((toOwnDriver6 dc lc padding (fullAdv i)).project realKDF) := by
        have hEq := hFullDrvEq i hS
        dsimp only [fullDrv] at hEq
        rw [hEq]
        exact hC i hS
      have hEqDrv : fullDrvFn (publicSchedule (sched i)) (aux i) = toOwnDriver6 dc lc padding (fullAdv i) :=
        (hFullDrvEq i hS).symm
      have hDrawOr : (drawWithUploadKeys (MultiTable.protocols (compiledRows (sched i))) dom b.calls
          (rest i) H (uploadKeys H (base i) (program i) seeds) rc).oracle = H := rfl
      rw [hEqDrv] at hPT ⊢
      rw [hDrawOr] at hPT
      dsimp only [calls, driver, select] at hPT
      rw [← hSubEq] at hPT
      let fb_i := fixedFallback (sched i).length (hnonempty i)
      let en_i := fixedEntry (sched i).length (hnonempty i)
      let side_i := finite_compiled_schedule_side (sched i) fb_i en_i (hdistinct i hS)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
        (hreturned i hS) (hwt i hS) (het i hS) walletMu walletNu
        (hmu i hS) (hnu i hS) wallet_product 0 (le_refl 0)
      have hStepC := honestWalletStepContract_of_allocSucceeds (sched i) fb_i en_i (hdistinct i hS)
        stStore seen availState ioOk ioNext wc
        contents_exact hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted
        zRow revBits wrap32 wrap64 row32 row64 hasref32 hAlloc
        (hA_avail i hS) (hwt i hS) (het i hS) (hreturned i hS)
        (fun j => (hguards i hS j).2.1) (fun j => (hguards i hS j).2.2)
        side_i avail (failure i) dupAbort
      exact e2e_pool_honest_note_theft6_imp_contract dc lc D d0 padding ContractAny pool
        rows.metas rows.clone (sched i) (hnonempty i)
        seen availState ioOk ioNext s0
        fullAttemptAvail5 rngCap
        (Fwallet (sched i) fb_i stStore avail (failure i) dupAbort)
        hStepC side_i initial simInitial cost charges exposed (rest i) dom b (base i) (program i)
        (own (publicSchedule (sched i)) (aux i)) system (fullAdv i) hCi (protectedKeys i)
        H seeds rc hFN.1 hFN.2 hPT
    · right
      have hDrawOr : (drawWithUploadKeys (MultiTable.protocols (compiledRows (sched i))) dom b.calls
          (rest i) H (uploadKeys H (base i) (program i) seeds) rc).oracle = H := rfl
      rw [hDrawOr]
      exact hFN
  have hF2Eq :
      unifiedSeedMass b.calls Phi_real lawSeed (fun i x _ => theftContractWin i x.2.2) =
        tableLawExp Phi_real (fun i => (lawPage i).mass (theftContractWin i)) :=
    unifiedSeedMass_f2_eq Phi_real sched dom b.calls rest base program theftContractWin
  have hFreshFail := unifiedSeedMass_not_fresh_nz_le Phi_real sched dom b.calls rest base program (seen s0)
  rw [hF2Eq] at hPoolTheftLe
  have hPoolBound := hPoolTheftLe.trans (add_le_add hF2.1 hFreshFail)
  have hSharp : badMassSpl ≤ b6SharpBound NU Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b :=
    hBadSplit.trans (add_le_add hA4Tight hPoolBound)
  have hExact : badMassSpl ≤ b5ExactBound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b := by
    unfold b5ExactBound
    refine hBadSplit.trans (add_le_add hA4Mass (hPoolBound.trans ?_))
    exact add_le_add (add_le_add (add_le_add (theftSha6_le b) le_rfl) le_rfl) le_rfl
  have hD4 : NU ≤ 2 ^ 20 → Q_P_theft ≤ 2 ^ 114 →
      badMassSpl ≤ b5D4Bound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf b := by
    intro hNU hP2
    unfold b5D4Bound
    have hLin := freshNzFailBound_linear_le b.calls (seen s0).card hc hseen0
    have hPoolBound := hPoolTheftLe.trans (add_le_add (hF2.2 hNU hP2) (hFreshFail.trans hLin))
    exact hBadSplit.trans (add_le_add hA4Mass hPoolBound)
  -- Step 6: Derive `Reached.PathLedger` via V1 + V2 (`pathLedger_of_deployed_history_clean`, `natives := []`).
  have hUniv : ∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H
      (m : solana_pubkey.Pubkey) (mB : Array U8 32#usize)
      (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13),
      fullTs i seeds rc H = pre ++ initTx :: rest →
      SourceStartClean pool m mB initTx →
      Nonempty { L : Reached.PathLedger D d0 (adv i seeds rc) kV dc lc cellBytes1
          pool token system (cellBytes1 ∘ dc) cellLamports H //
        L.master = m ∧ L.masterBytes = mB ∧ L.initTx = initTx ∧ L.rest = rest } := by
    intro i hi seeds rc H m mB pre initTx rest hSplit hStart
    have hCi : OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        ((toOwnDriver6 dc lc padding (fullAdv i)).project realKDF) := by
      have hEq := hFullDrvEq i (Or.inr hi)
      dsimp only [fullDrv] at hEq
      rw [hEq]
      exact hC i (Or.inr hi)
    have hCallsH : ((eval H (driver i seeds rc)).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV := by
      have hb := (driver4_sha_budget_le_of_toOwnDriver6 dc lc padding
        (sched i) (hnonempty i) rngCap (aCap fullAttemptAvail5) ioOk ioNext
        (base i) (program i) seeds rc (own (publicSchedule (sched i)) (aux i))
        system (availState s0) b (fullAdv i) hCi H).2
      dsimp only [UnifiedAdversary4.driver4] at hb
      dsimp only [driver, select, kV]
      rw [← hSubEq]
      exact hb
    exact pathLedger_of_deployed_history_clean dc lc D d0 cellBytes1 (select i seeds rc) UnifiedAdversary4.step4
      nPre nCamp [] padding kV pool token system m mB cellLamports rows hBox8 deployState (runner i) (rootEnv i)
      [] H pre initTx rest hSplit hCallsH
      (adoptedTx i hi seeds rc H) (hPoolExec i hi seeds rc H)
      (hRetAttr i hi seeds rc H) (hCopyVis i hi seeds rc H) (hInitCopyVis i hi seeds rc H) hStart
  have hTracked : ∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty { L : Reached.PathLedger D d0 (adv i seeds rc) kV dc lc cellBytes1
            pool token system (cellBytes1 ∘ dc) cellLamports H //
          L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest } := by
    intro i hi seeds rc H
    obtain ⟨pre, initTx, rest, hSplit, ⟨hStart⟩⟩ := hInit i hi seeds rc H
    exact ⟨pre, initTx, rest, hSplit, hUniv i hi seeds rc H master masterBytes pre initTx rest hSplit hStart⟩
  exact ⟨fun i hi seeds rc => (hF1Per i hi seeds rc).1,
    fun i hi seeds rc => (hF1Per i hi seeds rc).2.1,
    fun i hi seeds rc => (hF1Per i hi seeds rc).2.2.1,
    hExact, hD4, hTracked, hUniv, hSharp⟩

/-- **Theorem B6-SPL (In-Memory Nonce Store)**:
Instantiates `theoremB6_SPL_unified` with the translated Rust `inMemoryPairKeyStore`. -/
abbrev theoremB6_SPL_inMemory
    {Base I S_pre W ViewAux Aux : Type}
    (NU : Nat)
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (hBox8 : StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12)
    (deployState : PhysicalAccountState)
    (spls : List SplVaultSpec)
    (Phi_real : Law I) (baseLaw : Law Base)
    (mkI : Base × (Fin NU → Key) → I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key)
    (extra : I → List (Key × Key))
    (nNotes : Nat)
    (view : Fin NU → I → ViewAux)
    (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan)
    (aux : I → Aux)
    (preSelect : I → S_pre → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (preStep : I → S_pre → (c : ShaCall Unit) → c.Answer → S_pre)
    (sPre0 : I → S_pre)
    (nPre nCamp : Nat) (padding : EntryContext)
    (runner : I → CampaignValidatorRunner pool)
    (rootEnv : I → (Bytes → State) → Execution21 → InvocationSyscalls7)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (zRow : ZeroizingArray32Row)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    -- Explicit premise, not adopted (owner 19 Dec 2026); exact finite prover allocations up to 16 MiB (16,777,216 B):
    (hAlloc : HonestProverAllocSucceeds)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (AspisWideTower.WideExact × AspisWideTower.WideExact) →
      Option (CompPoly.CBivariate AspisWideTower.WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (uadv : List TypedPublic → Aux → UnifiedAdversary4 W)
    (b : Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (base program : I → Fin b.calls → State)
    (t Q_hkdf QA Q_P_adv Q_P_hon : Nat) :=
  theoremB6_SPL_unified NU dc lc D d0 pad ContractAny ContractReserve cellBytes1 refBytes borrow deref
    pool token system master masterBytes cellLamports rows hBox8 deployState spls Phi_real baseLaw mkI
    sched hnonempty ownerOf key extra nNotes view saltsOf planOf aux preSelect preStep sPre0 nPre nCamp
    padding runner rootEnv
    inMemoryPairKeyStore pairStoreSeen (fun _ : List (State × State) => ()) (fun _ => true) (fun _ => ())
    inMemoryPairKeyStore_contractLive ([] : List (State × State)) pairStoreSeen_nil_card_le5
    contents_exact hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted
    zRow revBits wrap32 wrap64 row32 row64 hasref32 hAlloc
    avail failure dupAbort initHist simInitHist cost charges exposed x0 interp hok rest
    ownDrv uadv b dom outside base program t Q_hkdf QA Q_P_adv Q_P_hon

/-- **Genesis-Derived Theorem B6-SPL (`theoremB6_SPL_unified_from_as8i_genesis`, closing SPL2-F4 & SPL2-F2)**:
Proves ALL 8 conclusions of `theoremB6_SPL_unified` WITHOUT assuming `SplVaultSpecValid` (`Initial11`,
`Canonical11`) or `SplVaultShape ... (initialState i seeds rc H)`! Instead, those are proved directly
from a committed 14-account SPL `AS8I` inside `(fullTs i seeds rc H).take nPre` whose canonical vault
authority PDA begins System-owned at Solana genesis (`authority ≠ system`,
`authority ≠ SOLANA_INCINERATOR_ID`). -/
theorem theoremB6_SPL_unified_from_as8i_genesis
    {Base I S_pre S_st UA W ViewAux Aux : Type}
    (NU : Nat)
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (hBox8 : StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12)
    (deployState : PhysicalAccountState)
    (spls : List SplVaultSpec)
    (Phi_real : Law I) (baseLaw : Law Base)
    (mkI : Base × (Fin NU → Key) → I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key)
    (extra : I → List (Key × Key))
    (nNotes : Nat)
    (view : Fin NU → I → ViewAux)
    (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan)
    (aux : I → Aux)
    (preSelect : I → S_pre → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (preStep : I → S_pre → (c : ShaCall Unit) → c.Answer → S_pre)
    (sPre0 : I → S_pre)
    (nPre nCamp : Nat) (padding : EntryContext)
    (runner : I → CampaignValidatorRunner pool)
    (rootEnv : I → (Bytes → State) → Execution21 → InvocationSyscalls7)
    (stStore : StateOnlyMaskNonceStore S_st) (seen : S_st → Finset State)
    (availState : S_st → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S_st) (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (zRow : ZeroizingArray32Row)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc : HonestProverAllocSucceeds)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (AspisWideTower.WideExact × AspisWideTower.WideExact) →
      Option (CompPoly.CBivariate AspisWideTower.WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (uadv : List TypedPublic → Aux → UnifiedAdversary4 W)
    (b : Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (base program : I → Fin b.calls → State)
    (t Q_hkdf QA Q_P_adv Q_P_hon : Nat) :
    let Q_P_f1_ext : Nat := Q_P_adv + Q_P_hon + 64 * (nPre + nCamp) + 8000 * (nPre + nCamp)
    let Q_P_f1 : Nat := poseidonBudgetF1B5 Q_P_adv Q_P_hon nPre nCamp
    let Q_P_theft_ext : Nat := Q_P_adv + Q_P_hon + 8000 * b.submissions
    let Q_P_theft : Nat := poseidonBudgetTheftB5 Q_P_adv Q_P_hon NU nNotes b.submissions
    let Q : Nat := b.work + honestCallShaCap * b.calls
    let kV : Nat := b.submissions
    let Phi_ideal := pushLaw (idealKeyProduct baseLaw NU) mkI
    let inSupp := fun i : I => i ∈ Phi_ideal.weights.map Prod.fst ∨ i ∈ Phi_real.weights.map Prod.fst
    let own := fun xs a o c x w => (ownDrv xs a o c x w).sha realKDF
    let fullAdv : I → UnifiedAdversary4 W := fun i =>
      UnifiedAdversary4.withPreHistory (preSelect i) (preStep i) nPre (sPre0 i) []
        (uadv (publicSchedule (sched i)) (aux i))
    let fullDrv : I → OwnDriver W EntryContext Unit := fun i =>
      toOwnDriver6 dc lc padding (fullAdv i)
    let rngCap := rngCapOf5 avail
    let select := fun (i : I) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      UnifiedAdversary4.select4 (sched i) (hnonempty i) rngCap (aCap fullAttemptAvail5)
        ioOk ioNext (base i) (program i) seeds rc (own (publicSchedule (sched i)) (aux i))
        system (availState s0) (fullAdv i)
    let driver := fun (i : I) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      canonicalShaCampaign dc lc (select i seeds rc) UnifiedAdversary4.step4 (nPre + nCamp) [] []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := fun (i : I) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      replayAdversary (project (driver i seeds rc) contexts) padding
    let fullProject := fun i => campaignTxLog pool (runner i) deployState
    let campProject := fun i stream => (campaignTxLog pool (runner i) deployState stream).drop nPre
    let fullTs := fun i seeds rc H => visibleTransactions (fullProject i) (eval H (driver i seeds rc)).2
    let campTxs := fun i seeds rc H => visibleTransactions (campProject i) (eval H (driver i seeds rc)).2
    let after := fun i seeds rc H =>
      campaignFinalState pool (runner i) deployState
        ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let calls := fun i seeds rc H =>
      extractedPoolCalls pool ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let protectedKeys := fun i => ((List.finRange NU).map (key i), protectedInputs (sched i) (extra i))
    let serialize := payloadSerializer compactProofVecOfPublication
    let initial := emptyModelStore5 initHist
    let simInitial := emptyModelStore5 simInitHist
    let lawPage := fun i : I =>
      uploadLawInd (MultiTable.protocols (compiledRows (sched i))) dom b.calls (rest i) (base i) (program i)
    let lawSeed := fun i : I =>
      uploadSeedLaw (MultiTable.protocols (compiledRows (sched i))) dom b.calls (rest i) (base i) (program i)
    let f1Strat : I × ((Fin b.calls → Fin 8 → Seed32) × (Fin b.calls → PC50) × CampaignSample) →
        Bounded.Queries NotePreimage :=
      fun z => f1CollisionStrategy D d0 ContractAny (adv z.1 z.2.1 z.2.2.1) kV dc lc
        cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
        (fullTs z.1 z.2.1 z.2.2.1) nPre nCamp z.2.2.2
    1 ≤ NU →
    1 ≤ nCamp →
    b.submissions = nPre + nCamp →
    b.work + 1526 * b.calls ≤ 2 ^ 100 →
    b.submissions ≤ 2 ^ 100 →
    b.calls ≤ 2 ^ 20 →
    ∀ (hc1 : 1 ≤ b.calls)
      (hNotesCap : ∀ i ∈ Phi_ideal.weights.map Prod.fst, (protectedInputs (sched i) (extra i)).length ≤ nNotes)
      (fullDrvFn : List TypedPublic → Aux → OwnDriver W EntryContext Unit),
    (∀ i, inSupp i → fullDrv i = fullDrvFn (publicSchedule (sched i)) (aux i)) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds,
      ∀ rc ∈ (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) b.calls).weights.map Prod.fst,
      domV D d0 (adv i seeds rc) kV ⊆ dom ∪ cwsSet (base i) (program i) seeds) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports []
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H) tx) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, AgaveExecutesPoolEntrypointRow pool (rootEnv i H r) r) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    AspisE2E.PortH.L5.UnseededWritableRow →
    AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed →
    (∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink (cellBytes1 ∘ dc) ac) →
    (∀ st (log : List (AspisRefine.Pool.Combined30.Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed →
    SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, NonPoolSplTokenCustodyRow pool token system r) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, RootPdaNonSignerRow pool token system r) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty (SourceStartClean pool master masterBytes initTx)) →
    -- `AS8I` pre-genesis discharge for every `sv ∈ spls` (zero assumed `Initial11`/`Canonical11`/`SplVaultShape`):
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc, ∀ sv ∈ spls, ∀ H,
      ∃ pre0 initTx mid0 ixInit infosInit sgInit bInit aInit okInit bodyInit masterAcc mintAcc vaultAcc aBump,
        (fullTs i seeds rc H).take nPre = pre0 ++ initTx :: mid0 ∧
        initTx.1.committed = true ∧
        initTx.1.instructions = [.call ixInit infosInit sgInit bInit aInit okInit bodyInit] ∧
        ixInit.program_id = pool ∧
        ixInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] ∧
        infosInit.val.length = 14 ∧
        Slice.index_usize infosInit 0#usize = .ok masterAcc ∧
        Slice.index_usize infosInit 9#usize = .ok mintAcc ∧
        Slice.index_usize infosInit 10#usize = .ok vaultAcc ∧
        mintAcc.key = sv.mint ∧
        vaultAcc.key = sv.vaultKey ∧
        sv.initial = initTx.1.after sv.vaultKey ∧
        vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (sv.authority, aBump) ∧
        (initTx.1.before sv.authority).copied_owner = system ∧
        sv.authority ≠ system ∧
        (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → sv.authority ≠ inc)) →
    Bounded.CollisionBound
      (fun E => unifiedSeedMass b.calls Phi_real lawSeed
        (fun i x coins => E (i, (x.1, x.2.1, x.2.2.oracle, coins))))
      NotePreimage.commit 3 Q_P_f1_ext (f1CollisionAllowance nPre nCamp) f1Strat →
    ∀ (hA_avail : ∀ i, inSupp i → ∀ (j : Fin (sched i).length) (k : Fin 8),
        (((sched i)[j.val]'j.isLt).effects.data k.val).available = fullAttemptAvail5 k.val)
      (hdistinct : ∀ i, inSupp i →
        Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
      (hreturned : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
      (hwt : ∀ i, inSupp i → ∀ (j : Fin (sched i).length) m k,
        ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
      (het : ∀ i, inSupp i → ∀ (j : Fin (sched i).length) q,
        ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
      (hmu : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
      (hnu : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
      (hguards : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
        ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
        ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
      (hC : ∀ i, inSupp i →
        OwnInClass (own (publicSchedule (sched i)) (aux i)) b
          ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF))
      (hdom : ∀ i (hi : i ∈ Phi_ideal.weights.map Prod.fst),
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i (Or.inl hi))
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i (Or.inl hi)) (hwt i (Or.inl hi)) (het i (Or.inl hi)) walletMu walletNu
          (hmu i (Or.inl hi)) (hnu i (Or.inl hi)) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        idxTableCarrier rows_i fb en side0 initial simInitial cost charges serialize exposed D d0 pad (rest i)
          (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b)
          (pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
            rngCap (aCap fullAttemptAvail5) ioOk ioNext
            ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF) 0 (availState s0)) ⊆ dom)
      (hWithin : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        OwnDriver.Within (ownDrv (publicSchedule (sched i)) (aux i))
          (fullDrvFn (publicSchedule (sched i)) (aux i)) QA)
      (hKey : ∀ u b0 ks, key (mkI (b0, ks)) u = ks u)
      (hRowKey : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ row : Fin (sched i).length,
        traceInputKey (sched i)[row].compiled = key i (ownerOf i row))
      (hViewIndep : ∀ u b0 (ks ks' : Fin NU → Key), (∀ v, v ≠ u → ks v = ks' v) →
        (view u (mkI (b0, ks)), aux (mkI (b0, ks))) =
        (view u (mkI (b0, ks')), aux (mkI (b0, ks'))))
      (hPlanOf : ∀ u, ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        planOf (view u i) (R0P.ownerKey (key i u)) = userMaskPlan sched hnonempty ownerOf u i)
      (hSaltsOf : ∀ u, ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        saltsOf (view u i) = traceMaskSalts (sched i)),
    let theftContractWin := fun (i : I)
        (d : Draw Unit Bytes State (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        HonestNoteTheftContractFor wireIStatement (protectedKeys i)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows_i => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF) d)
      else False
    let poolTheftWin := fun (i : I)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        E2EPoolHonestNoteTheft5 (protectedKeys i) (calls i x.1 x.2.1 x.2.2.oracle)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows_i => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF) x.2.2)
      else False
    let unifiedBadSpl := fun (i : I)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i))))
        (coins : GSConcreteByteDecoderBank.RawCoins) =>
      TheoremA3BadSpl D d0 ContractAny (adv i x.1 x.2.1) kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports
        (fullTs i x.1 x.2.1) (campTxs i x.1 x.2.1) spls x.2.2.oracle coins ∨
      poolTheftWin i x
    HKDFKeyIndependence (Law.sigmaD Phi_real lawPage) (Law.sigmaD Phi_ideal lawPage)
      epsSha256Prf NU t Q_hkdf (fun z => theftContractWin z.1 z.2) →
    (∀ s c' u,
      KDFRandomOracle (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s))
        (fun z => key z.1 u)
        (fun z => ((view u z.1, aux z.1), z.2))
        (observeTheftPkProbeQAlg5 Phi_ideal sched saltsOf planOf availState ioOk ioNext s0 fullAttemptAvail5 rngCap
          initial simInitial D d0 x0 interp hok ownDrv fullDrvFn b hc1 dom outside s c' QA)) →
    (∀ s c',
      Bounded.CollisionBound
        (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s)).mass
        nullifierPair 2 Q_P_theft_ext (theftCollisionAllowance NU nNotes b.submissions)
        (observeTheftCollisionStrategy5 Phi_ideal sched hnonempty key extra aux availState ioOk ioNext s0
          contents_exact htz fullAttemptAvail5 rngCap initial simInitial cost charges exposed
          D d0 x0 interp hok rest ownDrv fullDrvFn b dom outside
          (fun i hi => hdistinct i (Or.inl hi)) (fun i hi => hreturned i (Or.inl hi))
          (fun i hi => hwt i (Or.inl hi)) (fun i hi => het i (Or.inl hi))
          (fun i hi => hmu i (Or.inl hi)) (fun i hi => hnu i (Or.inl hi)) s c')) →
    let badMassSpl : ℚ :=
      unifiedSeedMass b.calls Phi_real lawSeed unifiedBadSpl
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs i seeds rc H)).Nodup) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc, ∀ sv ∈ spls, ∀ H,
      SplVaultShape pool token system sv (after i seeds rc H)) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true →
      ∀ r ∈ tx.1.instructions, ∀ env ix accounts sg b0 a0 ok body log,
        r = .call ix accounts sg b0 a0 ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
    badMassSpl ≤ b5ExactBound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b ∧
    (NU ≤ 2 ^ 20 → Q_P_theft ≤ 2 ^ 114 →
      badMassSpl ≤ b5D4Bound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf b) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty { L : Reached.PathLedger D d0 (adv i seeds rc) kV dc lc cellBytes1
            pool token system (cellBytes1 ∘ dc) cellLamports H //
          L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H
        (m : solana_pubkey.Pubkey) (mB : Array U8 32#usize)
        (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13),
      fullTs i seeds rc H = pre ++ initTx :: rest →
      SourceStartClean pool m mB initTx →
      Nonempty { L : Reached.PathLedger D d0 (adv i seeds rc) kV dc lc cellBytes1
          pool token system (cellBytes1 ∘ dc) cellLamports H //
        L.master = m ∧ L.masterBytes = mB ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    badMassSpl ≤ b6SharpBound NU Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b := by
  intro Q_P_f1_ext Q_P_f1 Q_P_theft_ext Q_P_theft Q kV Phi_ideal inSupp own fullAdv fullDrv rngCap
    select driver contexts adv fullProject campProject fullTs campTxs after calls
    protectedKeys serialize initial simInitial lawPage lawSeed f1Strat
    hNU1 hnCamp1 hSubEq hw hs hc hc1 hNotesCap
    fullDrvFn hFullDrvEq hDomV adoptedTx hPoolExec hRetAttr hCopyVis hInitCopyVis
    hUnseeded hCopyOA hDataEmpty hTransferPres hCopyTwoFull hTokOwner hSplCpi hNonPoolFull hNonSigFull
    hInit hAs8i hF1CR
    hA_avail hdistinct hreturned hwt het hmu hnu hguards hC hdom hWithin
    hKey hRowKey hViewIndep hPlanOf hSaltsOf theftContractWin poolTheftWin unifiedBadSpl
    hHKDF hROM hCR badMassSpl
  have hPhiNonempty : ∃ i0, i0 ∈ Phi_real.weights.map Prod.fst := by
    cases hW : Phi_real.weights with
    | nil => have hNorm := Phi_real.normalized; rw [hW] at hNorm; simp at hNorm
    | cons p _ => exact ⟨p.1, List.mem_cons_self⟩
  obtain ⟨i0, hi0⟩ := hPhiNonempty
  let seeds0 : Fin b.calls → Fin 8 → Seed32 := fun _ _ _ => 0
  let rc0 : Fin b.calls → PC50 := fun _ => Classical.choice (show Nonempty PC50 from by
    have hL := (PublicCampaign.walletLaw walletMu walletNu wallet_product).normalized
    cases hW : (PublicCampaign.walletLaw walletMu walletNu wallet_product).weights with
    | nil => rw [hW] at hL; simp at hL
    | cons p _ => exact ⟨p.1⟩)
  have hDisch : ∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc, ∀ sv ∈ spls, ∀ H,
      SplVaultSpecValid pool token system sv ∧
      SplVaultShape pool token system sv
        (campaignFinalState pool (runner i) deployState (((eval H (driver i seeds rc)).2.map ShaFrame.visible).take nPre)) :=
    fun i hi seeds rc sv hsv H =>
      as8i_pre_genesis_discharges_vault_spec_and_shape dc lc cellBytes1 (select i seeds rc)
        UnifiedAdversary4.step4 nPre nCamp [] pool token system cellLamports rows deployState
        (runner i) (rootEnv i H) H sv
        hUnseeded hCopyOA hDataEmpty hTransferPres hTokOwner hSplCpi
        (adoptedTx i hi seeds rc H) (hPoolExec i hi seeds rc H)
        (hRetAttr i hi seeds rc H) (hCopyVis i hi seeds rc H)
        (hCopyTwoFull i hi seeds rc H) (hNonPoolFull i hi seeds rc H) (hNonSigFull i hi seeds rc H)
        (hAs8i i hi seeds rc sv hsv H)
  exact theoremB6_SPL_unified NU dc lc D d0 pad ContractAny ContractReserve cellBytes1 refBytes borrow deref
    pool token system master masterBytes cellLamports rows hBox8 deployState spls Phi_real baseLaw mkI
    sched hnonempty ownerOf key extra nNotes view saltsOf planOf aux preSelect preStep sPre0 nPre nCamp
    padding runner rootEnv stStore seen availState ioOk ioNext wc s0 hseen0
    contents_exact hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted
    zRow revBits wrap32 wrap64 row32 row64 hasref32 hAlloc
    avail failure dupAbort initHist simInitHist cost charges exposed x0 interp hok rest
    ownDrv uadv b dom outside base program t Q_hkdf QA Q_P_adv Q_P_hon
    hNU1 hnCamp1 hSubEq hw hs hc hc1 hNotesCap fullDrvFn hFullDrvEq hDomV
    adoptedTx hPoolExec hRetAttr hCopyVis hInitCopyVis
    hUnseeded hCopyOA hDataEmpty hTransferPres
    (fun i hi seeds rc H tx htx => hCopyTwoFull i hi seeds rc H tx (List.mem_of_mem_drop htx))
    hTokOwner hSplCpi
    (fun i hi seeds rc H tx htx => hNonPoolFull i hi seeds rc H tx (List.mem_of_mem_drop htx))
    (fun i hi seeds rc H tx htx => hNonSigFull i hi seeds rc H tx (List.mem_of_mem_drop htx))
    hInit
    (fun sv hsv => (hDisch i0 hi0 seeds0 rc0 sv hsv outside).1)
    (fun i hi seeds rc sv hsv H => (hDisch i hi seeds rc sv hsv H).2)
    hF1CR hA_avail hdistinct hreturned hwt het hmu hnu hguards hC hdom hWithin
    hKey hRowKey hViewIndep hPlanOf hSaltsOf hHKDF hROM hCR

/-- **Genesis-Derived Theorem B6-SPL (In-Memory Nonce Store)**:
Instantiates `theoremB6_SPL_unified_from_as8i_genesis` with `inMemoryPairKeyStore`. -/
abbrev theoremB6_SPL_inMemory_from_as8i_genesis
    {Base I S_pre W ViewAux Aux : Type}
    (NU : Nat)
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (hBox8 : StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12)
    (deployState : PhysicalAccountState)
    (spls : List SplVaultSpec)
    (Phi_real : Law I) (baseLaw : Law Base)
    (mkI : Base × (Fin NU → Key) → I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key)
    (extra : I → List (Key × Key))
    (nNotes : Nat)
    (view : Fin NU → I → ViewAux)
    (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan)
    (aux : I → Aux)
    (preSelect : I → S_pre → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (preStep : I → S_pre → (c : ShaCall Unit) → c.Answer → S_pre)
    (sPre0 : I → S_pre)
    (nPre nCamp : Nat) (padding : EntryContext)
    (runner : I → CampaignValidatorRunner pool)
    (rootEnv : I → (Bytes → State) → Execution21 → InvocationSyscalls7)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (zRow : ZeroizingArray32Row)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc : HonestProverAllocSucceeds)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (AspisWideTower.WideExact × AspisWideTower.WideExact) →
      Option (CompPoly.CBivariate AspisWideTower.WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (uadv : List TypedPublic → Aux → UnifiedAdversary4 W)
    (b : Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (base program : I → Fin b.calls → State)
    (t Q_hkdf QA Q_P_adv Q_P_hon : Nat) :=
  theoremB6_SPL_unified_from_as8i_genesis NU dc lc D d0 pad ContractAny ContractReserve cellBytes1 refBytes borrow deref
    pool token system master masterBytes cellLamports rows hBox8 deployState spls Phi_real baseLaw mkI
    sched hnonempty ownerOf key extra nNotes view saltsOf planOf aux preSelect preStep sPre0 nPre nCamp
    padding runner rootEnv
    inMemoryPairKeyStore pairStoreSeen (fun _ : List (State × State) => ()) (fun _ => true) (fun _ => ())
    inMemoryPairKeyStore_contractLive ([] : List (State × State)) pairStoreSeen_nil_card_le5
    contents_exact hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted
    zRow revBits wrap32 wrap64 row32 row64 hasref32 hAlloc
    avail failure dupAbort initHist simInitHist cost charges exposed x0 interp hok rest
    ownDrv uadv b dom outside base program t Q_hkdf QA Q_P_adv Q_P_hon

#print axioms theoremB6_SPL_unified
#print axioms theoremB6_SPL_inMemory
#print axioms theoremB6_SPL_unified_from_as8i_genesis
#print axioms theoremB6_SPL_inMemory_from_as8i_genesis

end AspisE2E.Spl
