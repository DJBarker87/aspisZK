import E2ETheoremB5TheftModel
import E2ETheoremB5TheftStep
import F2MorningObserveEscapeBound
import E2EHKDFKeyIndependence

/-!
# E2ETheoremB5Theft — Real-Wallet (`Fwallet`) Protected-Note Theft Bound under `Bounded.CollisionBound`

Thin composition module gluing:
1. `E2ETheoremB5TheftModel.honest_note_theft_wallet7_averaged_public_aux_shared`:
   the `kLive = 7` real-wallet `Fwallet` → simulated-journal HVZK swap for protected honest notes
   `(honestKeys i, protectedInputs (sched i) (extra i))` (no unrestricted `∃ salt : Key`).
2. `E2ETheoremB5TheftStep.observe_theft_pk_abstract_step_b5`:
   multi-submission `allAcceptedScan5` KDF-ROM + explicit `Bounded.CollisionBound` reduction
   at `poseidonBudgetTheft5 Q_P_adv Q_P_hon NU nNotes b.submissions`.
3. `F2MorningObserveEscapeBound.observe_escape_bound_sigmaD` and `E2EHKDFKeyIndependence`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AspisE2E.TheoremB5

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std
open ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.OracleResampling (mean)
open AspisR1 AspisR1.SpendRelation AspisWideTower CompPoly
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open PVSim.Causal PVSim.Prelude
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.R2L.FixWrap PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RrFix
open ManySpend.RrFinalM2 (tableLawExp)
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealSwap
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableRoot AspisRR.TableGlue AspisRREnv
open AspisRR.TableEnv (modelEnvT)
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRRRustMass AspisWX AspisRROwnFree
open AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRFastDec
open AspisRRPageOut AspisRRPageOut2Call AspisRRPageOut3Final7 AspisRRPageOut3Contract
open AspisRRPageOut3Call (Fwallet)
open AspisPerStep.RowStarts (capMax)
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisE2E.WitnessHardnessN1 (Key KeyUniformIndep epsB4 epsB4_le_mult epsP2Coll_le_mult)
open AspisE2E.F2WitnessIdeal (QAlg KDFRandomOracle realKDF)
open AspisE2E.F2Keyed AspisE2E.F2KeyedE2EConstructed AspisE2E.F2Count AspisE2E.F2Law
open AspisE2E.F2Night (traceInputKey)
open AspisE2E.F2Morning AspisE2E.F2Average
open AspisE2E.F2Morning.Driver AspisE2E.F2Morning.Probe
open AspisE2E.HKDFKeyIndep (HKDFKeyIndependence epsSha256Prf epsHKDFKeyIndepSha256
  idealKeyProduct pushLaw push_idealKeyProduct_keyUniformIndep hkdfKeyIndependence_mass_le)
open AspisE2E.TheoremB2Repair
open AspisE2E.Bounded

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal compiledRow
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card
  realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
  MultiTable.provider MultiRpl.provider restoreView witnessPacket
  campaignEscapes Law.sigmaD

private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev ScriptK := Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Pub Bytes State Unit

def walletMarginB5 (b : HonestCall.Budget) : ℚ :=
  ((971445 : ℚ) / 10 ^ 6 * (b.work : ℚ) +
    (698142 : ℚ) / 10 ^ 6 * (b.submissions : ℚ) +
    (49887 : ℚ) / 10 ^ 6 * (b.calls : ℚ)) / (2 : ℚ) ^ 100

theorem escape_le_walletMargin_b5 (b : HonestCall.Budget) :
    ((1 : ℚ) / 10 ^ 5) *
      ((((b.work + 1526 * b.calls : Nat) : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) / (2 : ℚ) ^ 100) ≤
      walletMarginB5 b := by
  unfold walletMarginB5
  have hw : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  push_cast
  linarith

theorem epsB4_add_epsP2Coll_split_le_d4_b5 (NU N_kdf N_p2 : Nat)
    (hNU : NU ≤ 2 ^ 32) (hP2 : N_p2 ≤ 2 ^ 114) :
    epsB4 NU N_kdf + epsP2Coll N_p2 ≤
      ((((N_kdf : ℚ) + 1) / (2 : ℚ) ^ 115 + 3 * (N_p2 : ℚ) / (2 : ℚ) ^ 34) / (2 : ℚ) ^ 100) := by
  have h1 := epsB4_le_mult NU N_kdf hNU
  have h2 := epsP2Coll_le_mult N_p2 hP2
  have hAdd :
      (((N_kdf : ℚ) + 1) / (2 : ℚ) ^ 115) / (2 : ℚ) ^ 100 +
        (3 * (N_p2 : ℚ) / (2 : ℚ) ^ 34) / (2 : ℚ) ^ 100 =
      ((((N_kdf : ℚ) + 1) / (2 : ℚ) ^ 115 + 3 * (N_p2 : ℚ) / (2 : ℚ) ^ 34) / (2 : ℚ) ^ 100) := by
    ring
  rw [← hAdd]
  exact add_le_add h1 h2

private theorem witness_rhs_theft_nonneg5 (NU N_kdf N_p2 : Nat) (b : HonestCall.Budget) :
    0 ≤ (epsB4 NU N_kdf + epsP2Coll N_p2) +
      ((1 : ℚ) / 10 ^ 5) *
        ((((b.work + 1526 * b.calls : Nat) : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) / (2 : ℚ) ^ 100) := by
  have h1 : 0 ≤ epsB4 NU N_kdf := by
    unfold epsB4 AspisE2E.WitnessHardnessN1.epsKeyRec AspisE2E.WitnessHardnessN1.p8
    positivity
  have h2 : 0 ≤ epsP2Coll N_p2 := by
    have h0 := R1Keyed.epsB4_add_nonneg 0 N_p2
    unfold epsB4 AspisE2E.WitnessHardnessN1.epsKeyRec at h0
    simpa only [Nat.cast_zero, zero_mul, zero_div, zero_add] using h0
  have h3 : 0 ≤ ((1 : ℚ) / 10 ^ 5) *
      ((((b.work + 1526 * b.calls : Nat) : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) / (2 : ℚ) ^ 100) := by
    positivity
  linarith

private theorem tableLawExp_congr_support_b5 {T : Type} (L : Law T) (f g : T → ℚ)
    (h : ∀ x ∈ L.weights.map Prod.fst, f x = g x) :
    tableLawExp L f = tableLawExp L g := by
  unfold tableLawExp
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (fun t => p.2 * t) (h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-- **Complete real-wallet (`Fwallet`) security bound for Theorem B5's protected-note theft event**
under the adopted HKDF-SHA256 PRF assumption (`epsSha256Prf`), KDF-ROM (`QA + 101 * b.submissions`),
and the explicit bounded Poseidon2 collision assumption `Bounded.CollisionBound` at
`poseidonBudgetTheft5 Q_P_adv Q_P_hon NU nNotes b.submissions`. -/
theorem honest_note_theft_b5_bounded {Base I S UA W ViewAux Aux : Type}
    (NU : Nat)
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
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S) (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (rngCap : Nat → Nat) (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ idx (k : Fin 8), k.val < rngCap idx → avail idx k 0 = A_avail k.val 0)
    (havFail : ∀ idx (h : rngCap idx < 8), avail idx ⟨rngCap idx, h⟩ 0 = false)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (base program : I → Fin b.calls → State)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20) (hinit_sim : simInitial.nonces.length ≤ 2 ^ 32) (hc1 : 1 ≤ b.calls)
    (t Q_hkdf QA Q_P_adv Q_P_hon : Nat) :
    let Q_P_ext : Nat := Q_P_adv + Q_P_hon + 8000 * b.submissions
    let Q_P_theft : Nat := poseidonBudgetTheft5 Q_P_adv Q_P_hon NU nNotes b.submissions
    let Phi_ideal := pushLaw (idealKeyProduct baseLaw NU) mkI
    let inSupp := fun i : I => i ∈ Phi_ideal.weights.map Prod.fst ∨ i ∈ Phi_real.weights.map Prod.fst
    let own := fun xs a o c x w => (ownDrv xs a o c x w).sha realKDF
    let camp := fun xs a => (drv xs a).project realKDF
    let serialize := payloadSerializer compactProofVecOfPublication
    let lawPage := fun i : I =>
      uploadLawInd (MultiTable.protocols (compiledRows (sched i))) dom b.calls (rest i) (base i) (program i)
    ∀ (hNotesCap : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        (protectedInputs (sched i) (extra i)).length ≤ nNotes)
      (hA_avail : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (k : Fin 8),
        (((sched i)[j.val]'j.isLt).effects.data k.val).available = A_avail k.val)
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
      (hguards : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ j : Fin (sched i).length,
        ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
        ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
        ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
      (hC : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i)))
      (hdom : ∀ i (hi : i ∈ Phi_ideal.weights.map Prod.fst),
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i (Or.inl hi))
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i (Or.inl hi)) (hwt i (Or.inl hi)) (het i (Or.inl hi)) walletMu walletNu
          (hmu i (Or.inl hi)) (hnu i (Or.inl hi)) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        idxTableCarrier rows fb en side0 initial simInitial cost charges serialize exposed D d0 pad (rest i)
          (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b)
          (pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
            rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)) ⊆ dom)
      (hWithin : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        OwnDriver.Within (ownDrv (publicSchedule (sched i)) (aux i)) (drv (publicSchedule (sched i)) (aux i)) QA)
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
    let theftWin := fun (i : I)
        (d : Draw Unit Bytes State (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        HonestNoteTheftContractFor wireIStatement
          ((List.finRange NU).map (key i), protectedInputs (sched i) (extra i))
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d)
      else False
    HKDFKeyIndependence (Law.sigmaD Phi_real lawPage) (Law.sigmaD Phi_ideal lawPage)
      epsSha256Prf NU t Q_hkdf (fun z => theftWin z.1 z.2) →
    (∀ s c' u,
      KDFRandomOracle (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s))
        (fun z => key z.1 u)
        (fun z => ((view u z.1, aux z.1), z.2))
        (observeTheftPkProbeQAlg5 Phi_ideal sched saltsOf planOf availState ioOk ioNext s0 A_avail rngCap
          initial simInitial D d0 x0 interp hok ownDrv drv b hc1 dom outside s c' QA)) →
    (∀ s c',
      Bounded.CollisionBound
        (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s)).mass
        nullifierPair 2 Q_P_ext (theftCollisionAllowance NU nNotes b.submissions)
        (observeTheftCollisionStrategy5 Phi_ideal sched hnonempty key extra aux availState ioOk ioNext s0
          contents_exact htz A_avail rngCap initial simInitial cost charges exposed
          D d0 x0 interp hok rest ownDrv drv b dom outside
          (fun i hi => hdistinct i (Or.inl hi)) (fun i hi => hreturned i (Or.inl hi))
          (fun i hi => hwt i (Or.inl hi)) (fun i hi => het i (Or.inl hi))
          (fun i hi => hmu i (Or.inl hi)) (fun i hi => hnu i (Or.inl hi)) s c')) →
    tableLawExp Phi_real (fun i => (lawPage i).mass (theftWin i)) ≤
      ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
      (epsB4 NU (QA + 101 * b.submissions) + epsP2Coll Q_P_theft) +
      epsHKDFKeyIndepSha256 NU t Q_hkdf ∧
    (NU ≤ 2 ^ 20 → Q_P_theft ≤ 2 ^ 114 →
      tableLawExp Phi_real (fun i => (lawPage i).mass (theftWin i)) ≤
        (((b.work + b.submissions + b.calls : ℚ) +
          ((((QA + 101 * b.submissions : Nat) : ℚ) + 1) / (2 : ℚ) ^ 115 +
            3 * (Q_P_theft : ℚ) / (2 : ℚ) ^ 34)) / (2 : ℚ) ^ 100) +
        epsHKDFKeyIndepSha256 NU t Q_hkdf) := by
  intro Q_P_ext Q_P_theft Phi_ideal inSupp own camp serialize lawPage
    hNotesCap hA_avail hdistinct hreturned hwt het hmu hnu hguards hC hdom hWithin
    hKey hRowKey hViewIndep hPlanOf hSaltsOf theftWin hHKDF hROM hCR
  have hOuter : ∀ u : Fin NU, KeyUniformIndep Phi_ideal (fun i => key i u) (fun i => (view u i, aux i)) :=
    fun u => push_idealKeyProduct_keyUniformIndep baseLaw NU mkI u
      (fun i => key i u) (fun i => (view u i, aux i)) (hKey u) (hViewIndep u)
  have hRaw := honest_note_theft_wallet7_averaged_public_aux_shared Phi_ideal sched hnonempty ownerOf key extra aux
    stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange
    sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail rngCap avail
    havBelow havFail failure dupAbort initial simInitial hinitEmpty cost charges exposed
    D d0 pad interp hok rest own camp b dom base program ContractAny ContractReserve
    (fun i hi => hdistinct i (Or.inl hi)) (fun i hi => hreturned i (Or.inl hi))
    hRowKey (fun i hi => hwt i (Or.inl hi)) (fun i hi => het i (Or.inl hi))
    (fun i hi => hmu i (Or.inl hi)) (fun i hi => hnu i (Or.inl hi))
    hguards hw hs hc hC hdom
  dsimp only at hRaw
  have hinit : initial.nonces.length + simInitial.nonces.length ≤ 2 ^ 32 := by
    rw [hinitEmpty, List.length_nil, zero_add]
    exact hinit_sim
  have hlin := AspisRRPageOut3ContractShape.walletTotalError7_linear_bound b 1
    (initial.nonces.length + simInitial.nonces.length) (seen s0).card
    hw hs hc1 hc (by norm_num) hinit hseen0
  have hWallet : AspisRRPageOut3Final7Num.walletTotalError7 b 1
      (initial.nonces.length + simInitial.nonces.length) (seen s0).card ≤
      (b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100 - walletMarginB5 b := by
    unfold walletMarginB5
    linarith only [hlin]
  have hAvg := le_trans hRaw (add_le_add hWallet (le_refl _))
  let escBound : ℚ := ((1 : ℚ) / 10 ^ 5) *
    ((((b.work + 1526 * b.calls : Nat) : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) / (2 : ℚ) ^ 100)
  let epsWit : ℚ := (epsB4 NU (QA + 101 * b.submissions) + epsP2Coll Q_P_theft) + escBound
  have hWitMean :
      AspisRRIdxLaw.permMean (fun s => mean (fun c' =>
        tableLawExp Phi_ideal (fun i =>
          if hi : i ∈ Phi_ideal.weights.map Prod.fst then
            let rows := compiledRows (sched i)
            let fb := fixedFallback (sched i).length (hnonempty i)
            let en := fixedEntry (sched i).length (hnonempty i)
            let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i (Or.inl hi))
              platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
              (hreturned i (Or.inl hi)) (hwt i (Or.inl hi)) (het i (Or.inl hi)) walletMu walletNu
              (hmu i (Or.inl hi)) (hnu i (Or.inl hi)) wallet_product 0 (le_refl 0)
            let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
            let side_s := sideTag side0 s
            let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
            let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
            let A' := pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
              rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
            let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
              (own (publicSchedule (sched i)) (aux i)) () A'
            let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
            let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
            lawB_s.mass (fun d => HonestNoteWitnessWin4
              ((List.finRange NU).map (key i), protectedInputs (sched i) (extra i))
              (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
                (simJournal RPL_s Env () Cmod_s d)))
          else 0))) ≤ epsWit := by
    apply R1Keyed.permMean_mean_le _ _ (witness_rhs_theft_nonneg5 NU (QA + 101 * b.submissions) Q_P_theft b)
    intro s c'
    let Supp := { i : I // i ∈ Phi_ideal.weights.map Prod.fst }
    let wallet_s : Law PC50 := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s)
    let side0_sub : ∀ x : Supp, Multi.ScheduleSide (compiledRows (sched x.1))
        (fixedFallback (sched x.1).length (hnonempty x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1)) walletMu walletNu 0 :=
      fun x => finite_compiled_schedule_side (sched x.1)
        (fixedFallback (sched x.1).length (hnonempty x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1)) (hdistinct x.1 (Or.inl x.2))
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
        (hreturned x.1 (Or.inl x.2)) (hwt x.1 (Or.inl x.2)) (het x.1 (Or.inl x.2)) walletMu walletNu
        (hmu x.1 (Or.inl x.2)) (hnu x.1 (Or.inl x.2)) wallet_product 0 (le_refl 0)
    let p_sub : Supp → ScriptK :=
      fun x => observeExplicitAt (sched x.1) (hnonempty x.1) availState ioOk ioNext s0 A_avail rngCap d0
        (ownDrv (publicSchedule (sched x.1)) (aux x.1)) (drv (publicSchedule (sched x.1)) (aux x.1))
        (fun _ r => Allowed (schedulePolicy (compiledRows (sched x.1))
          (fixedEntry (sched x.1).length (hnonempty x.1))) r)
        (fun _ _ => Classical.propDecidable _) s
    have hAbs := observe_theft_pk_abstract_step_b5 Phi_ideal sched hnonempty ownerOf key extra nNotes
      hNotesCap view saltsOf planOf aux
      availState ioOk ioNext s0 contents_exact htz A_avail hA_avail rngCap initial simInitial
      cost charges exposed D d0 x0 interp hok rest ownDrv drv b dom outside hc1
      (fun i hi => hdistinct i (Or.inl hi)) (fun i hi => hreturned i (Or.inl hi))
      (fun i hi => hwt i (Or.inl hi)) (fun i hi => het i (Or.inl hi))
      (fun i hi => hmu i (Or.inl hi)) (fun i hi => hnu i (Or.inl hi))
      hguards hC QA Q_P_ext hWithin hRowKey hPlanOf hSaltsOf s c' hOuter (hROM s c') (hCR s c')
    have hEsc := observe_escape_bound_sigmaD Phi_ideal sched hnonempty aux availState ioOk ioNext s0
      contents_exact htz A_avail rngCap initial simInitial cost charges exposed D d0 pad rest
      own camp b dom hc
      (fun i hi => hdistinct i (Or.inl hi)) (fun i hi => hreturned i (Or.inl hi))
      (fun i hi => hwt i (Or.inl hi)) (fun i hi => het i (Or.inl hi))
      (fun i hi => hmu i (Or.inl hi)) (fun i hi => hnu i (Or.inl hi))
      hC hdom s c'
      (fun _ d => fixedOutside dom outside d.oracle)
      (fun _ d q hq => fixedOutside_agree dom outside d.oracle q hq)
    have hLHS :
        tableLawExp Phi_ideal (fun i =>
          if hi : i ∈ Phi_ideal.weights.map Prod.fst then
            let rows := compiledRows (sched i)
            let fb := fixedFallback (sched i).length (hnonempty i)
            let en := fixedEntry (sched i).length (hnonempty i)
            let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i (Or.inl hi))
              platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
              (hreturned i (Or.inl hi)) (hwt i (Or.inl hi)) (het i (Or.inl hi)) walletMu walletNu
              (hmu i (Or.inl hi)) (hnu i (Or.inl hi)) wallet_product 0 (le_refl 0)
            let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
            let side_s := sideTag side0 s
            let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
            let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
            let A' := pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
              rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
            let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
              (own (publicSchedule (sched i)) (aux i)) () A'
            let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
            let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
            lawB_s.mass (fun d => HonestNoteWitnessWin4
              ((List.finRange NU).map (key i), protectedInputs (sched i) (extra i))
              (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
                (simJournal RPL_s Env () Cmod_s d)))
          else 0) =
        (Law.sigmaD (restrictLaw Phi_ideal) (fun x =>
          MultiRpl.lawInd (MultiTable.protocols (compiledRows (sched x.1))) dom b.calls (rest x.1) wallet_s)).mass
          (fun z =>
            HonestNoteWitnessWin5Step
              ((List.finRange NU).map (key z.1.1), protectedInputsStep (sched z.1.1) (extra z.1.1))
              (candidatesNoOwn5Step
                (MultiRpl.provider (compiledRows (sched z.1.1))
                  (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
                  (fixedEntry (sched z.1.1).length (hnonempty z.1.1)) (sideTag (side0_sub z.1) s)
                  initial simInitial cost charges serialize exposed)
                (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
                (simJournal
                  (MultiRpl.provider (compiledRows (sched z.1.1))
                    (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
                    (fixedEntry (sched z.1.1).length (hnonempty z.1.1)) (sideTag (side0_sub z.1) s)
                    initial simInitial cost charges serialize exposed)
                  (modelEnvT (F := F) (MultiTable.Seed (compiledRows (sched z.1.1))) D rustParser)
                  () (forget realKDF (p_sub z.1)) z.2))) := by
      rw [sigmaD_mass (restrictLaw Phi_ideal)
        (fun x => MultiRpl.lawInd (MultiTable.protocols (compiledRows (sched x.1))) dom b.calls (rest x.1) wallet_s)
        (fun x d =>
          HonestNoteWitnessWin5Step
            ((List.finRange NU).map (key x.1), protectedInputsStep (sched x.1) (extra x.1))
            (candidatesNoOwn5Step
              (MultiRpl.provider (compiledRows (sched x.1))
                (fixedFallback (sched x.1).length (hnonempty x.1))
                (fixedEntry (sched x.1).length (hnonempty x.1)) (sideTag (side0_sub x) s)
                initial simInitial cost charges serialize exposed)
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
              (simJournal
                (MultiRpl.provider (compiledRows (sched x.1))
                  (fixedFallback (sched x.1).length (hnonempty x.1))
                  (fixedEntry (sched x.1).length (hnonempty x.1)) (sideTag (side0_sub x) s)
                  initial simInitial cost charges serialize exposed)
                (modelEnvT (F := F) (MultiTable.Seed (compiledRows (sched x.1))) D rustParser)
                () (forget realKDF (p_sub x)) d)))]
      unfold tableLawExp restrictLaw
      dsimp only
      have hattach : ∀ (ws : List (I × ℚ)) (hws : ∀ x ∈ ws, x.1 ∈ Phi_ideal.weights.map Prod.fst),
          (ws.map fun p => p.2 *
            if hi : p.1 ∈ Phi_ideal.weights.map Prod.fst then
              let rows := compiledRows (sched p.1)
              let fb := fixedFallback (sched p.1).length (hnonempty p.1)
              let en := fixedEntry (sched p.1).length (hnonempty p.1)
              let side0 := finite_compiled_schedule_side (sched p.1) fb en (hdistinct p.1 (Or.inl hi))
                platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
                (hreturned p.1 (Or.inl hi)) (hwt p.1 (Or.inl hi)) (het p.1 (Or.inl hi)) walletMu walletNu
                (hmu p.1 (Or.inl hi)) (hnu p.1 (Or.inl hi)) wallet_product 0 (le_refl 0)
              let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
              let side_s := sideTag side0 s
              let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A' := pageOutMaskWrap2 walletPostProg7Map (sched p.1) fb RP.base.allowed RP.base.allowedDecidable
                rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched p.1)) (aux p.1)) 0 (availState s0)
              let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                (own (publicSchedule (sched p.1)) (aux p.1)) () A'
              let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
              let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest p.1) wallet_s
              lawB_s.mass (fun d => HonestNoteWitnessWin4
                ((List.finRange NU).map (key p.1), protectedInputs (sched p.1) (extra p.1))
                (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
                  (simJournal RPL_s Env () Cmod_s d)))
            else 0).sum =
          ((ws.attach.map fun ⟨p, hp⟩ => ((⟨p.1, hws p hp⟩ : Supp), p.2)).map fun q => q.2 *
            (MultiRpl.lawInd (MultiTable.protocols (compiledRows (sched q.1.1))) dom b.calls (rest q.1.1) wallet_s).mass
              (fun d => HonestNoteWitnessWin5Step
                ((List.finRange NU).map (key q.1.1), protectedInputsStep (sched q.1.1) (extra q.1.1))
                (candidatesNoOwn5Step
                  (MultiRpl.provider (compiledRows (sched q.1.1))
                    (fixedFallback (sched q.1.1).length (hnonempty q.1.1))
                    (fixedEntry (sched q.1.1).length (hnonempty q.1.1)) (sideTag (side0_sub q.1) s)
                    initial simInitial cost charges serialize exposed)
                  (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
                  (simJournal
                    (MultiRpl.provider (compiledRows (sched q.1.1))
                      (fixedFallback (sched q.1.1).length (hnonempty q.1.1))
                      (fixedEntry (sched q.1.1).length (hnonempty q.1.1)) (sideTag (side0_sub q.1) s)
                      initial simInitial cost charges serialize exposed)
                    (modelEnvT (F := F) (MultiTable.Seed (compiledRows (sched q.1.1))) D rustParser)
                    () (forget realKDF (p_sub q.1)) d)))).sum := by
        intro ws
        induction ws with
        | nil => intro _; rfl
        | cons a restW ih =>
          intro hws
          simp only [List.map_cons, List.sum_cons, List.attach_cons, List.map_map]
          have ha : a.1 ∈ Phi_ideal.weights.map Prod.fst := hws a (List.mem_cons_self ..)
          have hF := observeExplicitAt_forget (sched a.1) (hnonempty a.1) availState ioOk ioNext s0
            A_avail rngCap d0 (ownDrv (publicSchedule (sched a.1)) (aux a.1))
            (drv (publicSchedule (sched a.1)) (aux a.1))
            (fun _ r => Allowed (schedulePolicy (compiledRows (sched a.1))
              (fixedEntry (sched a.1).length (hnonempty a.1))) r)
            (fun _ _ => Classical.propDecidable _) s
          have hA := pageOutMaskWrap2_congr_allowed walletPostProg7Map (sched a.1)
            (fixedFallback (sched a.1).length (hnonempty a.1))
            (fun _ r => Allowed (schedulePolicy (compiledRows (sched a.1))
              (fixedEntry (sched a.1).length (hnonempty a.1))) r)
            (MultiTable.provider (compiledRows (sched a.1))
              (fixedFallback (sched a.1).length (hnonempty a.1))
              (fixedEntry (sched a.1).length (hnonempty a.1))
              (side0_sub ⟨a.1, ha⟩) initial simInitial cost charges serialize exposed).base.allowed
            (fun _ _ => Classical.propDecidable _)
            (MultiTable.provider (compiledRows (sched a.1))
              (fixedFallback (sched a.1).length (hnonempty a.1))
              (fixedEntry (sched a.1).length (hnonempty a.1))
              (side0_sub ⟨a.1, ha⟩) initial simInitial cost charges serialize exposed).base.allowedDecidable
            (multiTable_provider_allowed (compiledRows (sched a.1))
              (fixedFallback (sched a.1).length (hnonempty a.1))
              (fixedEntry (sched a.1).length (hnonempty a.1))
              (side0_sub ⟨a.1, ha⟩) initial simInitial cost charges serialize exposed).symm
            rngCap (aCap A_avail) ioOk ioNext
            (camp (publicSchedule (sched a.1)) (aux a.1)) 0 (availState s0)
          have htail := ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
          simp only [List.map_map] at htail
          rw [dite_eq_left ha]
          dsimp only [side0_sub, p_sub] at hF hA ⊢
          rw [hF, hA, htail]
          congr 2
      exact hattach Phi_ideal.weights (fun x hx => List.mem_map_of_mem hx)
    have hEscEq :
        (Law.sigmaD (restrictLaw Phi_ideal) (fun x =>
          MultiRpl.lawInd (MultiTable.protocols (compiledRows (sched x.1))) dom b.calls (rest x.1) wallet_s)).mass
          (fun z =>
            campaignEscapes
              (MultiRpl.provider (compiledRows (sched z.1.1))
                (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
                (fixedEntry (sched z.1.1).length (hnonempty z.1.1)) (sideTag (side0_sub z.1) s)
                initial simInitial cost charges serialize exposed)
              (modelEnvT (F := F) (MultiTable.Seed (compiledRows (sched z.1.1))) D rustParser)
              () (forget realKDF (p_sub z.1)) dom { z.2 with oracle := fixedOutside dom outside z.2.oracle }) =
        (Law.sigmaD Phi_ideal (drawLaw sched rest b dom s c')).mass (fun ω =>
          if hi : ω.1 ∈ Phi_ideal.weights.map Prod.fst then
            let rows := compiledRows (sched ω.1)
            let fb := fixedFallback (sched ω.1).length (hnonempty ω.1)
            let en := fixedEntry (sched ω.1).length (hnonempty ω.1)
            let side0 := finite_compiled_schedule_side (sched ω.1) fb en (hdistinct ω.1 (Or.inl hi))
              platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
              (hreturned ω.1 (Or.inl hi)) (hwt ω.1 (Or.inl hi)) (het ω.1 (Or.inl hi)) walletMu walletNu
              (hmu ω.1 (Or.inl hi)) (hnu ω.1 (Or.inl hi)) wallet_product 0 (le_refl 0)
            let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
            let side_s := sideTag side0 s
            let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
            let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
            let A' := pageOutMaskWrap2 walletPostProg7Map (sched ω.1) fb RP.base.allowed RP.base.allowedDecidable
              rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched ω.1)) (aux ω.1)) 0 (availState s0)
            let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
              (own (publicSchedule (sched ω.1)) (aux ω.1)) () A'
            let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
            let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
            campaignEscapes RPL_s Env () Cmod_s dom { ω.2 with oracle := fixedOutside dom outside ω.2.oracle }
          else False) := by
      rw [← restrictLaw_sigmaD_mass Phi_ideal (drawLaw sched rest b dom s c')]
      have hDrawEq : (fun x : Supp => MultiRpl.lawInd (MultiTable.protocols (compiledRows (sched x.1))) dom b.calls (rest x.1) wallet_s) =
          (fun x : Supp => drawLaw sched rest b dom s c' x.1) := by
        funext x; unfold drawLaw; rfl
      rw [hDrawEq]
      congr 1
      funext z
      simp only [dite_eq_left z.1.2]
      have hF := observeExplicitAt_forget (sched z.1.1) (hnonempty z.1.1) availState ioOk ioNext s0
        A_avail rngCap d0 (ownDrv (publicSchedule (sched z.1.1)) (aux z.1.1))
        (drv (publicSchedule (sched z.1.1)) (aux z.1.1))
        (fun _ r => Allowed (schedulePolicy (compiledRows (sched z.1.1))
          (fixedEntry (sched z.1.1).length (hnonempty z.1.1))) r)
        (fun _ _ => Classical.propDecidable _) s
      have hA := pageOutMaskWrap2_congr_allowed walletPostProg7Map (sched z.1.1)
        (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
        (fun _ r => Allowed (schedulePolicy (compiledRows (sched z.1.1))
          (fixedEntry (sched z.1.1).length (hnonempty z.1.1))) r)
        (MultiTable.provider (compiledRows (sched z.1.1))
          (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
          (fixedEntry (sched z.1.1).length (hnonempty z.1.1))
          (side0_sub z.1) initial simInitial cost charges serialize exposed).base.allowed
        (fun _ _ => Classical.propDecidable _)
        (MultiTable.provider (compiledRows (sched z.1.1))
          (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
          (fixedEntry (sched z.1.1).length (hnonempty z.1.1))
          (side0_sub z.1) initial simInitial cost charges serialize exposed).base.allowedDecidable
        (multiTable_provider_allowed (compiledRows (sched z.1.1))
          (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
          (fixedEntry (sched z.1.1).length (hnonempty z.1.1))
          (side0_sub z.1) initial simInitial cost charges serialize exposed).symm
        rngCap (aCap A_avail) ioOk ioNext
        (camp (publicSchedule (sched z.1.1)) (aux z.1.1)) 0 (availState s0)
      dsimp only [p_sub, side0_sub] at hF hA ⊢
      rw [hF, hA]
    rw [hLHS]
    exact hAbs.trans (add_le_add le_rfl (hEscEq.le.trans hEsc))
  have hIdealBound :
      tableLawExp Phi_ideal (fun i =>
        if _hi : i ∈ Phi_ideal.weights.map Prod.fst then (lawPage i).mass (theftWin i) else 0) ≤
      ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
        (epsB4 NU (QA + 101 * b.submissions) + epsP2Coll Q_P_theft) := by
    have hEqSupp :
        tableLawExp Phi_ideal (fun i =>
          if _hi : i ∈ Phi_ideal.weights.map Prod.fst then (lawPage i).mass (theftWin i) else 0) =
        tableLawExp Phi_ideal (fun i =>
          if hi : i ∈ Phi_ideal.weights.map Prod.fst then
            let rows := compiledRows (sched i)
            let fb := fixedFallback (sched i).length (hnonempty i)
            let en := fixedEntry (sched i).length (hnonempty i)
            let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i (Or.inl hi))
              platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
              (hreturned i (Or.inl hi)) (hwt i (Or.inl hi)) (het i (Or.inl hi)) walletMu walletNu
              (hmu i (Or.inl hi)) (hnu i (Or.inl hi)) wallet_product 0 (le_refl 0)
            let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
            (lawPage i).mass (fun d => HonestNoteTheftContractFor wireIStatement
              ((List.finRange NU).map (key i), protectedInputs (sched i) (extra i))
              (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                (fun sd : MultiTable.Seed rows => sd.realCoins)
                (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
                (fun _ _ => ()) (pubOfIdx d0) rustVerdict
                (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
                (camp (publicSchedule (sched i)) (aux i)) d))
          else 0) := by
      apply tableLawExp_congr_support_b5 Phi_ideal
      intro i hi
      have hS : inSupp i := Or.inl hi
      simp only [dite_eq_left hi, theftWin, dite_eq_left hS]
    rw [hEqSupp]
    have hComb := hAvg.trans (add_le_add le_rfl hWitMean)
    have hAbsEsc := escape_le_walletMargin_b5 b
    dsimp only [epsWit, escBound] at hComb ⊢
    linarith only [hComb, hAbsEsc]
  have hRealEq : tableLawExp Phi_real (fun i => (lawPage i).mass (theftWin i)) =
      (Law.sigmaD Phi_real lawPage).mass (fun z => theftWin z.1 z.2) :=
    (sigmaD_mass Phi_real lawPage theftWin).symm
  have hIdealEq : (Law.sigmaD Phi_ideal lawPage).mass (fun z => theftWin z.1 z.2) =
      tableLawExp Phi_ideal (fun i =>
        if _hi : i ∈ Phi_ideal.weights.map Prod.fst then (lawPage i).mass (theftWin i) else 0) := by
    rw [sigmaD_mass Phi_ideal lawPage theftWin]
    exact tableLawExp_congr_support_b5 Phi_ideal _ _ (fun i hi => by simp only [hi, ↓reduceDIte])
  have hMain : tableLawExp Phi_real (fun i => (lawPage i).mass (theftWin i)) ≤
      ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
      (epsB4 NU (QA + 101 * b.submissions) + epsP2Coll Q_P_theft) +
      epsHKDFKeyIndepSha256 NU t Q_hkdf := by
    have h1 := le_trans (le_of_eq hRealEq) (hkdfKeyIndependence_mass_le hHKDF)
    rw [hIdealEq] at h1
    exact h1.trans (add_le_add hIdealBound le_rfl)
  refine ⟨hMain, ?_⟩
  intro hNU hP2
  have hD4 := epsB4_add_epsP2Coll_split_le_d4_b5 NU (QA + 101 * b.submissions) Q_P_theft (by omega) hP2
  have hSplit :
      (((b.work + b.submissions + b.calls : ℚ) +
        ((((QA + 101 * b.submissions : Nat) : ℚ) + 1) / (2 : ℚ) ^ 115 +
          3 * (Q_P_theft : ℚ) / (2 : ℚ) ^ 34)) / (2 : ℚ) ^ 100) =
      ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
      ((((QA + 101 * b.submissions : Nat) : ℚ) + 1) / (2 : ℚ) ^ 115 +
        3 * (Q_P_theft : ℚ) / (2 : ℚ) ^ 34) / (2 : ℚ) ^ 100 := by
    ring
  rw [hSplit]
  linarith only [hMain, hD4]

#print axioms escape_le_walletMargin_b5
#print axioms epsB4_add_epsP2Coll_split_le_d4_b5
#print axioms honest_note_theft_b5_bounded

end AspisE2E.TheoremB5
