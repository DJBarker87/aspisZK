import E2ETheoremB6AbortCapped

/-! Average the wallet theft bound over schedules and retain the linear
wallet estimate after paying for escape from the simulated oracle domain. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.TheoremB6AbortCapped

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open ProverAspis PVQM31
open V1Close
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.NativeSol
open AspisR1 OraclePortStoredExperimentC4 SpendRelation AspisWideTower CompPoly
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling (mean)
open PVSim PVSim.Prelude PVSim.Causal
open AspisE2E.PortH AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha (ShaCall ShaHistory ShaFrame TerminalCall canonicalShaCampaign)
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisE2E.TheoremB2Repair
open AspisE2E.TheoremB3 (toV8Prog toHonestProg callReceiptContext extractedPoolCalls)
open AspisE2E.TheoremB4
open AspisE2E.TheoremB5
open AspisE2E.Bounded
open AspisE2E.WitnessHardnessN1 (Key KeyUniformIndep epsB4 epsB4_le_mult epsP2Coll_le_mult)
open AspisE2E.F2WitnessIdeal (QAlg KDFRandomOracle realKDF)
open AspisE2E.F2Keyed AspisE2E.F2KeyedE2EConstructed AspisE2E.F2Count AspisE2E.F2Law
open AspisE2E.F2Fac (typed)
open AspisE2E.F2Night (traceInputKey traceInputSalt compileReturn32_trace_nullifier typed_parse_nullifier)
open AspisE2E.F2Morning AspisE2E.F2Average
open AspisE2E.F2Morning.Driver AspisE2E.F2Morning.Probe
open AspisE2E.HKDFKeyIndep (HKDFKeyIndependence epsSha256Prf idealKeyProduct pushLaw
  push_idealKeyProduct_keyUniformIndep epsHKDFKeyIndepSha256 hkdfKeyIndependence_mass_le)
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure PTOP.R2L.FixWrap
open PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem
open ManySpend.RrFinalM ManySpend.RrFinalM2 ManySpend.RrFix ManySpend.Quick.AllSlots
open ManySpend.MultiRpl.RowPred ManySpend.RplCarrier ManySpend.RplBound ManySpend.MultiRplBound
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.BlitzEvent AspisRR.BlitzBoundary AspisRR.BlitzLevelBridge
open AspisRR.Table AspisRR.TableB4 AspisRR.TableRoot AspisRR.TableEnv AspisRR.TableGlue AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRRRustMass AspisWX AspisRROwnFree
open AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRFastDec
open AspisRRAvgDom (AvgDominates ind_nonneg ind_true ind_false)
open AspisRRPageOut AspisRRPageOut2Call
open AspisRRPageOut2Sim (B_pageout2_base B_pageout2_explicit Klevel_split_kLive)
open AspisRRPageOut3Call (Fwallet walletPostReply Fwallet_fresh_nz_step
  fnLog_wallet_logsMatch_allSlots_of_keysFresh_nz)
open AspisRRPageOut3FreshSim (callerFreshLiveBelow_pageOutMaskWrap2)
open AspisRRPageOut3PrepProg (walletPostProg7 evalProgram_walletPostProg7 queries_walletPostProg7_le)
open AspisRRPageOut3Sim7 (ksbridge_level_callerFreshLive_with_pf)
open AspisRRPageOut3Sim7Inv (walletPostProg7_freshNonDead_le_42 callerFreshLive_pageOutMaskWrap2_7_of_no_pf)
open AspisRRPageOut3Final (walletRareEventBound walletExplicitError)
open AspisRRPageOut3Final7 (walletExplicitError7 walletPostProg7Map)
open AspisRRPageOut3Contract
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7 AspisRR.FixE
open AspisRR.BlitzB2a AspisRR.BlitzB2aW2 AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisRR.BlitzB2d AspisRR.BlitzB3fix AspisRR.BlitzAll4 AspisRR.BlitzGlue
open AspisRR.RoundKS14 (decision separatedNode)
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap AspisRR.FixD
open AspisRRPageOut2Parse (deliveredPatchGrammarOK_congr_stmt deliveredTranscriptPred_congr_stmt)
open AspisRRPageOut2FreshSim (callerFreshLive CallerFreshLiveBelow)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21
  compactProofVecOfPublication Finset.univ Fintype.card
  realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
  restoreView witnessPacket
  campaignEscapes Law.sigmaD AspisE2E.HKDFKeyIndep.uniformKeys idealKeyProduct pushLaw
  observeTheftPkProbeQAlg5 observeTheftCollisionStrategy5 observeCommonLaw

/-! ## 3. Generic `LogsMatch` and Direct `Fwallet` F2 Theft Bound under `HonestProverAllocSucceeds` -/

private theorem trace_bind_run6 {Public Request Publication Q A Ctx α β : Type}
    (t : Trace Public Request Publication Q A Ctx α)
    (k : α → Trace Public Request Publication Q A Ctx β) (H : Q → A) :
    (t.bind k).run H =
      let r1 := t.run H
      let r2 := (k r1.1).run H
      (r2.1, r1.2 ++ r2.2) := by
  induction t with
  | done a => rfl
  | read o q next ih => simp only [Trace.bind, Trace.run, ih]; rfl
  | mark e next ih => simp only [Trace.bind, Trace.run, ih]; rfl

/-- Generic `LogsMatch` for ANY honest wallet satisfying `HonestWalletStepContract`. -/
theorem fnLog_stepContract_logsMatch_allSlots_of_keysFresh_nz {S UA W : Type}
    (postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI))
    (hpostEval : ∀ (c : CompiledPayment) (w : WireI) (H : Bytes → State),
      ManySpend.TraceFold.evalProgram H (postProg c w) = walletPostReply c.payment c.compiled w H)
    (hpostQ : ∀ (c : CompiledPayment) (w : WireI) (H : Bytes → State),
      ManySpend.FiniteTree.queries H (postProg c w) ≤ pubFinishQueriesCore)
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (seen : S → Finset State) (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (A : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (Fwal : ManySpend.Request → (Bytes → State) → PC50 → (Nat × S) → Reply WireI × (Nat × S))
    (hStepC : HonestWalletStepContract schedule fallback entry seen availState ioOk ioNext A rngCap Fwal)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (d0 : Input)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (dom : Finset Bytes) (b : HonestCall.Budget)
    (s0 : S)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hC : OwnInClass own b C)
    (H : Bytes → State) (K : Fin b.calls → Fin 8 → State) (rc : Fin b.calls → PC50)
    (hfresh : KeysFresh (seen s0) K)
    (hnz : AllBatchNonZeroTape0 K rc) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let C' := pageOutMaskWrap2 postProg schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let d := drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc
    LogsMatch
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        Fwal (fun _ _ => ()) (pubOfIdx d0) verdict own (0, s0) () C d)
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) verdict own initial.nonces () C' d) := by
  intro rows serialize RP C' d
  have hgen : ∀ (C0 : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (q k n i j o idx : Nat) (s : S) (stM : NonceStore),
      OwnCampBounded own q k n C0 →
      i + n ≤ b.calls →
      seen s ∪ pairStoreSeen stM ⊆ seen s0 ∪ prevBatchNonces K i →
      LogsMatch
        ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          Fwal (fun _ _ => ()) (pubOfIdx d0) verdict own d C0 () (idx, s) i j o).run d.oracle).2
        ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (FmodelAllSlots rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) verdict own d
          (pageOutMaskWrap2 postProg schedule fallback RP.base.allowed RP.base.allowedDecidable
            rngCap (aCap A) ioOk ioNext C0 idx (availState s)) () stM i j o).run d.oracle).2 := by
    intro C0
    induction C0 with
    | stop bOut =>
      intro _ _ _ _ _ _ _ _ _ _ _ _
      simp only [pageOutMaskWrap2, fnGame, Trace.run]
      exact logsMatch_refl _
    | ask qry next ih =>
      intro q k n i j o idx s stM hB hin hsub
      cases q with
      | zero => exact False.elim hB
      | succ q' =>
        simp only [pageOutMaskWrap2, fnGame, Trace.run]
        exact logsMatch_cons_same _ (ih (d.oracle qry) q' k n i j o idx s stM (hB _) hin hsub)
    | advance proposed next ih =>
      intro q k n i j o idx s stM hB hin hsub
      simp only [pageOutMaskWrap2, fnGame, Trace.run]
      exact logsMatch_cons_same _ (ih q k n i j o idx s stM hB hin hsub)
    | prove x w next ih =>
      intro q k n i j o idx s stM hB hin hsub
      rcases hB with ⟨q1, q2, _, _, hnext⟩
      simp only [pageOutMaskWrap2, fnGame]
      rw [trace_bind_run6, trace_bind_run6]
      dsimp only
      apply logsMatch_append_left
      simp only [Trace.run]
      exact logsMatch_cons_same _ (ih _ q2 k n i j (o + 1) idx s stM (hnext _) hin hsub)
    | submit code next ih =>
      intro q k n i j o idx s stM hB hin hsub
      cases k with
      | zero => exact False.elim hB
      | succ k' =>
        rcases hB with ⟨q1, q2, _, _, hnext⟩
        simp only [pageOutMaskWrap2, fnGame]
        rw [trace_bind_run6, trace_bind_run6]
        dsimp only
        apply logsMatch_append_left
        simp only [Trace.run]
        exact logsMatch_cons_same _ (ih _ q2 k' n i (j + 1) o idx s stM (hnext _) hin hsub)
    | call r deliver next ih =>
      intro q k n i j o idx s stM hB hin hsub
      cases n with
      | zero => exact False.elim hB
      | succ n' =>
        have hi : i < b.calls := by omega
        have hpc : (d.samplerCoins i).realCoins = setNonces (rc ⟨i, hi⟩) (K ⟨i, hi⟩) :=
          drawWithUploadKeys_samplerCoins_realCoins (MultiTable.protocols rows) dom b.calls rest H K rc i hi
        have hbf : BatchFresh (seen s ∪ pairStoreSeen stM) (d.samplerCoins i).realCoins := by
          rw [hpc]
          exact batchFresh_of_keysFresh hi hfresh hsub
        have hnz_i : BatchNonZeroTape0 (d.samplerCoins i).realCoins := by
          rw [hpc]
          exact hnz ⟨i, hi⟩
        have hbn : batchNonces (d.samplerCoins i).realCoins ⊆ prevBatchNonces K (i + 1) := by
          rw [hpc, batchNonces_setNonces]
          exact Finset.Subset.trans Finset.subset_union_right (prevBatchNonces_succ K i hi)
        by_cases hallowD : @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = true
        · have hallow : Allowed (Multi.schedulePolicy rows entry) r := of_decide_eq_true hallowD
          have hstep := hStepC idx r hallow d.oracle (d.samplerCoins i).realCoins s stM hbf hnz_i
          rcases hstep with ⟨hrepEq, hidxEq, havEq, hseenSub, hstMSub⟩
          have hsub' :
              seen (Fwal r d.oracle (d.samplerCoins i).realCoins (idx, s)).2.2 ∪
                pairStoreSeen (FmodelAllSlots rows fallback entry serialize r
                  d.oracle (d.samplerCoins i).realCoins stM).2 ⊆
              seen s0 ∪ prevBatchNonces K (i + 1) := by
            intro x hx
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · rcases Finset.mem_union.mp (hseenSub hx1) with hxs | hxbn
              · rcases Finset.mem_union.mp (hsub (Finset.mem_union_left _ hxs)) with h0 | hprev
                · exact Finset.mem_union_left _ h0
                · exact Finset.mem_union_right _
                    (Finset.Subset.trans (prevBatchNonces_mono K (Nat.le_succ i)) (Finset.Subset.refl _) hprev)
              · exact Finset.mem_union_right _ (hbn hxbn)
            · rcases Finset.mem_union.mp (hstMSub hx2) with hxm | hxbn
              · rcases Finset.mem_union.mp (hsub (Finset.mem_union_right _ hxm)) with h0 | hprev
                · exact Finset.mem_union_left _ h0
                · exact Finset.mem_union_right _
                    (Finset.Subset.trans (prevBatchNonces_mono K (Nat.le_succ i)) (Finset.Subset.refl _) hprev)
              · exact Finset.mem_union_right _ (hbn hxbn)
          simp only [pageOutMaskWrap2, hallowD, ↓reduceIte]
          dsimp only [fnGame]
          simp only [hallowD, ↓reduceIte, Trace.run]
          apply logsMatch_cons_same
          apply logsMatch_cons_same
          apply logsMatch_cons_replyReturned
          set zP := Fwal r d.oracle (d.samplerCoins i).realCoins (idx, s)
          set zM := FmodelAllSlots rows fallback entry serialize r
            d.oracle (d.samplerCoins i).realCoins stM
          set rC := min (rngCap idx) (aCap A)
          set sC := storeCapFrom ioOk ioNext 8 (availState s)
          set visCore := truncateReply (min rC sC) zM.1
          have hpairEq : zP.2 = (idx + 1, zP.2.2) := Prod.ext hidxEq rfl
          rw [hpairEq]
          cases hvis : visCore with
          | none =>
            have hrepN : zP.1 = none := by rw [hrepEq, hvis]
            rw [hrepN, ← havEq]
            exact ih (if deliver then some none else none) q k n' (i + 1) j o (idx + 1) zP.2.2 zM.2
              (hB _) (by omega) hsub'
          | some w =>
            let jRow := Multi.lookup rows fallback r.publicInput
            let cp := schedule[jRow.val]'jRow.isLt
            have hrepS : zP.1 = walletPostReply cp.payment cp.compiled w d.oracle := by
              rw [hrepEq, hvis]
            have htail :
                LogsMatch
                  ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                    (fun sd : MultiTable.Seed rows => sd.realCoins)
                    Fwal (fun _ _ => ()) (pubOfIdx d0) verdict own d
                    (next (if deliver then some zP.1 else none)) () (idx + 1, zP.2.2) (i + 1) j o).run d.oracle).2
                  ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                    (fun sd : MultiTable.Seed rows => sd.realCoins)
                    (FmodelAllSlots rows fallback entry serialize) (fun _ _ => ()) (pubOfIdx d0)
                    verdict own d
                    (pageOutMaskWrap2 postProg schedule fallback RP.base.allowed RP.base.allowedDecidable
                      rngCap (aCap A) ioOk ioNext
                      (next (if deliver then some (ManySpend.TraceFold.evalProgram d.oracle (postProg cp w)) else none))
                      (idx + 1) (nextAvailState ioNext rC sC zM.1 (availState s)))
                    () zM.2 (i + 1) j o).run d.oracle).2 := by
              rw [hrepS, ← hpostEval cp w d.oracle, ← havEq]
              exact ih (if deliver then some (ManySpend.TraceFold.evalProgram d.oracle (postProg cp w)) else none)
                q k n' (i + 1) j o (idx + 1) zP.2.2 zM.2 (hB _) (by omega) hsub'
            exact AspisRRPageOut.fnGame_inlineProgFuel_logsMatch_right RP.base.publicOf RP.base.allowed
              RP.base.allowedDecidable (fun sd : MultiTable.Seed rows => sd.realCoins)
              (FmodelAllSlots rows fallback entry serialize) (fun _ _ => ()) (pubOfIdx d0) verdict own d
              none pubFinishQueriesCore (postProg cp w)
              (fun visPage =>
                pageOutMaskWrap2 postProg schedule fallback RP.base.allowed RP.base.allowedDecidable
                  rngCap (aCap A) ioOk ioNext
                  (next (if deliver then some visPage else none))
                  (idx + 1) (nextAvailState ioNext rC sC zM.1 (availState s)))
              () zM.2 (i + 1) j o _ (hpostQ cp w d.oracle) htail
        · have hallowF : @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = false :=
            Bool.eq_false_iff.mpr hallowD
          simp only [pageOutMaskWrap2, hallowF, Bool.false_eq_true, ↓reduceIte]
          dsimp only [fnGame]
          simp only [hallowF, Bool.false_eq_true, ↓reduceIte, Trace.run]
          apply logsMatch_cons_same
          apply logsMatch_cons_same
          apply logsMatch_cons_replyReturned
          have hsub' : seen s ∪ pairStoreSeen stM ⊆ seen s0 ∪ prevBatchNonces K (i + 1) := by
            intro x hx
            rcases Finset.mem_union.mp (hsub hx) with h0 | hprev
            · exact Finset.mem_union_left _ h0
            · exact Finset.mem_union_right _
                (Finset.Subset.trans (prevBatchNonces_mono K (Nat.le_succ i)) (Finset.Subset.refl _) hprev)
          exact ih (if deliver then some none else none) q k n' (i + 1) j o idx s stM (hB _) (by omega) hsub'
  have hsub0 : seen s0 ∪ pairStoreSeen initial.nonces ⊆ seen s0 ∪ prevBatchNonces K 0 := by
    have hempty : pairStoreSeen initial.nonces = ∅ := by
      unfold pairStoreSeen; rw [hinitEmpty]; rfl
    rw [hempty, Finset.union_empty]
    exact Finset.subset_union_left
  exact hgen C b.work b.submissions b.calls 0 0 0 0 s0 initial.nonces hC (Nat.zero_add _ ▸ le_refl _) hsub0

private theorem not_honestNoteTheftContract_fnLog_of_false6 {W Seed Store : Type}
    (publicOf : Unit → Unit → ManySpend.Request → AspisRR.Public)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → PC50)
    (F : ManySpend.Request → (Bytes → State) → PC50 → Store → Reply WireI × Store)
    (pubOf : EntryContext → WireI)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (hfalse : ∀ H c, verdict H c = false)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (initial : Store) (keys : List Key × List (Key × Key))
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State Seed) :
    ¬ HonestNoteTheftContractFor wireIStatement keys
        (fnLog publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own initial () C d) := by
  have hno : ∀ (C0 : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (st : Store) (i j o : Nat) (pub : WireI),
      (.verdict pub true) ∉ visible
        ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
          C0 () st i j o).run d.oracle).2 := by
    intro C0
    induction C0 with
    | stop _ => intro _ _ _ _ _ h; exact List.not_mem_nil h
    | ask qry next ih =>
      intro st i j o pub h
      simp only [fnGame, HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry,
        List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact ih (d.oracle qry) st i j o pub h2
    | call r deliver next ih =>
      intro st i j o pub h
      dsimp only [fnGame] at h
      by_cases hallow : allowed () r
      · have hdec : @decide (allowed () r) (allowedDec () r) = true :=
          @decide_eq_true _ (allowedDec () r) hallow
        rw [if_pos hdec] at h
        simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry] at h
        cases deliver <;> simp only [List.mem_cons] at h
        · rcases h with h1 | h2
          · cases h1
          · exact ih _ _ (i + 1) j o pub h2
        · rcases h with h1 | h2 | h3
          · cases h1
          · cases h2
          · exact ih _ _ (i + 1) j o pub h3
      · have hdec : ¬ @decide (allowed () r) (allowedDec () r) = true := by
          intro hd; exact hallow (@of_decide_eq_true _ (allowedDec () r) hd)
        rw [if_neg hdec] at h
        simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry] at h
        cases deliver <;> simp only [List.mem_cons] at h
        · rcases h with h1 | h2
          · cases h1
          · exact ih _ st (i + 1) j o pub h2
        · rcases h with h1 | h2 | h3
          · cases h1
          · cases h2
          · exact ih _ st (i + 1) j o pub h3
    | prove x w next ih =>
      intro st i j o pub h
      dsimp only [fnGame] at h
      rw [trace_bind_run6] at h
      have hl := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := WireI) (Ctx := Unit) (.ownProver o) d.oracle (own o () x w)
      dsimp only [HonestCall.Trace.run] at h
      rw [hl.1, hl.2] at h
      unfold visible at h
      rw [List.filterMap_append] at h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_filterMap.mp h1 with ⟨e, he, hv⟩
        rcases List.mem_map.mp he with ⟨qa, _, rfl⟩
        simp [visibleEntry] at hv
      · simp only [List.filterMap_cons, visibleEntry, List.mem_cons] at h2
        rcases h2 with h2a | h2b
        · cases h2a
        · exact ih _ st i j (o + 1) pub h2b
    | submit code next ih =>
      intro st i j o pub h
      dsimp only [fnGame] at h
      rw [trace_bind_run6] at h
      have hl := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := WireI) (Ctx := Unit) .requester d.oracle code
      dsimp only [HonestCall.Trace.run] at h
      rw [hl.1, hl.2, hfalse] at h
      unfold visible at h
      rw [List.filterMap_append] at h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_filterMap.mp h1 with ⟨e, he, hv⟩
        rcases List.mem_map.mp he with ⟨qa, _, rfl⟩
        simp [visibleEntry] at hv
      · simp only [List.filterMap_cons, visibleEntry, List.mem_cons] at h2
        rcases h2 with h2a | h2b
        · cases h2a
        · exact ih _ st i (j + 1) o pub h2b
    | advance _ next ih =>
      intro st i j o pub h
      simp only [fnGame, HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry,
        List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact ih st i j o pub h2
  rintro ⟨k, pub, s, hk, _, _, _⟩
  exact hno C initial 0 0 0 pub (List.mem_iff_getElem?.mpr ⟨k, hk⟩)

private theorem law_mass_or_le6 {T : Type} (L : HonestCall.Law T) (P Q : T → Prop) :
    L.mass (fun x => P x ∨ Q x) ≤ L.mass P + L.mass Q := by
  rw [mass_expectation, mass_expectation, mass_expectation, ← expectation_add]
  refine expectation_mono _ _ _ (fun x => ?_)
  unfold PTOP.T1AssemblyPivot.indicator
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

private theorem law_mass_or3_le6 {T : Type} (L : HonestCall.Law T) (P Q R : T → Prop) :
    L.mass (fun x => P x ∨ Q x ∨ R x) ≤ L.mass P + L.mass Q + L.mass R := by
  have h1 := law_mass_or_le6 L P (fun x => Q x ∨ R x)
  have h2 := law_mass_or_le6 L Q R
  linarith

private theorem law_mass_mono6 {T : Type} (L : HonestCall.Law T) (P Q : T → Prop)
    (h : ∀ x, P x → Q x) : L.mass P ≤ L.mass Q := by
  rw [mass_expectation, mass_expectation]
  refine expectation_mono _ _ _ (fun x => ?_)
  unfold PTOP.T1AssemblyPivot.indicator
  by_cases hp : P x
  · simp [hp, h x hp]
  · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num

private theorem law_mass_nonneg6 {T : Type} (L : HonestCall.Law T) (P : T → Prop) :
    0 ≤ L.mass P := by
  rw [mass_expectation]
  have h0 : expectation L (fun _ => (0 : ℚ)) = 0 := expectation_const L 0
  rw [← h0]
  refine expectation_mono _ _ _ (fun x => ?_)
  unfold PTOP.T1AssemblyPivot.indicator
  split_ifs <;> norm_num

private theorem pageout2_pmtb_imp_union6 {W : Type} {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu mu_s : PC50 → ℚ} {nu nu_s : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (side_s : Multi.ScheduleSide rows fallback entry mu_s nu_s 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (keys : List Key × List (Key × Key)) (b : HonestCall.Budget)
    (A' : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA' : OwnInClass own b A')
    (tagFn : State → Nat)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows))
    (hPMBd : PureModelTheftBad rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 own keys b A' d)
    (htag : ∀ i < b.calls, TaggedCoins tagFn (d.samplerCoins i).realCoins) :
    let RP_s := MultiTable.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let A_s := untag (W' := Unit) tagFn (fun _ _ => ()) own () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    HonestNoteTheftContractFor RP_s.base.publicationStatement keys (realLog RP_s Env () Cmod_s d) ∨
    (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b)
      (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
     CircleStepHit (logReads (realLog RP_s Env () Cmod_s d))) ∨
    ∃ kF : Fin b.calls,
      TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
        Env Cmod_s kF d := by
  intro RP_s Env A_s Cctx_s Cmod_s
  have hInert := multiTable_observeInert rows fallback entry side_s initial simInitial
    cost charges serialize exposed
  have hCctxEq : Cctx_s = untagCtx tagFn (inlineFree (fun _ _ => ()) own A' () 0) :=
    inlineFree_ctxToOwn_local (fun _ _ => ()) ownTriv _ () 0
  have hbr := fnModel_reads_and_pole_tagged rows fallback entry side_s initial simInitial
    cost charges serialize exposed D d0 own tagFn d A'
    initial.nonces initial simInitial 0 0 0 0 b.work b.submissions b.calls OracleState.empty
    rfl rfl hA' (by intro t ht; simpa only [Nat.zero_add] using htag t ht)
  rcases hPMBd with hTheftM | hPoleM | hCollM | hCircM
  · left
    have hCtx : HonestNoteTheftContractFor RP_s.base.publicationStatement keys
        (ctxRealLog RP_s.base (fun _ _ => ()) (pubOf d0) (modelVerdict D d0) () Cctx_s d) := by
      rw [hCctxEq]
      exact (fnGame_honestNoteTheft_iff_ctxRealLog_untag rows fallback entry side_s initial simInitial
        cost charges serialize exposed tagFn (pubOfIdx d0) (modelVerdict D d0) own
        keys b A' hA' d htag).mp hTheftM
    rcases honestNoteTheft_ctx_imp_model_or_disagreeSym RP_s.base hInert Env
        (pubOf d0) adm (modelVerdict D d0) keys () Cctx_s d hCtx with hM | hD
    · exact hM
    · exact absurd hD (not_disagreeSym_modelVerdict rows fallback entry side_s initial simInitial
        cost charges serialize exposed D d0 Cctx_s d)
  · right; right
    rcases hbr.2 hPoleM with ⟨kSel, _, hklt, r', del', nxt', st', ss', j', o'', hsel, hall', htr'⟩
    refine ⟨⟨kSel, by omega⟩, r', del', nxt', st', ss', j', o'', ?_, hall', htr'⟩
    dsimp only [Cmod_s]; rw [hCctxEq]; exact hsel
  · right; left; left
    have hreq : fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0 =
        logReads (realLog RP_s Env () Cmod_s d) := by
      dsimp only [Cmod_s, realLog]; rw [hCctxEq]; exact hbr.1
    rw [← hreq]; exact hCollM
  · right; left; right
    have hreq : fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0 =
        logReads (realLog RP_s Env () Cmod_s d) := by
      dsimp only [Cmod_s, realLog]; rw [hCctxEq]; exact hbr.1
    rw [← hreq]; exact hCircM

/-- Generic compiled-schedule theft bound for ANY honest wallet satisfying `HonestWalletStepContract`
(ZERO `reserve72`, ZERO `hAlloc57`, ZERO `halloc`, ZERO `havail8`). -/
theorem honest_note_theft_stepContract_compiled_shared {S UA W : Type} {NU : Nat}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (ownerOf : Fin schedule.length → Fin NU)
    (keys : Fin NU → Key) (extra : List (Key × Key))
    (seen : S → Finset State) (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (s0 : S) (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (A_avail : Nat → Fin 16 → Bool)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length,
      I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (hRowKey : ∀ i : Fin schedule.length, traceInputKey (schedule[i.val]'i.isLt).compiled = keys (ownerOf i))
    (hmu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.mu = walletMu)
    (hnu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.nu = walletNu)
    (heg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (Fwal : ManySpend.Request → (Bytes → State) → PC50 → (Nat × S) → Reply WireI × (Nat × S))
    (hStepC : HonestWalletStepContract schedule fallback entry seen availState ioOk ioNext A_avail rngCap Fwal)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae walletMu walletNu
      hmu hnu wallet_product 0 (le_refl 0)
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 walletPostProg7Map schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed D d0 pad rest own
      (pageOutBudget b) A' ⊆ dom →
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    let keyList := ((List.finRange NU).map keys, protectedInputs schedule extra)
    lawPage.mass (fun d => HonestNoteTheftContractFor wireIStatement keyList
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      walletExplicitError7 b 1 (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          lawB_s.mass (fun d => HonestNoteWitnessWin4 keyList
            (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
              (simJournal RPL_s Env () Cmod_s d))))) := by
  intro rows side serialize RP A' hdom lawPage keyList
  let b' := pageOutBudget b
  let wallet := PublicCampaign.walletLaw walletMu walletNu side.keys
  let PMB := PureModelTheftBad rows fallback entry side initial simInitial cost charges serialize exposed
    D d0 own keyList b' A'
  have hA' : OwnInClass own b' A' :=
    pageOutMaskWrap2_inClass walletPostProg7Map schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext own b A 0 (availState s0) hA
  have hrowsTag : ∀ j : Fin schedule.length, (compiledRows schedule j).publicInput.tag = 2 := fun j => by
    change (Compile.sourcePublic (typed (schedule[j.val]'j.isLt))).tag = 2
    rfl
  have hearly : ∀ j : Fin schedule.length, (compiledRows schedule j).protocol.earlyGuard = realModelEarlyGuard :=
    fun j => heg j
  have hsuff : ∀ (j : Fin schedule.length) (ch : PublicChallenges7),
      (compiledRows schedule j).protocol.traceGuard ch = true →
      (compiledRows schedule j).protocol.guard4 ch = true →
      (ManySpend.input Compile.maskPivot (compiledRows schedule j).protocol.g (compiledRows schedule j).protocol.base
        (protocolLayout (compiledRows schedule j).protocol) (compiledRows schedule j).protocol.words
        (compiledRows schedule j).protocol.tower (compiledRows schedule j).protocol.ext
        (compiledRows schedule j).protocol.terminal (compiledRows schedule j).protocol.domain
        (compiledRows schedule j).protocol.queryPoint (compiledRows schedule j).protocol.foldPoint
        (compiledRows schedule j).protocol.earlyGuard (compiledRows schedule j).protocol.traceGuard
        (compiledRows schedule j).protocol.guard4 (compiledRows schedule j).aw (compiledRows schedule j).ae
        (compiledRows schedule j).witness (compiledRows schedule j).publicInput
        (compiledRows schedule j).wallet.history).publicCheck ch = true := by
    intro j ch htgCh hg4Ch
    have htg' : realModelTraceGuard ch = true := by
      have hEq : (compiledRows schedule j).protocol.traceGuard = realModelTraceGuard := htg j
      simpa [hEq] using htgCh
    have hg4' : realModelGuard4 ch = true ∧ realModelNonDegenerateCheck ch = true := by
      have hEq : (compiledRows schedule j).protocol.guard4 =
          fun c => realModelGuard4 c && realModelNonDegenerateCheck c := hg4 j
      have hboth : (realModelGuard4 ch && realModelNonDegenerateCheck ch) = true := by
        simpa [hEq] using hg4Ch
      exact Bool.and_eq_true_iff.mp hboth
    exact quickSufficient_real_uncond schedule (schedule[j.val]'j.isLt) (List.getElem_mem j.isLt)
      (compiledRows schedule j).witness (compiledRows schedule j).publicInput
      (compiledRows schedule j).wallet.history ch htg' hg4'.1 hg4'.2
  have hPMB_rc : ∀ d1 d2 : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows),
      d1.oracle = d2.oracle →
      d1.ownCoins = d2.ownCoins →
      (∀ i : Fin b.calls, (d1.samplerCoins i.val).realCoins = (d2.samplerCoins i.val).realCoins) →
      (∀ i : Fin b.calls, (d1.codeCoins i.val).realCoins = (d2.codeCoins i.val).realCoins) →
      (PMB d1 ↔ PMB d2) := by
    intro d1 d2 hor_eq _ hrc _
    have hcongr := fnModel_congr_reads rows fallback entry side initial simInitial
      cost charges serialize exposed D d0 own d1 d2 A' b'.work b'.submissions b'.calls
      initial.nonces 0 0 0 hA'
      (fun t ht => by simpa only [Nat.zero_add] using hrc ⟨t, ht⟩)
      (fun qry _ => by rw [hor_eq])
    have hlogEq :
        fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fmodel rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A' d1 =
        fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fmodel rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A' d2 :=
      congrArg Prod.snd hcongr.2.2
    dsimp only [PMB, PureModelTheftBad]
    rw [hlogEq, hcongr.1, hcongr.2.1]
  have hperm := lawInd_mass_wallet_le_permMean_tag (MultiTable.protocols rows) dom b.calls rest PMB hPMB_rc
  have hper_s : ∀ s : Equiv.Perm State,
      (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass PMB ≤
      B_pageout2_base b 1 (initial.nonces.length + simInitial.nonces.length) +
      ((7 * b.calls : Nat) : ℚ) * capMax +
      walletRareEventBound b +
      1 / (2 : ℚ) ^ 126 +
      (b.calls : ℚ) * KpolePageOut b +
      (let side_s := sideTag side s
       let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
       let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
       let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
       let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
       let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
       let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
       let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
       ((35 * b.calls : Nat) : ℚ) * capMax *
         lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d)) +
       mean (fun c' : Bank.Coins =>
         lawB_s.mass (fun d => HonestNoteWitnessWin4 keyList
           (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
             (simJournal RPL_s Env () Cmod_s d))))) := by
    intro s
    let side_s := sideTag side s
    let RP_s := MultiTable.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
    let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
    have hdom_s :
        rrTableCarrier rows fallback entry side_s initial simInitial cost charges serialize exposed
          D rustParser pad rest b' Cmod_s ⊆ dom := fun x hx =>
      hdom (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩)
    have hCctx_s : CtxInClass b' Cctx_s :=
      ctxCampBounded_inlineFree (fun _ _ => ()) ownTriv A_s b'.work b'.submissions b'.calls () 0
        (untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own ownTriv b' () A' hA')
    have hCmod_s : InClass b' Cmod_s := inClass_toModel (pubOf d0) adm b' Cctx_s hCctx_s
    have hEqTag :
        lawB_s.mass (fun d => PMB d ∧ ∀ i < b.calls,
          TaggedCoins (fun x => (tag s x).val) (d.samplerCoins i).realCoins) =
        lawB_s.mass PMB :=
      (lawInd_mass_eq_of_tagged (MultiTable.protocols rows) dom b.calls rest s wallet_product
        PMB (fun d => PMB d ∧ ∀ i < b.calls,
          TaggedCoins (fun x => (tag s x).val) (d.samplerCoins i).realCoins)
        (fun d htag => ⟨fun h => ⟨h, htag⟩, fun h => h.1⟩)).symm
    have hPMB_le : lawB_s.mass PMB ≤ lawB_s.mass (fun d =>
        HonestNoteTheftContractFor RP_s.base.publicationStatement keyList (realLog RP_s Env () Cmod_s d) ∨
        (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b')
          (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
         CircleStepHit (logReads (realLog RP_s Env () Cmod_s d))) ∨
        ∃ kF : Fin b.calls,
          TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
            Env Cmod_s kF d) := by
      rw [← hEqTag]
      refine law_mass_mono6 lawB_s _ _ (fun d ⟨hPMBd, htag⟩ =>
        pageout2_pmtb_imp_union6 rows fallback entry side side_s initial simInitial cost charges
          serialize exposed D d0 own keyList b' A' hA' (fun x => (tag s x).val) d hPMBd htag)
    have hunion := law_mass_or3_le6 lawB_s
      (fun d => HonestNoteTheftContractFor RP_s.base.publicationStatement keyList (realLog RP_s Env () Cmod_s d))
      (fun d =>
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b')
          (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
        CircleStepHit (logReads (realLog RP_s Env () Cmod_s d)))
      (fun d => ∃ kF : Fin b.calls,
        TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
          Env Cmod_s kF d)
    have hModel := honest_note_theft_table_wallet_7_shared rows fallback entry side_s
      initial simInitial cost charges serialize exposed D rustParser pad
      (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
      (1 / (2 : ℚ) ^ 126) (by positivity)
      (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
      rest keyList b dom Cmod_s
      distinct hrowsTag hw hs hc hCmod_s
      (fun d _ => realLog_honestBook_nullifiers_in_keys schedule fallback entry ownerOf keys extra
        returned hRowKey side_s initial simInitial cost charges serialize exposed Env Cmod_s d)
      (fun d _ => callerFreshLiveBelow_pageOutMaskWrap2 rows fallback entry side_s initial simInitial
        cost charges serialize exposed D rustParser walletPostProg7Map 42
        (fun c w H S => walletPostProg7_freshNonDead_le_42 c.payment c.compiled w H S)
        schedule fallback RP.base.allowed RP.base.allowedDecidable rngCap (aCap A_avail) ioOk ioNext own
        (fun x => (tag s x).val) (pubOf d0) adm b (availState s0) A hA d)
      (fun d _ H hNoPF => callerFreshLive_pageOutMaskWrap2_7_of_no_pf
        schedule fallback entry distinct side_s initial simInitial cost charges exposed D rustParser
        rngCap (aCap A_avail) ioOk ioNext own (fun x => (tag s x).val) (pubOf d0) adm b (availState s0) A hA d H hNoPF)
      hdom_s
    have hRare :
        lawB_s.mass (fun d =>
          BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
            (realNtot b') (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
          CircleStepHit (logReads (realLog RP_s Env () Cmod_s d))) ≤
        walletRareEventBound b :=
      real_rare_union_mass_sq rows fallback entry side_s initial simInitial
        cost charges serialize exposed D rustParser pad rest b' dom Cmod_s hCmod_s hdom_s (realNsq b')
        (fun d _ H => realLog_squeeze_le rows fallback entry side_s initial simInitial cost charges
          serialize exposed D rustParser b' Cmod_s hCmod_s d H)
    have hPole := tablePole_union_mass_le rows fallback entry distinct side_s initial simInitial
      cost charges serialize exposed D rustParser pad rest b' dom Cmod_s hCmod_s hdom_s
    unfold B_pageout2_explicit at hModel
    have hPole' :
        lawB_s.mass (fun d => ∃ kF : Fin b.calls,
          TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
            Env Cmod_s kF d) ≤ (b.calls : ℚ) * KpolePageOut b := hPole
    have hsum := le_trans hPMB_le (le_trans hunion (add_le_add (add_le_add hModel hRare) hPole'))
    linarith
  have hmean :
      permMean (fun s : Equiv.Perm State =>
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
          (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass PMB) ≤
      B_pageout2_base b 1 (initial.nonces.length + simInitial.nonces.length) +
      ((7 * b.calls : Nat) : ℚ) * capMax +
      walletRareEventBound b +
      1 / (2 : ℚ) ^ 126 +
      (b.calls : ℚ) * KpolePageOut b +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        ((35 * b.calls : Nat) : ℚ) * capMax *
          lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d))) +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          lawB_s.mass (fun d => HonestNoteWitnessWin4 keyList
            (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
              (simJournal RPL_s Env () Cmod_s d))))) := by
    have h1 := permMean_mono hper_s
    rw [permMean_add, permMean_const, permMean_add, ← add_assoc] at h1
    exact h1
  have hPF_bound :
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        ((35 * b.calls : Nat) : ℚ) * capMax *
          lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d))) ≤
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) := by
    have hpt : ∀ s : Equiv.Perm State,
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        ((35 * b.calls : Nat) : ℚ) * capMax *
          lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d)) ≤
        ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) := by
      intro s
      have hdom_s :
          rrTableCarrier rows fallback entry (sideTag side s) initial simInitial cost charges serialize exposed
            D rustParser pad rest b' (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
              (inlineFree (fun _ _ => ()) ownTriv (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A') () 0)) ⊆ dom :=
        fun x hx => hdom (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩)
      have hCmod_s := inClass_toModel (Witness := ManySpend.Witness F) (pubOf d0) adm b' _
        (ctxCampBounded_inlineFree (fun _ _ => ()) ownTriv _ b'.work b'.submissions b'.calls () 0
          (untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own ownTriv b' () A' hA'))
      have hpf := AspisRR.PfMass.pfMass_table_bound rows fallback entry (sideTag side s) initial simInitial
        cost charges serialize exposed D rustParser pad rest b' dom _ hw hs hc hCmod_s hdom_s
      exact mul_le_mul_of_nonneg_left hpf (mul_nonneg (Nat.cast_nonneg _) capMax_nonneg)
    calc _ ≤ permMean (fun _ : Equiv.Perm State =>
              ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)) :=
            permMean_mono hpt
      _ = _ := permMean_const _
  have hnn_hop : (0 : ℚ) ≤ pageKeyHopBoundPageOut b := by
    unfold pageKeyHopBoundPageOut pageKeyHopBound
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> positivity
  have hnn_fresh : (0 : ℚ) ≤ pageStoreFreshBound b (seen s0).card := by
    unfold pageStoreFreshBound; positivity
  have hnn_nz : (0 : ℚ) ≤ pageNonZeroExtra b.calls := by
    unfold pageNonZeroExtra; positivity
  have hnn_err : (0 : ℚ) ≤ (b.calls : ℚ) / (2 : ℚ) ^ 190 := by positivity
  have herr_le : 1 / (2 : ℚ) ^ 126 + errIdx b.calls ≤ 1 / (2 : ℚ) ^ 126 + (b.calls : ℚ) / (2 : ℚ) ^ 190 :=
    idx_closed_error_le b.calls hc
  by_cases hBox : ClaimsBoxOK
  · let CombEv : (Bytes → State) × (Fin b.calls → Fin 8 → State) × (Fin b.calls → PC50) → Prop :=
      fun x => ¬ KeysFresh (seen s0) x.2.1 ∨ ¬ AllBatchNonZeroTape0 x.2.1 x.2.2 ∨
        PMB (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest x.1 x.2.1 x.2.2)
    have hstep1 :
        lawPage.mass (fun d => HonestNoteTheftContractFor wireIStatement keyList
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
        (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv := by
      unfold lawPage uploadLawInd
      rw [mass_expectation, mass_expectation, expectation_push]
      refine expectation_mono _ _ _ (fun ⟨H, K, rc⟩ => ?_)
      unfold PTOP.T1AssemblyPivot.indicator
      by_cases hbad : HonestNoteTheftContractFor wireIStatement keyList
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A
            (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc))
      · have hcomb : CombEv (H, K, rc) := by
          by_cases hkf : KeysFresh (seen s0) K
          · by_cases hnz : AllBatchNonZeroTape0 K rc
            · right; right
              have hLM := fnLog_stepContract_logsMatch_allSlots_of_keysFresh_nz walletPostProg7Map
                (fun c w H => evalProgram_walletPostProg7 c.payment c.compiled w H)
                (fun c w H => queries_walletPostProg7_le c.payment c.compiled w H)
                schedule fallback entry seen availState ioOk ioNext A_avail rngCap Fwal hStepC
                side initial simInitial hinitEmpty cost charges exposed d0 rustVerdict own rest
                dom b s0 A hA H K rc hkf hnz
              have hall : HonestNoteTheftContractFor wireIStatement keyList
                  (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                    (fun sd : MultiTable.Seed rows => sd.realCoins)
                    (FmodelAllSlots rows fallback entry serialize)
                    (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A'
                    (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc)) :=
                (logsMatch_honestNoteTheftContract_iff wireIStatement keyList hLM).mp hbad
              exact fnLog_allSlots_rust_honestNoteTheft_imp_pureModelTheftBad rows fallback entry
                distinct side initial simInitial cost charges serialize exposed D d0 own
                ContractAny ContractReserve hBox hearly hsuff keyList b' A' hA'
                (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc) hall
            · right; left; exact hnz
          · left; exact hkf
        simp [hbad, hcomb]
      · simp only [hbad, ↓reduceIte]; split_ifs <;> norm_num
    let Fcomb : (Bytes → State) → (Fin b.calls → Fin 8 → State) → (Fin b.calls → PC50) → Bool :=
      fun H K rc => decide (CombEv (H, K, rc))
    let Qcomb : (Bytes → State) → (Fin b.calls → Fin 8 → State) → (Fin b.calls → PC50) → List Bytes :=
      fun H K rc =>
        (fnModelReadPairs rows fallback entry serialize D d0 own
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc)
          A' initial.nonces 0 0).map Prod.fst
    have hhop_dist := FixKeys.rom_upload_keys_game_hop_total
      dom rest.outside base program (tapeLaw wallet b.calls)
      Fcomb Fcomb Qcomb (realNtot b')
      (fun _ _ _ _ => rfl)
      (fun H1 H2 K rc hagree => by
        have hcongr := fnModel_congr_reads rows fallback entry side initial simInitial
          cost charges serialize exposed D d0 own
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H1 K rc)
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H2 K rc)
          A' b'.work b'.submissions b'.calls initial.nonces 0 0 0 hA'
          (fun t ht => by
            rw [Nat.zero_add]
            have ht' : t < b.calls := ht
            rw [drawWithUploadKeys_samplerCoins_realCoins _ _ _ _ _ _ _ t ht',
                drawWithUploadKeys_samplerCoins_realCoins _ _ _ _ _ _ _ t ht'])
          hagree
        have hlogEq :
            fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fmodel rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A'
              (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H1 K rc) =
            fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fmodel rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A'
              (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H2 K rc) :=
          congrArg Prod.snd hcongr.2.2
        have hiff : CombEv (H1, K, rc) ↔ CombEv (H2, K, rc) := by
          dsimp only [CombEv, PMB, PureModelTheftBad]
          rw [hlogEq, hcongr.1, hcongr.2.1]
        exact decide_eq_decide.mpr hiff)
      (fun H K rc => by
        dsimp only [Qcomb]
        rw [List.length_map]
        exact fnModelReadPairs_length_le rows fallback entry serialize D d0 own _ A'
          b'.work b'.submissions b'.calls initial.nonces 0 0 hA')
      (fun b => b = true)
    have hstep2 :
        (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv ≤
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv +
          pageKeyHopBoundPageOut b := by
      have hrealEq :
          (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass
            (fun x => Fcomb x.1 x.2.1 x.2.2 = true) =
          (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv :=
        congrArg _ (funext fun x => propext decide_eq_true_iff)
      have hidealEq :
          (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass
            (fun x => Fcomb x.1 x.2.1 x.2.2 = true) =
          (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv :=
        congrArg _ (funext fun x => propext decide_eq_true_iff)
      rw [hrealEq, hidealEq] at hhop_dist
      have hhop_dist' :
          max
            (((FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv) -
              ((FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv))
            (((FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv) -
              ((FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv)) ≤
          pageKeyHopBoundPageOut b := by
        unfold distributionDistance at hhop_dist
        unfold pageKeyHopBoundPageOut pageKeyHopBound
        exact hhop_dist
      have habs := (le_max_left _ _).trans hhop_dist'
      linarith
    have hstep3 :
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv ≤
        pageStoreFreshBound b (seen s0).card + pageNonZeroExtra b.calls +
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet).mass PMB := by
      have hor := law_mass_or3_le6
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls))
        (fun x => ¬ KeysFresh (seen s0) x.2.1)
        (fun x => ¬ AllBatchNonZeroTape0 x.2.1 x.2.2)
        (fun x => PMB (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest x.1 x.2.1 x.2.2))
      have hfresh_le := not_keysFresh_uploadIdealLaw_le (n := b.calls) dom rest.outside
        (tapeLaw wallet b.calls) (seen s0)
      have hnz_le := not_allBatchNonZeroTape0_uploadIdealLaw_le (n := b.calls) dom rest.outside
      have hideal_law := uploadIdealLaw_mass_eq_lawInd (MultiTable.protocols rows) dom b.calls rest
        PMB hPMB_rc
      unfold pageStoreFreshBound pageNonZeroExtra
      linarith
    unfold walletExplicitError7 walletExplicitError
    linarith
  · have hzero : lawPage.mass (fun d => HonestNoteTheftContractFor wireIStatement keyList
        (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) = 0 := by
      rw [mass_expectation]
      have hfalse : ∀ H c, rustVerdict H c = false :=
        fun H c => rustVerdict_false_of_not_claimsBoxOK hBox c H
      have hpt : ∀ d, PTOP.T1AssemblyPivot.indicator (HonestNoteTheftContractFor wireIStatement keyList
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) = 0 := by
        intro d
        unfold PTOP.T1AssemblyPivot.indicator
        rw [if_neg (not_honestNoteTheftContract_fnLog_of_false6 RP.base.publicOf RP.base.allowed
          RP.base.allowedDecidable (fun sd => sd.realCoins)
          Fwal (pubOfIdx d0) rustVerdict hfalse own (0, s0) keyList A d)]
      calc expectation lawPage _ = expectation lawPage (fun _ => 0) := by
            congr 1; funext d; exact hpt d
        _ = 0 := expectation_const lawPage 0
    have hnn_pmb : (0 : ℚ) ≤
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet).mass PMB :=
      law_mass_nonneg6 _ _
    rw [hzero]
    unfold walletExplicitError7 walletExplicitError
    linarith

private abbrev ScriptK6 :=
  Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend2.AspisPublication.Publication Bytes State Unit

private theorem tableLawExp_add6 {T : Type} (L : HonestCall.Law T) (f g : T → ℚ) :
    tableLawExp L (fun x => f x + g x) = tableLawExp L f + tableLawExp L g := by
  have h : ∀ l : List (T × ℚ), (l.map fun p => p.2 * (f p.1 + g p.1)).sum =
      (l.map fun p => p.2 * f p.1).sum + (l.map fun p => p.2 * g p.1).sum := by
    intro l; induction l with
    | nil => simp
    | cons p rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  exact h L.weights

private theorem tableLawExp_mono6 {T : Type} (L : HonestCall.Law T) {f g : T → ℚ}
    (h : ∀ x ∈ L.weights.map Prod.fst, f x ≤ g x) : tableLawExp L f ≤ tableLawExp L g := by
  have hgen : ∀ l : List (T × ℚ), (∀ p ∈ l, 0 ≤ p.2) → (∀ p ∈ l, f p.1 ≤ g p.1) →
      (l.map fun p => p.2 * f p.1).sum ≤ (l.map fun p => p.2 * g p.1).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons p rest ih =>
      intro hnn hfg
      simp only [List.map_cons, List.sum_cons]
      have hp := mul_le_mul_of_nonneg_left (hfg p (List.mem_cons_self ..)) (hnn p (List.mem_cons_self ..))
      have hr := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq)) (fun q hq => hfg q (List.mem_cons_of_mem _ hq))
      linarith
  exact hgen L.weights (fun p hp => L.nonnegative p hp) (fun p hp => h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))

private theorem tableLawExp_mean_comm6 {T A : Type} [Fintype A] [Nonempty A]
    (L : HonestCall.Law T) (f : T → A → ℚ) :
    tableLawExp L (fun x => mean (fun a => f x a)) =
    mean (fun a => tableLawExp L (fun x => f x a)) := by
  have h : ∀ l : List (T × ℚ),
      (l.map fun p => p.2 * mean (f p.1)).sum =
        mean (fun a => (l.map fun p => p.2 * f p.1 a).sum) := by
    intro l; induction l with
    | nil => simp [mean]
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      unfold mean
      rw [← mul_div_assoc, Finset.mul_sum, ← add_div, ← Finset.sum_add_distrib]
  exact h L.weights

private theorem permMean_le6 (f : Equiv.Perm State → ℚ) (c : ℚ) (hf : ∀ s, f s ≤ c) :
    permMean f ≤ c := by
  have h1 := permMean_mono hf
  rw [permMean_const] at h1
  exact h1

private theorem mean_le6 {α : Type} [Fintype α] [Nonempty α] (g : α → ℚ) (c : ℚ) (hg : ∀ a, g a ≤ c) :
    mean g ≤ c := by
  unfold mean
  have hcard : (0 : ℚ) < (Fintype.card α : ℚ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hcard]
  calc (∑ a : α, g a)
      ≤ ∑ _a : α, c := Finset.sum_le_sum (fun a _ => hg a)
    _ = c * (Fintype.card α : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- The linear wallet estimate plus the domain escape charge. The latter uses
1,526 reads per wallet call in the simulated experiment. -/
def theftSha6 (b : HonestCall.Budget) : ℚ :=
  (b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100 - walletMarginB5 b +
    ((1 : ℚ) / 10 ^ 5) *
      ((((b.work + 1526 * b.calls : Nat) : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) / (2 : ℚ) ^ 100)

theorem theftSha6_le (b : HonestCall.Budget) :
    theftSha6 b ≤ (b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100 := by
  unfold theftSha6
  linarith only [escape_le_walletMargin_b5 b]

/-- Averaged F2 theft bound for the unmodified emitted Rust client wallet `Fwallet` and
`rngCapOf5` under the single explicit named premise `hAlloc : HonestProverAllocSucceeds`
(not adopted, owner 19 Dec 2026). Five redundant prover binders (`intoIter`, `htry_arr`,
`guard2`, `hrev`, `hRevSpec`) remain replaced by the single owner-adopted row
`revBits : PTOP.R2L.C.StdU32ReverseBits`. -/
theorem honest_note_theft_b6_bounded {Base I S UA W ViewAux Aux : Type} (NU : Nat)
    (Phi_real : HonestCall.Law I) (baseLaw : HonestCall.Law Base)
    (mkI : Base × (Fin NU → Key) → I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key) (extra : I → List (Key × Key)) (nNotes : Nat)
    (view : Fin NU → I → ViewAux)
    (saltsOf : ViewAux → List Key) (planOf : ViewAux → Key → PreparedWalletPlan)
    (aux : I → Aux)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S) (hseen0 : (seen s0).card ≤ 2 ^ 80)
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
    (initial simInitial : WalletStore) (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (base program : I → Fin b.calls → State)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20) (hinit_sim : simInitial.nonces.length ≤ 2 ^ 32)
    (hc1 : 1 ≤ b.calls) (t Q_hkdf QA Q_P_adv Q_P_hon : Nat) :
    let Q_P_ext : Nat := Q_P_adv + Q_P_hon + 8000 * b.submissions
    let Q_P_theft : Nat := poseidonBudgetTheftB5 Q_P_adv Q_P_hon NU nNotes b.submissions
    let Phi_ideal := pushLaw (idealKeyProduct baseLaw NU) mkI
    let inSupp := fun i : I => i ∈ Phi_ideal.weights.map Prod.fst ∨ i ∈ Phi_real.weights.map Prod.fst
    let own := fun xs a o c x w => (ownDrv xs a o c x w).sha realKDF
    let camp := fun xs a => (drv xs a).project realKDF
    let serialize := payloadSerializer compactProofVecOfPublication
    let rngCap := rngCapOf5 avail
    let lawPage := fun i : I =>
      uploadLawInd (MultiTable.protocols (compiledRows (sched i))) dom b.calls (rest i) (base i) (program i)
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, (protectedInputs (sched i) (extra i)).length ≤ nNotes) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (k : Fin 8),
      (((sched i)[j.val]'j.isLt).effects.data k.val).available = fullAttemptAvail5 k.val) →
    ∀ (hdistinct : ∀ i, inSupp i →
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
        ((sched i)[j.val]'j.isLt).effects.nu = walletNu),
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
      ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
      ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i))) →
    (∀ i (hi : i ∈ Phi_ideal.weights.map Prod.fst),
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
          rngCap (aCap fullAttemptAvail5) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)) ⊆ dom) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst,
      OwnDriver.Within (ownDrv (publicSchedule (sched i)) (aux i)) (drv (publicSchedule (sched i)) (aux i)) QA) →
    (∀ u b0 ks, key (mkI (b0, ks)) u = ks u) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ row : Fin (sched i).length,
      traceInputKey (sched i)[row].compiled = key i (ownerOf i row)) →
    (∀ u b0 (ks ks' : Fin NU → Key), (∀ v, v ≠ u → ks v = ks' v) →
      (view u (mkI (b0, ks)), aux (mkI (b0, ks))) =
      (view u (mkI (b0, ks')), aux (mkI (b0, ks')))) →
    (∀ u, ∀ i ∈ Phi_ideal.weights.map Prod.fst,
      planOf (view u i) (R0P.ownerKey (key i u)) = userMaskPlan sched hnonempty ownerOf u i) →
    (∀ u, ∀ i ∈ Phi_ideal.weights.map Prod.fst,
      saltsOf (view u i) = traceMaskSalts (sched i)) →
    let theftWin := fun (i : I) (d : Draw Unit Bytes State (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        HonestNoteTheftContractFor wireIStatement ((List.finRange NU).map (key i), protectedInputs (sched i) (extra i))
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d)
      else False
    HKDFKeyIndependence (Law.sigmaD Phi_real lawPage) (Law.sigmaD Phi_ideal lawPage)
      epsSha256Prf NU t Q_hkdf (fun z => theftWin z.1 z.2) →
    (∀ s c' u,
      KDFRandomOracle (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s))
        (fun z => key z.1 u)
        (fun z => ((view u z.1, aux z.1), z.2))
        (observeTheftPkProbeQAlg5 Phi_ideal sched saltsOf planOf availState ioOk ioNext s0 fullAttemptAvail5 rngCap
          initial simInitial D d0 x0 interp hok ownDrv drv b hc1 dom outside s c' QA)) →
    (∀ s c',
      AspisE2E.Bounded.CollisionBound
        (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s)).mass
        nullifierPair 2 Q_P_ext (theftCollisionAllowance NU nNotes b.submissions)
        (observeTheftCollisionStrategy5 Phi_ideal sched hnonempty key extra aux availState ioOk ioNext s0
          contents_exact htz fullAttemptAvail5 rngCap initial simInitial cost charges exposed
          D d0 x0 interp hok rest ownDrv drv b dom outside
          (fun i hi => hdistinct i (Or.inl hi)) (fun i hi => hreturned i (Or.inl hi))
          (fun i hi => hwt i (Or.inl hi)) (fun i hi => het i (Or.inl hi))
          (fun i hi => hmu i (Or.inl hi)) (fun i hi => hnu i (Or.inl hi)) s c')) →
    tableLawExp Phi_real (fun i => (lawPage i).mass (theftWin i)) ≤
      theftSha6 b +
      (epsB4 NU (QA + 101 * b.submissions) + epsP2Coll Q_P_theft) +
      epsHKDFKeyIndepSha256 NU t Q_hkdf ∧
    (NU ≤ 2 ^ 20 → Q_P_theft ≤ 2 ^ 114 →
      tableLawExp Phi_real (fun i => (lawPage i).mass (theftWin i)) ≤
        (((b.work + b.submissions + b.calls : ℚ) +
          ((((QA + 101 * b.submissions : Nat) : ℚ) + 1) / (2 : ℚ) ^ 115 +
            3 * (Q_P_theft : ℚ) / (2 : ℚ) ^ 34)) / (2 : ℚ) ^ 100) +
        epsHKDFKeyIndepSha256 NU t Q_hkdf) := by
  intro Q_P_ext Q_P_theft Phi_ideal inSupp own camp serialize rngCap lawPage
    hNotesCap hA_avail hdistinct hreturned hwt het hmu hnu hguards hC hdom hWithin
    hKey hRowKey hViewIndep hPlanOf hSaltsOf theftWin hHKDF hROM hCR
  have hOuter : ∀ u : Fin NU, KeyUniformIndep Phi_ideal (fun i => key i u) (fun i => (view u i, aux i)) :=
    fun u => push_idealKeyProduct_keyUniformIndep baseLaw NU mkI u
      (fun i => key i u) (fun i => (view u i, aux i)) (hKey u) (hViewIndep u)
  -- Per-instance bound via `honest_note_theft_stepContract_compiled_shared`
  have hPerInst : ∀ i (hi : i ∈ Phi_ideal.weights.map Prod.fst),
      let rows := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (hnonempty i)
      let en := fixedEntry (sched i).length (hnonempty i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i (Or.inl hi))
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
        (hreturned i (Or.inl hi)) (hwt i (Or.inl hi)) (het i (Or.inl hi)) walletMu walletNu
        (hmu i (Or.inl hi)) (hnu i (Or.inl hi)) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
      let A' := pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
        rngCap (aCap fullAttemptAvail5) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
      (lawPage i).mass (theftWin i) ≤
        AspisRRPageOut3Final7Num.walletTotalError7 b 1 (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
        permMean (fun s : Equiv.Perm State =>
          let side_s := sideTag side0 s
          let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
          let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
          let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
            (own (publicSchedule (sched i)) (aux i)) () A'
          let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
          let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
          let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
          let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
          mean (fun c' : Bank.Coins =>
            lawB_s.mass (fun d => HonestNoteWitnessWin4
              ((List.finRange NU).map (key i), protectedInputs (sched i) (extra i))
              (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
                (simJournal RPL_s Env () Cmod_s d))))) := by
    intro i hi
    let fb := fixedFallback (sched i).length (hnonempty i)
    let en := fixedEntry (sched i).length (hnonempty i)
    let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i (Or.inl hi))
      platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
      (hreturned i (Or.inl hi)) (hwt i (Or.inl hi)) (het i (Or.inl hi)) walletMu walletNu
      (hmu i (Or.inl hi)) (hnu i (Or.inl hi)) wallet_product 0 (le_refl 0)
    have hSCi := honestWalletStepContract_of_allocSucceeds (sched i) fb en (hdistinct i (Or.inl hi))
      stStore seen availState ioOk ioNext wc contents_exact hco htz hrange sortTotal sortAdopted
      dedupTotal dedupAdopted zRow revBits wrap32 wrap64 row32 row64
      hasref32 hAlloc (hA_avail i hi) (hwt i (Or.inl hi)) (het i (Or.inl hi)) (hreturned i (Or.inl hi))
      (fun j => (hguards i hi j).2.1) (fun j => (hguards i hi j).2.2) side0 avail (failure i) dupAbort
    have hComp := honest_note_theft_stepContract_compiled_shared (sched i) fb en (hdistinct i (Or.inl hi))
      (ownerOf i) (key i) (extra i) seen availState ioOk ioNext s0 hseen0 contents_exact htz
      fullAttemptAvail5 (hwt i (Or.inl hi)) (het i (Or.inl hi)) (hreturned i (Or.inl hi))
      (hRowKey i hi) (hmu i (Or.inl hi)) (hnu i (Or.inl hi))
      (fun j => (hguards i hi j).1) (fun j => (hguards i hi j).2.1) (fun j => (hguards i hi j).2.2)
      rngCap (Fwallet (sched i) fb stStore avail (failure i) dupAbort) hSCi
      initial simInitial hinitEmpty cost charges exposed D d0 pad interp hok (rest i)
      (own (publicSchedule (sched i)) (aux i)) b dom (base i) (program i)
      (camp (publicSchedule (sched i)) (aux i)) ContractAny ContractReserve hw hs hc (hC i hi)
      (hdom i hi)
    have hEqW : theftWin i = fun d =>
        let rows := compiledRows (sched i)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        HonestNoteTheftContractFor wireIStatement ((List.finRange NU).map (key i), protectedInputs (sched i) (extra i))
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d) := by
      funext d
      dsimp only [theftWin]
      rw [dite_eq_left (Or.inl hi)]
    rw [hEqW]
    have hTot : walletExplicitError7 b 1 (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
        ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) =
        AspisRRPageOut3Final7Num.walletTotalError7 b 1
          (initial.nonces.length + simInitial.nonces.length) (seen s0).card := rfl
    rw [← hTot]
    exact hComp
  -- Average over `Phi_ideal`
  let witnessTerm : I → Equiv.Perm State → Bank.Coins → ℚ := fun i s c' =>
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
        rngCap (aCap fullAttemptAvail5) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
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
    else 0
  have hRaw :
      tableLawExp Phi_ideal (fun i =>
        if _hi : i ∈ Phi_ideal.weights.map Prod.fst then (lawPage i).mass (theftWin i) else 0) ≤
        AspisRRPageOut3Final7Num.walletTotalError7 b 1
          (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
        permMean (fun s => mean (fun c' => tableLawExp Phi_ideal (fun i => witnessTerm i s c'))) := by
    have hMono : tableLawExp Phi_ideal (fun i =>
          if _hi : i ∈ Phi_ideal.weights.map Prod.fst then (lawPage i).mass (theftWin i) else 0) ≤
        tableLawExp Phi_ideal (fun i =>
          AspisRRPageOut3Final7Num.walletTotalError7 b 1
            (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
          permMean (fun s => mean (fun c' => witnessTerm i s c'))) := by
      refine tableLawExp_mono6 Phi_ideal (fun i hi => ?_)
      simp only [dite_eq_left hi]
      have hPi := hPerInst i hi
      have hEqT : permMean (fun s => mean (fun c' => witnessTerm i s c')) =
          permMean (fun s =>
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
              rngCap (aCap fullAttemptAvail5) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
            let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
              (own (publicSchedule (sched i)) (aux i)) () A'
            let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
            let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
            mean (fun c' : Bank.Coins =>
              lawB_s.mass (fun d => HonestNoteWitnessWin4
                ((List.finRange NU).map (key i), protectedInputs (sched i) (extra i))
                (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
                  (simJournal RPL_s Env () Cmod_s d))))) := by
        congr 1; funext s; congr 1; funext c'; dsimp only [witnessTerm]; rw [dite_eq_left hi]
      rw [hEqT]; exact hPi
    rw [tableLawExp_add6] at hMono
    have hConst : tableLawExp Phi_ideal (fun _ =>
        AspisRRPageOut3Final7Num.walletTotalError7 b 1
          (initial.nonces.length + simInitial.nonces.length) (seen s0).card) =
        AspisRRPageOut3Final7Num.walletTotalError7 b 1
          (initial.nonces.length + simInitial.nonces.length) (seen s0).card :=
      expectation_const Phi_ideal _
    rw [hConst, tableLawExp_permMean_comm] at hMono
    have hComm : (fun s => tableLawExp Phi_ideal (fun i => mean (fun c' => witnessTerm i s c'))) =
        (fun s => mean (fun c' => tableLawExp Phi_ideal (fun i => witnessTerm i s c'))) :=
      funext fun s => tableLawExp_mean_comm6 Phi_ideal (fun i c' => witnessTerm i s c')
    rw [hComm] at hMono
    exact hMono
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
      permMean (fun s => mean (fun c' => tableLawExp Phi_ideal (fun i => witnessTerm i s c'))) ≤ epsWit := by
    refine permMean_le6 _ epsWit (fun s => mean_le6 _ epsWit (fun c' => ?_))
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
    let p_sub : Supp → ScriptK6 :=
      fun x => observeExplicitAt (sched x.1) (hnonempty x.1) availState ioOk ioNext s0 fullAttemptAvail5 rngCap d0
        (ownDrv (publicSchedule (sched x.1)) (aux x.1)) (drv (publicSchedule (sched x.1)) (aux x.1))
        (fun _ r => Allowed (schedulePolicy (compiledRows (sched x.1))
          (fixedEntry (sched x.1).length (hnonempty x.1))) r)
        (fun _ _ => Classical.propDecidable _) s
    have hAbs := observe_theft_pk_abstract_step_b5 Phi_ideal sched hnonempty ownerOf key extra nNotes
      hNotesCap view saltsOf planOf aux
      availState ioOk ioNext s0 contents_exact htz fullAttemptAvail5 hA_avail rngCap initial simInitial
      cost charges exposed D d0 x0 interp hok rest ownDrv drv b dom outside hc1
      (fun i hi => hdistinct i (Or.inl hi)) (fun i hi => hreturned i (Or.inl hi))
      (fun i hi => hwt i (Or.inl hi)) (fun i hi => het i (Or.inl hi))
      (fun i hi => hmu i (Or.inl hi)) (fun i hi => hnu i (Or.inl hi))
      hguards hC QA Q_P_ext hWithin hRowKey hPlanOf hSaltsOf s c' hOuter (hROM s c') (hCR s c')
    have hEsc := observe_escape_bound_sigmaD Phi_ideal sched hnonempty aux availState ioOk ioNext s0
      contents_exact htz fullAttemptAvail5 rngCap initial simInitial cost charges exposed D d0 pad rest
      own camp b dom hc
      (fun i hi => hdistinct i (Or.inl hi)) (fun i hi => hreturned i (Or.inl hi))
      (fun i hi => hwt i (Or.inl hi)) (fun i hi => het i (Or.inl hi))
      (fun i hi => hmu i (Or.inl hi)) (fun i hi => hnu i (Or.inl hi))
      hC hdom s c'
      (fun _ d => fixedOutside dom outside d.oracle)
      (fun _ d q hq => fixedOutside_agree dom outside d.oracle q hq)
    have hLHS :
        tableLawExp Phi_ideal (fun i => witnessTerm i s c') =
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
          (ws.map fun p => p.2 * witnessTerm p.1 s c').sum =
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
            fullAttemptAvail5 rngCap d0 (ownDrv (publicSchedule (sched a.1)) (aux a.1))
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
            rngCap (aCap fullAttemptAvail5) ioOk ioNext
            (camp (publicSchedule (sched a.1)) (aux a.1)) 0 (availState s0)
          have htail := ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
          simp only [List.map_map] at htail
          dsimp only [witnessTerm]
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
              rngCap (aCap fullAttemptAvail5) ioOk ioNext (camp (publicSchedule (sched ω.1)) (aux ω.1)) 0 (availState s0)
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
        fullAttemptAvail5 rngCap d0 (ownDrv (publicSchedule (sched z.1.1)) (aux z.1.1))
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
        rngCap (aCap fullAttemptAvail5) ioOk ioNext
        (camp (publicSchedule (sched z.1.1)) (aux z.1.1)) 0 (availState s0)
      dsimp only [p_sub, side0_sub] at hF hA ⊢
      rw [hF, hA]
    rw [hLHS]
    exact hAbs.trans (add_le_add le_rfl (hEscEq.le.trans hEsc))
  have hIdealBound :
      tableLawExp Phi_ideal (fun i =>
        if _hi : i ∈ Phi_ideal.weights.map Prod.fst then (lawPage i).mass (theftWin i) else 0) ≤
      theftSha6 b +
        (epsB4 NU (QA + 101 * b.submissions) + epsP2Coll Q_P_theft) := by
    have hComb := hAvg.trans (add_le_add le_rfl hWitMean)
    dsimp only [epsWit, escBound, theftSha6] at hComb ⊢
    linarith only [hComb]
  have hRealEq : tableLawExp Phi_real (fun i => (lawPage i).mass (theftWin i)) =
      (Law.sigmaD Phi_real lawPage).mass (fun z => theftWin z.1 z.2) :=
    (sigmaD_mass Phi_real lawPage theftWin).symm
  have hIdealEq : (Law.sigmaD Phi_ideal lawPage).mass (fun z => theftWin z.1 z.2) =
      tableLawExp Phi_ideal (fun i =>
        if _hi : i ∈ Phi_ideal.weights.map Prod.fst then (lawPage i).mass (theftWin i) else 0) := by
    rw [sigmaD_mass Phi_ideal lawPage theftWin]
    have hCongr : ∀ (l : List (I × ℚ)), (∀ p ∈ l, p.1 ∈ Phi_ideal.weights.map Prod.fst) →
        (l.map fun p => p.2 * (lawPage p.1).mass (theftWin p.1)).sum =
        (l.map fun p => p.2 * (if _hi : p.1 ∈ Phi_ideal.weights.map Prod.fst then (lawPage p.1).mass (theftWin p.1) else 0)).sum := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p rest ih =>
        intro hl
        have hp : p.1 ∈ Phi_ideal.weights.map Prod.fst := hl p (List.mem_cons_self ..)
        simp only [List.map_cons, List.sum_cons, hp, ↓reduceDIte]
        rw [ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    exact hCongr Phi_ideal.weights (fun p hp => List.mem_map_of_mem hp)
  have hMain : tableLawExp Phi_real (fun i => (lawPage i).mass (theftWin i)) ≤
      theftSha6 b +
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
  linarith only [hMain, hD4, theftSha6_le b]

#print axioms theftSha6_le
#print axioms honest_note_theft_b6_bounded

end AspisE2E.TheoremB6AbortCapped
