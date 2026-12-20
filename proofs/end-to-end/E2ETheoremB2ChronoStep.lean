import F2MorningAbstractChronological

/-!
# E2ETheoremB2ChronoStep — Isolated Specialization of `abstract_chronological_witness_bound` to `observe`

Instantiates `abstract_chronological_witness_bound` (`F2MorningAbstractChronological`) on
`restrictLaw Phi` for the exact `observe` campaign, discharging `hReal` (plus `hx`, `hTag`,
`hAdmit`, `hDriver`, `hAvail`, `hCalls`, `hHon`, `hOut`) as Lean theorems.

Root cause of the previously observed 7.37 GiB OOM: creating local `let`-aliases (`let i := z.1`,
`let rows := compiledRows (sched i)`) or mixing `(⟨_, MultiTable.protocols _⟩ : ProtSig)` with
`protSigOfCompiled` inside `projectROMCoins` / `restoreView` triggers a pathological `isDefEq`
reduction inside `rowDraw` / `ReplayCoin`. Using `protSigOfCompiled (sched z.1)` directly (and
explicitly rewriting `heq : (protSigOfCompiled _).2 j = MultiTable.protocols (compiledRows _) j`
in `campaignDemand_covers_compiled`) reduces elaboration from OOM to < 100 ms (~3 s wall time,
~6.3 GiB RSS).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisE2E.TheoremB2

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std
open ProverAspis PVQM31
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open PVSim.Causal PVSim.Prelude
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.C PTOP.R2L.S8 PTOP.R2L.Asm2
open PTOP.R2L.Fix31Live (aCap)
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RrFix
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealCoupling AspisRR.RealAssemble
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealSwap
open AspisRR.TableEnv (modelEnvT)
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree
open AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRFastDec
open AspisRRPageOut AspisRRPageOut2Call AspisRRPageOut3Final7
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisE2E.WitnessHardnessN1 (Key KeyUniformIndep epsB4)
open AspisE2E.F2WitnessIdeal (QAlg KDFRandomOracle realKDF)
open AspisE2E.F2Keyed AspisE2E.F2Count AspisE2E.F2Law AspisE2E.F2Morning
open AspisE2E.F2Morning.Driver AspisE2E.F2Morning.Probe

attribute [-instance] Subtype.instDecidableEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-- Thin syntactic-bridge lemma: `campaignDemand_covers` stated directly in terms of
`MultiTable.protocols (compiledRows (sched i))` via explicit `rw` (never unfolding `rowDraw`). -/
theorem campaignDemand_covers_compiled {I : Type} (Phi : Law I)
    (sched : I → List CompiledPayment) (i : I) (hi : i ∈ Phi.weights.map Prod.fst)
    (j : Fin (sched i).length) :
    (rowDraw (MultiTable.protocols (compiledRows (sched i)) j)).Covered
      (campaignDemand Phi (fun k => protSigOfCompiled (sched k))) := by
  have h := campaignDemand_covers Phi (fun k => protSigOfCompiled (sched k)) i hi j
  have heq : (protSigOfCompiled (sched i)).2 j = MultiTable.protocols (compiledRows (sched i)) j := rfl
  rw [← heq]
  exact h

/-- Thin helper lemma: `protSigOfCompiled cs` equals `⟨cs.length, MultiTable.protocols (compiledRows cs)⟩`. -/
private theorem protSigOfCompiled_eq_multiTable (cs : List CompiledPayment) :
    protSigOfCompiled cs = (⟨cs.length, MultiTable.protocols (compiledRows cs)⟩ : ProtSig) := rfl

/-- Run-local packet collision predicate on the fixed-outside common tape `(H, t)` for `observe`
at scenario `z.1 ∈ support(Phi)`, permutation `s`, and extractor coins `c'`. -/
def observePacketCollision {I S UA W Aux : Type}
    (Phi : Law I) (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (A_avail : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (s : Equiv.Perm State) (c' : Bank.Coins)
    (z : Σ _ : I, ObserveCommon Phi sched dom b) : Prop :=
  if hi : z.1 ∈ Phi.weights.map Prod.fst then
    let seed := projectROMCoins (protSigOfCompiled (sched z.1))
      (campaignDemand_covers Phi (fun k => protSigOfCompiled (sched k)) z.1 hi) z.2.2
    let v := restoreView (protSigOfCompiled (sched z.1)).2 dom b.calls
      { rest z.1 with outside := outside } z.2.1 seed
    let side0 := finite_compiled_schedule_side (sched z.1)
      (fixedFallback (sched z.1).length (hnonempty z.1))
      (fixedEntry (sched z.1).length (hnonempty z.1)) (hdistinct z.1 hi)
      platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
      (hreturned z.1 hi) (hwt z.1 hi) (het z.1 hi) walletMu walletNu
      (hmu z.1 hi) (hnu z.1 hi) wallet_product 0 (le_refl 0)
    let RP := MultiRpl.provider (compiledRows (sched z.1))
      (fixedFallback (sched z.1).length (hnonempty z.1))
      (fixedEntry (sched z.1).length (hnonempty z.1)) (sideTag side0 s)
      initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed (compiledRows (sched z.1))) D rustParser
    let p := observeExplicitAt (sched z.1) (hnonempty z.1) availState ioOk ioNext s0 A_avail rngCap d0
      (ownDrv (publicSchedule (sched z.1)) (aux z.1)) (drv (publicSchedule (sched z.1)) (aux z.1))
      (fun _ r => Allowed (schedulePolicy (compiledRows (sched z.1))
        (fixedEntry (sched z.1).length (hnonempty z.1))) r)
      (fun _ _ => Classical.propDecidable _) s
    packetCollision (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput rustParser)
      D interp hok c' ((List.finRange (2 ^ 20)).map (scheduleTraceKey sched hnonempty z.1)) ()
      (witnessPacket RP Env x0 p v ())
  else False

/-- Generic `subst`-based congruence on `packetCollision (witnessPacket ... v)` across equal
protocol families, avoiding any `isDefEq` unfolding of `rowDraw` or `ReplayCoin`. -/
private theorem packetCollision_v_heq {m D n : Nat}
    (rows : Fin m → Row Compile.maskPivot F E) (fb : Fin m) (en : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fb en mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (dec : LiteralByteProtocol.Decoder) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (keys : List Key)
    (p : Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (Q : Fin m → V1Close.PublicProtocol Compile.maskPivot F E)
    (hPQ : MultiTable.protocols rows = Q)
    (dom : Finset Bytes)
    (restP : MultiCampaign.Rest (MultiTable.protocols rows))
    (restQ : MultiCampaign.Rest Q) (hrest : HEq restP restQ)
    (outside : Bytes → State) (H : ↥dom → State)
    (cP : ∀ j, (rowDraw (MultiTable.protocols rows j)).Covered D)
    (cQ : ∀ j, (rowDraw (Q j)).Covered D)
    (t : ROMCoins D n)
    (vQ : WView Bytes State (MultiTable.Seed rows))
    (hvQ : HEq vQ (restoreView Q dom n { restQ with outside := outside } H
      (projectROMCoins (⟨m, Q⟩ : ProtSig) cQ t))) :
    let RP := MultiRpl.provider rows fb en side initial simInitial cost charges
      (payloadSerializer compactProofVecOfPublication) exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) dec rustParser
    let vP := restoreView (MultiTable.protocols rows) dom n { restP with outside := outside } H
      (projectROMCoins (⟨m, MultiTable.protocols rows⟩ : ProtSig) cP t)
    packetCollision (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput rustParser)
      dec interp hok coins keys () (witnessPacket RP Env x0 p vP ()) =
    packetCollision (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput rustParser)
      dec interp hok coins keys () (witnessPacket RP Env x0 p vQ ()) := by
  subst hPQ
  cases hrest
  have hc : cP = cQ := funext fun j => Subsingleton.elim _ _
  subst hc
  have hv : vQ = restoreView (MultiTable.protocols rows) dom n { restP with outside := outside } H
      (projectROMCoins (⟨m, MultiTable.protocols rows⟩ : ProtSig) cP t) := eq_of_heq hvQ
  rw [hv]

/-- Isolated specialization of `abstract_chronological_witness_bound` to `observe` on
`restrictLaw Phi`, discharging `hReal` (plus `hx`, `hTag`, `hAdmit`, `hDriver`, `hAvail`,
`hCalls`, `hHon`, and `hOut`). -/
theorem observe_abstract_step {I S UA W Aux : Type}
    (Phi : Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (k : Fin 8),
      (((sched i)[j.val]'j.isLt).effects.data k.val).available = A_avail k.val)
    (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (hc1 : 1 ≤ b.calls)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
      ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
      ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (fun o c x w => (ownDrv (publicSchedule (sched i)) (aux i) o c x w).sha realKDF) b
        ((drv (publicSchedule (sched i)) (aux i)).project realKDF))
    (hm_len : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2 ^ 20)
    (QA : Nat)
    (hWithin : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnDriver.Within (ownDrv (publicSchedule (sched i)) (aux i)) (drv (publicSchedule (sched i)) (aux i)) QA)
    (s : Equiv.Perm State) (c' : Bank.Coins)
    (hOuter : ∀ u : Fin (2 ^ 20), KeyUniformIndep Phi
      (fun i => scheduleTraceKey sched hnonempty i u)
      (fun i => (traceMaskPlan sched hnonempty u i, aux i)))
    (hROM : ∀ u : Fin (2 ^ 20),
      KDFRandomOracle (Law.sigmaD Phi (fun _ => observeCommonLaw Phi sched dom b s))
        (fun z => scheduleTraceKey sched hnonempty z.1 u)
        (fun z => ((traceMaskPlan sched hnonempty u z.1, aux z.1), z.2))
        (observeProbeQAlg Phi sched availState ioOk ioNext s0 A_avail rngCap initial simInitial
          D d0 x0 interp hok ownDrv drv b hc1 dom outside s c' QA))
    (hCR : (Law.sigmaD Phi (fun _ => observeCommonLaw Phi sched dom b s)).mass
      (observePacketCollision Phi sched hnonempty aux availState ioOk ioNext s0
        contents_exact htz A_avail rngCap initial simInitial cost charges exposed
        D d0 x0 interp hok rest ownDrv drv b dom outside
        hdistinct hreturned hwt het hmu hnu s c') ≤ epsP2Coll (QA + 100)) :
    let wallet_s : Law PC50 := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s)
    let L := fun x : { i : I // i ∈ Phi.weights.map Prod.fst } =>
      MultiRpl.lawInd (MultiTable.protocols (compiledRows (sched x.1))) dom b.calls (rest x.1) wallet_s
    let side0 := fun x : { i : I // i ∈ Phi.weights.map Prod.fst } =>
      finite_compiled_schedule_side (sched x.1)
        (fixedFallback (sched x.1).length (hnonempty x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1)) (hdistinct x.1 x.2)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
        (hreturned x.1 x.2) (hwt x.1 x.2) (het x.1 x.2) walletMu walletNu
        (hmu x.1 x.2) (hnu x.1 x.2) wallet_product 0 (le_refl 0)
    let RP := fun x : { i : I // i ∈ Phi.weights.map Prod.fst } =>
      MultiRpl.provider (compiledRows (sched x.1)) (fixedFallback (sched x.1).length (hnonempty x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1)) (sideTag (side0 x) s)
        initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
    let Env := fun x : { i : I // i ∈ Phi.weights.map Prod.fst } =>
      modelEnvT (F := F) (MultiTable.Seed (compiledRows (sched x.1))) D rustParser
    let p := fun x : { i : I // i ∈ Phi.weights.map Prod.fst } =>
      observeExplicitAt (sched x.1) (hnonempty x.1) availState ioOk ioNext s0 A_avail rngCap d0
        (ownDrv (publicSchedule (sched x.1)) (aux x.1)) (drv (publicSchedule (sched x.1)) (aux x.1))
        (fun _ r => Allowed (schedulePolicy (compiledRows (sched x.1))
          (fixedEntry (sched x.1).length (hnonempty x.1))) r)
        (fun _ _ => Classical.propDecidable _) s
    (Law.sigmaD (restrictLaw Phi) L).mass (fun z =>
      originalWitnessTest (RP z.1) (Env z.1) (ManySpend.RplPrem.toInput rustParser)
        D interp hok c' () x0 (p z.1) z.2) ≤
      (epsB4 (2 ^ 20) (QA + 100) + epsP2Coll (QA + 100)) +
      (Law.sigmaD (restrictLaw Phi) L).mass (fun z =>
        campaignEscapes (RP z.1) (Env z.1) () (forget realKDF (p z.1)) dom
          { z.2 with oracle := fixedOutside dom outside z.2.oracle }) := by
  let D_cov : Nat := campaignDemand Phi (fun i => protSigOfCompiled (sched i))
  let _ : Nonempty (Fin D_cov) := Fin.pos_iff_nonempty.mp (campaignDemand_pos Phi (fun i => protSigOfCompiled (sched i)))
  let wallet_s : Law PC50 := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s)
  let side0 : ∀ x : { i : I // i ∈ Phi.weights.map Prod.fst },
      Multi.ScheduleSide (compiledRows (sched x.1))
        (fixedFallback (sched x.1).length (hnonempty x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1)) walletMu walletNu 0 :=
    fun x => finite_compiled_schedule_side (sched x.1)
      (fixedFallback (sched x.1).length (hnonempty x.1))
      (fixedEntry (sched x.1).length (hnonempty x.1)) (hdistinct x.1 x.2)
      platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
      (hreturned x.1 x.2) (hwt x.1 x.2) (het x.1 x.2) walletMu walletNu
      (hmu x.1 x.2) (hnu x.1 x.2) wallet_product 0 (le_refl 0)
  have hCR_sub :
      (Law.sigmaD (restrictLaw Phi) (fun _ => observeCommonLaw Phi sched dom b s)).mass
        (fun z =>
          let RP := MultiRpl.provider (compiledRows (sched z.1.1))
            (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
            (fixedEntry (sched z.1.1).length (hnonempty z.1.1)) (sideTag (side0 z.1) s)
            initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
          let Env := modelEnvT (F := F) (MultiTable.Seed (compiledRows (sched z.1.1))) D rustParser
          let p := observeExplicitAt (sched z.1.1) (hnonempty z.1.1) availState ioOk ioNext s0 A_avail rngCap d0
            (ownDrv (publicSchedule (sched z.1.1)) (aux z.1.1)) (drv (publicSchedule (sched z.1.1)) (aux z.1.1))
            (fun _ r => Allowed (schedulePolicy (compiledRows (sched z.1.1))
              (fixedEntry (sched z.1.1).length (hnonempty z.1.1))) r)
            (fun _ _ => Classical.propDecidable _) s
          let v := restoreView (MultiTable.protocols (compiledRows (sched z.1.1))) dom b.calls
            { rest z.1.1 with outside := outside } z.2.1
            (projectROMCoins (⟨(sched z.1.1).length, MultiTable.protocols (compiledRows (sched z.1.1))⟩ : ProtSig)
              (campaignDemand_covers_compiled Phi sched z.1.1 z.1.2) z.2.2)
          packetCollision (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput rustParser)
            D interp hok c' ((List.finRange (2 ^ 20)).map (scheduleTraceKey sched hnonempty z.1.1)) ()
            (witnessPacket RP Env x0 p v ())) ≤ epsP2Coll (QA + 100) := by
    have hr := restrictLaw_sigmaD_mass Phi (fun _ => observeCommonLaw Phi sched dom b s)
      (observePacketCollision Phi sched hnonempty aux availState ioOk ioNext s0
        contents_exact htz A_avail rngCap initial simInitial cost charges exposed
        D d0 x0 interp hok rest ownDrv drv b dom outside
        hdistinct hreturned hwt het hmu hnu s c')
    refine le_trans (le_of_eq ?_) (hr.le.trans hCR)
    congr 1
    funext z
    simp only [observePacketCollision, dite_eq_left z.1.2]
    exact packetCollision_v_heq (compiledRows (sched z.1.1))
      (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
      (fixedEntry (sched z.1.1).length (hnonempty z.1.1)) (sideTag (side0 z.1) s)
      initial simInitial cost charges exposed D x0 interp hok c'
      ((List.finRange (2 ^ 20)).map (scheduleTraceKey sched hnonempty z.1.1))
      (observeExplicitAt (sched z.1.1) (hnonempty z.1.1) availState ioOk ioNext s0 A_avail rngCap d0
        (ownDrv (publicSchedule (sched z.1.1)) (aux z.1.1)) (drv (publicSchedule (sched z.1.1)) (aux z.1.1))
        (fun _ r => Allowed (schedulePolicy (compiledRows (sched z.1.1))
          (fixedEntry (sched z.1.1).length (hnonempty z.1.1))) r)
        (fun _ _ => Classical.propDecidable _) s)
      (protSigOfCompiled (sched z.1.1)).2 rfl dom (rest z.1.1) (rest z.1.1) HEq.rfl outside z.2.1
      (campaignDemand_covers_compiled Phi sched z.1.1 z.1.2)
      (campaignDemand_covers Phi (fun k => protSigOfCompiled (sched k)) z.1.1 z.1.2) z.2.2
      _ HEq.rfl
  exact abstract_chronological_witness_bound (D := D_cov) (n := b.calls) hc1
    (restrictLaw Phi)
    (fun x => (sched x.1).length) (fun x => hnonempty x.1)
    (fun x => compiledRows (sched x.1))
    (fun x => fixedFallback (sched x.1).length (hnonempty x.1))
    (fun x => sideTag (side0 x) s)
    initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
    D rustParser x0 interp hok c'
    dom outside (fun x => rest x.1) wallet_s A_avail rngCap (aCap A_avail) ioOk ioNext (availState s0)
    realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    drv ownDrv (fun y => (tag s y).val) (pubOf d0) adm
    (fun x => observeExplicitAt (sched x.1) (hnonempty x.1) availState ioOk ioNext s0 A_avail rngCap d0
      (ownDrv (publicSchedule (sched x.1)) (aux x.1)) (drv (publicSchedule (sched x.1)) (aux x.1))
      (fun _ r => Allowed (schedulePolicy (compiledRows (sched x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1))) r)
      (fun _ _ => Classical.propDecidable _) s)
    (2 ^ 20) QA
    (fun x => scheduleTraceKey sched hnonempty x.1) (fun x => aux x.1)
    (fun u x => traceMaskPlan sched hnonempty u x.1)
    (fun x => publicSchedule (sched x.1))
    (fun x j => campaignDemand_covers_compiled Phi sched x.1 x.2 j)
    (fun x _ => hdistinct x.1 x.2)
    (fun x _ => observe_traceMask_hAvail (sched x.1) A_avail (hA_avail x.1 x.2))
    (fun x _ => observeExplicitAt_callsBelow (sched x.1) (hnonempty x.1) availState ioOk ioNext s0
      A_avail rngCap d0 (ownDrv (publicSchedule (sched x.1)) (aux x.1))
      (drv (publicSchedule (sched x.1)) (aux x.1))
      (fun _ r => Allowed (schedulePolicy (compiledRows (sched x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1))) r)
      (fun _ _ => Classical.propDecidable _) s b (hC x.1 x.2))
    (fun u x _ => restoreRows_traceMask (sched x.1) (hnonempty x.1)
      (scheduleTraceKey sched hnonempty x.1 u) (hreturned x.1 x.2))
    (fun u x _ => (restoreProtocols_traceMask realModelEarlyGuard realModelTraceGuard
      (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
      (sched x.1) (hnonempty x.1) (scheduleTraceKey sched hnonempty x.1 u)
      (hreturned x.1 x.2) (hguards x.1 x.2)).trans (protSigOfCompiled_eq_multiTable (sched x.1)))
    (fun u x _ r => preparedAdmit_traceMask (sched x.1) (hnonempty x.1)
      (scheduleTraceKey sched hnonempty x.1 u) (hreturned x.1 x.2) r)
    (fun u x _ => observe_traceMask_hDriver (sched x.1) (hnonempty x.1)
      (scheduleTraceKey sched hnonempty x.1 u) availState ioOk ioNext s0 A_avail rngCap d0
      (ownDrv (publicSchedule (sched x.1)) (aux x.1)) (drv (publicSchedule (sched x.1)) (aux x.1))
      s (hreturned x.1 x.2) (hdistinct x.1 x.2) (fun _ => Classical.propDecidable _))
    (fun x _ => hWithin x.1 x.2)
    (fun x _ c => observe_common_hHon sched hnonempty x.1 (hm_len x.1 x.2) (side0 x)
      initial simInitial cost charges exposed D x0 interp hok s c' _ (hreturned x.1 x.2) _)
    (fun u => restrictLaw_keyUniformIndep Phi
      (fun i => scheduleTraceKey sched hnonempty i u)
      (fun i => (traceMaskPlan sched hnonempty u i, aux i)) (hOuter u))
    (fun u => restrictLaw_kdfRandomOracle Phi (observeCommonLaw Phi sched dom b s)
      (fun i => scheduleTraceKey sched hnonempty i u)
      (fun i => (traceMaskPlan sched hnonempty u i, aux i))
      (observeProbeQAlg Phi sched availState ioOk ioNext s0 A_avail rngCap initial simInitial
        D d0 x0 interp hok ownDrv drv b hc1 dom outside s c' QA) (hROM u))
    hCR_sub

#print axioms campaignDemand_covers_compiled
#print axioms observe_abstract_step

end AspisE2E.TheoremB2
