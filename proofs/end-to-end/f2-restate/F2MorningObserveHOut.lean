import F2MorningObserveCommonStep

/-! Per-tape exact output correspondence for `observeProbeQAlg` via
`bounded_prepared_hOut` at the fixed-outside common tape. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisWX
open AspisE2E.F2Law AspisE2E.F2Morning AspisE2E.F2Night
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.F2Keyed AspisE2E.WitnessHardnessN1 F2Fac
open AspisE2E.F2Morning.Driver
open AspisRR.RealWitnessGame AspisRR.RealCoupling AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealSwap
open AspisRR.TableEnv (modelEnvT)
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree
open AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRFastDec
open AspisRRPageOut3Final7 AspisRRPageOut3Contract AspisRRPageOut
open AspisRRPageOut2Call (pageOutMaskWrap2)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick ManySpend.FiniteLaw
open ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.AdaptivePublic ManySpend.RrFix
open PTOP.Satisfier PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixClosure PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal compiledRow
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card
  postChallengeProbe cappedPreparedProbeQAlg
  realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck

private theorem restoreView_oracle_eq {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → V1Close.PublicProtocol pivot K E)
    (dom : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P) (outside : Bytes → State)
    (H : ↥dom → State) (t : Fin n → ReplayCoin P) :
    (restoreView P dom n { rest with outside := outside } H t).oracle =
      (fun q => if h : q ∈ dom then H ⟨q, h⟩ else outside q) := rfl

theorem multiTable_provider_allowed {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (rows : Fin m → Row pivot K E) (fb : Fin m) (en : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fb en mu nu epsChk)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (serialize : Serializer8) (exposed : ManySpend2.AspisPublication.Publication → List Bytes) :
    (MultiTable.provider rows fb en side initial simInitial cost charges serialize exposed).base.allowed =
      fun _ r => Allowed (schedulePolicy rows en) r := rfl

theorem pageOutMaskWrap2_congr_allowed {W UA : Type}
    (post : CompiledPayment → WireI → Program Bytes State (Reply WireI))
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (a1 a2 : Unit → ManySpend.Request → Prop)
    (d1 : ∀ c r, Decidable (a1 c r)) (d2 : ∀ c r, Decidable (a2 c r))
    (ha : a1 = a2)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (camp : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (i : Nat) (s : UA) :
    pageOutMaskWrap2 post schedule fallback a1 d1 rngCap aC ioOk ioNext camp i s =
      pageOutMaskWrap2 post schedule fallback a2 d2 rngCap aC ioOk ioNext camp i s := by
  subst ha
  have hd : d1 = d2 := by funext c r; exact Subsingleton.elim _ _
  subst hd
  rfl

attribute [local irreducible] MultiRpl.provider restoreView witnessPacket packetProbe

/-- Abstract common-tape wrapper around `bounded_prepared_hOut` for any fixed-outside
common tape `(H, t)` and auxiliary value `a0 : Aux`. -/
theorem observe_common_hOut_core {W UA Aux : Type} {D m n : Nat} (hn : 0 < n) (hm : 0 < m)
    (rows : Fin m → Row Compile.maskPivot F E) (fallback : Fin m)
    (plan : PreparedWalletPlan) (a0 : Aux) (key : Key)
    (dom : Finset Bytes) (outside : Bytes → State) (c : (↥dom → State) × ROMCoins D n)
    (xs : List TypedPublic)
    (hx : restoreRows plan (plan.salts.map (R0P.nullifierHash key)) = xs)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (hTag : restoreProtocols eg tg g4 plan (plan.salts.map (R0P.nullifierHash key)) =
      (⟨m, MultiTable.protocols rows⟩ : ProtSig))
    (cover : ∀ j, (rowDraw ((MultiTable.protocols rows) j)).Covered D)
    (hAdmit : ∀ r, preparedAdmit plan (plan.salts.map (R0P.nullifierHash key)) r = true ↔
      Allowed (schedulePolicy rows (fixedEntry m hm)) r)
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (hAvail : ∀ j x k, k < 8 → (rows j).ready x k = avail k)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback (fixedEntry m hm) mu nu epsChk)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (tagFn : State → Nat) (pubOfFn : EntryContext → ManySpend2.AspisPublication.Publication)
    (admFn : EntryContext → Bool)
    (p : Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (hDriver : OwnDriver.compile (MW := ManySpend.Witness F) tagFn (fun _ _ => ()) (ownDrv xs a0) pubOfFn admFn
      (OwnDriver.pageWrapPublic rngCap aC ioOk ioNext
        (preparedPageRoute plan (plan.salts.map (R0P.nullifierHash key))) (drv xs a0) 0 u) () 0 = p)
    (hCalls : CallsBelow n (forget realKDF p))
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (QA : Nat) (hWithin : OwnDriver.Within (ownDrv xs a0) (drv xs a0) QA) :
    let RP := MultiRpl.provider rows fallback (fixedEntry m hm) side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) dec parse
    let seed := projectROMCoins (⟨m, MultiTable.protocols rows⟩ : ProtSig) cover c.2
    let v := restoreView (MultiTable.protocols rows) dom n { rest with outside := outside } c.1 seed
    let A := cappedPreparedProbeQAlg
      (fun a : (PreparedWalletPlan × Aux) × ((↥dom → State) × ROMCoins D n) => a.1.1)
      (fun a nfs => postChallengeProbe hn a.1.1 nfs a.2.2 eg tg g4
        (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
        avail serialize x0 initial simInitial rngCap aC ioOk ioNext u
        (fun xs => drv xs a.1.2) (fun xs => ownDrv xs a.1.2)
        tagFn pubOfFn admFn dec parse interp hok coins)
      (QA + 100)
    (A.toAlg.output key ((plan, a0), c)).1 =
      resultKey (packetProbe (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput parse)
        dec interp hok coins () (witnessPacket RP Env x0 p v ())) := by
  intro RP Env seed v A
  have hB := bounded_prepared_hOut hn hm rows fallback plan key c.2 xs hx eg tg g4 hTag cover hAdmit
    hdistinct dom { rest with outside := outside } c.1 avail serialize hAvail side x0 initial simInitial
    cost charges exposed rngCap aC ioOk ioNext u (fun xs => drv xs a0) (fun xs => ownDrv xs a0)
    tagFn pubOfFn admFn p hDriver hCalls dec parse interp hok coins QA hWithin
  have hVor : v.oracle = fun q => if h : q ∈ dom then c.1 ⟨q, h⟩ else outside q :=
    restoreView_oracle_eq (MultiTable.protocols rows) dom n rest outside c.1 seed
  have hEq := cappedPreparedProbeQAlg_output_congr
    (fun a : (PreparedWalletPlan × Aux) × ((↥dom → State) × ROMCoins D n) => a.1.1)
    (fun a nfs => postChallengeProbe hn a.1.1 nfs a.2.2 eg tg g4
      (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
      avail serialize x0 initial simInitial rngCap aC ioOk ioNext u
      (fun xs => drv xs a.1.2) (fun xs => ownDrv xs a.1.2)
      tagFn pubOfFn admFn dec parse interp hok coins)
    (fun a : PreparedWalletPlan × ROMCoins D n => a.1)
    (fun a nfs => postChallengeProbe hn a.1 nfs a.2 eg tg g4
      v.oracle avail serialize x0 initial simInitial rngCap aC ioOk ioNext u
      (fun xs => drv xs a0) (fun xs => ownDrv xs a0)
      tagFn pubOfFn admFn dec parse interp hok coins)
    (QA + 100) key ((plan, a0), c) (plan, c.2)
    rfl (fun _ => by dsimp only; rw [hVor])
  rw [hEq, packetProbe_witnessPacket]
  exact hB

theorem observe_traceMask_hAvail (cs : List CompiledPayment) (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (j : Fin cs.length) (k : Fin 8), (cs[j].effects.data k.val).available = A_avail k.val) :
    ∀ j y k, k < 8 → (compiledRows cs j).ready y k = A_avail k := by
  intro j y k hk
  have he : (compiledRow cs[j]).ready = fun _ t => (cs[j].effects.data t).available :=
    compiledRow_ready_eq _ _ (fun _ => rfl)
  change (compiledRow cs[j]).ready y k = A_avail k
  rw [he]
  exact hA_avail j ⟨k, hk⟩

theorem observe_traceMask_hDriver {S UA W : Type}
    (cs : List CompiledPayment) (hn : 0 < cs.length) (key : Key)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (A_avail : Nat → Fin 16 → Bool) (rngCap : Nat → Nat) (d0 : Input)
    (ownDrv : Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (drv : OwnDriver W EntryContext Unit) (s : Equiv.Perm State)
    (hreturned : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hdistinct : Function.Injective (fun j : Fin cs.length => (compiledRows cs j).publicInput))
    (dec : ∀ r, Decidable (Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r)) :
    let plan : PreparedWalletPlan := ⟨traceMaskSalts cs, mask cs hn (traceMaskIndex cs key)⟩
    OwnDriver.compile (MW := ManySpend.Witness F) (fun y => (tag s y).val) (fun _ _ => ())
      ownDrv (pubOf d0) adm
      (OwnDriver.pageWrapPublic rngCap (aCap A_avail) ioOk ioNext
        (preparedPageRoute plan (plan.salts.map (R0P.nullifierHash key))) drv 0 (availState s0)) () 0 =
    observeExplicitAt cs hn availState ioOk ioNext s0 A_avail rngCap d0 ownDrv drv
      (fun _ r => Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r) (fun _ => dec) s := by
  dsimp only [observeExplicitAt]
  exact congrArg (fun d => OwnDriver.compile (MW := ManySpend.Witness F) (fun y => (tag s y).val) (fun _ _ => ())
    ownDrv (pubOf d0) adm d () 0)
    (preparedPageWrap_traceMask cs hn key hreturned hdistinct dec rngCap (aCap A_avail) ioOk ioNext
      drv 0 (availState s0)).symm

#print axioms multiTable_provider_allowed
#print axioms pageOutMaskWrap2_congr_allowed
#print axioms observe_common_hOut_core
#print axioms observe_traceMask_hAvail
#print axioms observe_traceMask_hDriver
end AspisE2E.F2Morning.Probe
