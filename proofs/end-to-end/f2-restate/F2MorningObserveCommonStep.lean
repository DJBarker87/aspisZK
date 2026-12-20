import F2MorningRestrictLaw
import F2MorningActualPacketCommon
import F2MorningFixedOutsideLaw
import F2MorningBoundedPreparedHOut
import F2MorningHeadlineHonest
import F2MorningSourceReady

/-! Per-tape definitions and checked hypotheses (`hLaw`, `hHon`)
for composing `chronological_witness_bound` on the actual `observe` campaign
at a fixed-outside common tape. -/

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
open AspisRRPageOut2Call (pageOutMaskWrap2 pageOutMaskWrap2_inClass)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick ManySpend.FiniteLaw
open ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.AdaptivePublic ManySpend.RrFix
open PTOP.Satisfier PTOP.Quick PTOP.QuickObligations PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixClosure PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card
  postChallengeProbe

theorem cappedPreparedProbeQAlg_output_congr {Aux1 Aux2 : Type}
    (plan1 : Aux1 → PreparedWalletPlan) (probe1 : Aux1 → List Key → KQ (Option (Key × List Answer)))
    (plan2 : Aux2 → PreparedWalletPlan) (probe2 : Aux2 → List Key → KQ (Option (Key × List Answer)))
    (N : Nat) (key : Key) (a1 : Aux1) (a2 : Aux2)
    (hplan : plan1 a1 = plan2 a2)
    (hprobe : ∀ nfs, probe1 a1 nfs = probe2 a2 nfs) :
    ((cappedPreparedProbeQAlg plan1 probe1 N).toAlg.output key a1).1 =
    ((cappedPreparedProbeQAlg plan2 probe2 N).toAlg.output key a2).1 := by
  unfold cappedPreparedProbeQAlg preparedProbeQAlg QAlg.toAlg KeyRecoveryAlg.output
  simp only [hplan, hprobe]

/-- The canonical per-user trace-masked wallet plan for user `u` at tape `i`. -/
def traceMaskPlan {I : Type} (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length) (u : Fin (2 ^ 20)) (i : I) : PreparedWalletPlan :=
  ⟨traceMaskSalts (sched i),
    mask (sched i) (hnonempty i) (traceMaskIndex (sched i) (scheduleTraceKey sched hnonempty i u))⟩

/-- The demand-covered common tape `(H, t)` shared across all supported schedules of `Phi`. -/
abbrev ObserveCommon {I : Type} (Phi : Law I) (sched : I → List CompiledPayment)
    (dom : Finset Bytes) (b : HonestCall.Budget) :=
  (↥dom → State) × ROMCoins (campaignDemand Phi (fun i => protSigOfCompiled (sched i))) b.calls

/-- The common tape law for a fixed tag permutation `s`: uniform SHA table on `dom`
paired with independent common ordinal coins and `wallet_s` coins. -/
def observeCommonLaw {I : Type} (Phi : Law I) (sched : I → List CompiledPayment)
    (dom : Finset Bytes) (b : HonestCall.Budget) (s : Equiv.Perm State) :
    Law (ObserveCommon Phi sched dom b) :=
  letI : Nonempty (Fin (campaignDemand Phi (fun i => protSigOfCompiled (sched i)))) :=
    Fin.pos_iff_nonempty.mp (campaignDemand_pos Phi (fun i => protSigOfCompiled (sched i)))
  let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s)
  bind (uniformLaw (↥dom → State)) (fun H =>
    push (tapeLaw (commonOrdinalLaw (campaignDemand Phi (fun i => protSigOfCompiled (sched i))) wallet_s) b.calls) (Prod.mk H))

/-- The capped post-challenge key-recovery `QAlg` on the fixed-outside common tape. -/
def observeProbeQAlg {I S UA W Aux : Type}
    (Phi : Law I) (sched : I → List CompiledPayment)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (A_avail : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (D : LiteralByteProtocol.Decoder) (d0 : Input) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (b : HonestCall.Budget) (hc1 : 1 ≤ b.calls) (dom : Finset Bytes)
    (outside : Bytes → State)
    (s : Equiv.Perm State) (c' : Bank.Coins) (QA : Nat) :
    QAlg ((PreparedWalletPlan × Aux) × ObserveCommon Phi sched dom b) :=
  cappedPreparedProbeQAlg
    (fun a => a.1.1)
    (fun a nfs =>
      postChallengeProbe hc1 a.1.1 nfs a.2.2
        realModelEarlyGuard realModelTraceGuard
        (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
        (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
        A_avail (payloadSerializer compactProofVecOfPublication) x0 initial simInitial
        rngCap (aCap A_avail) ioOk ioNext (availState s0)
        (fun xs => drv xs a.1.2) (fun xs => ownDrv xs a.1.2)
        (fun x => (tag s x).val) (pubOf d0) adm D rustParser interp hok c')
    (QA + 100)

/-- The explicit counted campaign compiled from `(ownDrv, drv)` and `pageWrap` at a schedule `cs`. -/
def observeExplicitAt {S UA W : Type}
    (cs : List CompiledPayment) (hn : 0 < cs.length)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (A_avail : Nat → Fin 16 → Bool) (rngCap : Nat → Nat) (d0 : Input)
    (ownDrv : Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (drv : OwnDriver W EntryContext Unit)
    (allowed : Unit → ManySpend.Request → Prop) (dec : ∀ c r, Decidable (allowed c r))
    (s : Equiv.Perm State) :
    Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend2.AspisPublication.Publication Bytes State Unit :=
  OwnDriver.compile (MW := ManySpend.Witness F) (fun x => (tag s x).val) (fun _ _ => ())
    ownDrv (pubOf d0) adm
    (OwnDriver.pageWrap walletPostProg7Map cs (fixedFallback cs.length hn) allowed dec
      rngCap (aCap A_avail) ioOk ioNext drv 0 (availState s0)) () 0

theorem observeExplicitAt_forget {S UA W : Type}
    (cs : List CompiledPayment) (hn : 0 < cs.length)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (A_avail : Nat → Fin 16 → Bool) (rngCap : Nat → Nat) (d0 : Input)
    (ownDrv : Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (drv : OwnDriver W EntryContext Unit)
    (allowed : Unit → ManySpend.Request → Prop) (dec : ∀ c r, Decidable (allowed c r))
    (s : Equiv.Perm State) :
    let own := fun o c x w => (ownDrv o c x w).sha realKDF
    let camp := drv.project realKDF
    let A' := pageOutMaskWrap2 walletPostProg7Map cs (fixedFallback cs.length hn) allowed dec
      rngCap (aCap A_avail) ioOk ioNext camp 0 (availState s0)
    let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    forget realKDF (observeExplicitAt cs hn availState ioOk ioNext s0 A_avail rngCap d0
      ownDrv drv allowed dec s) =
      toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s := by
  dsimp only [observeExplicitAt]
  rw [OwnDriver.compile_observe_projection (triv := ownTriv), OwnDriver.pageWrap_projection]

theorem observeExplicitAt_callsBelow {S UA W : Type}
    (cs : List CompiledPayment) (hn : 0 < cs.length)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (A_avail : Nat → Fin 16 → Bool) (rngCap : Nat → Nat) (d0 : Input)
    (ownDrv : Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (drv : OwnDriver W EntryContext Unit)
    (allowed : Unit → ManySpend.Request → Prop) (dec : ∀ c r, Decidable (allowed c r))
    (s : Equiv.Perm State) (b : HonestCall.Budget)
    (hC : OwnInClass (fun o c x w => (ownDrv o c x w).sha realKDF) b (drv.project realKDF)) :
    CallsBelow b.calls (forget realKDF (observeExplicitAt cs hn availState ioOk ioNext s0
      A_avail rngCap d0 ownDrv drv allowed dec s)) := by
  rw [observeExplicitAt_forget]
  let own := fun o c x w => (ownDrv o c x w).sha realKDF
  let A' := pageOutMaskWrap2 walletPostProg7Map cs (fixedFallback cs.length hn) allowed dec
    rngCap (aCap A_avail) ioOk ioNext (drv.project realKDF) 0 (availState s0)
  let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
  let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
  have hA' : OwnInClass own (pageOutBudget b) A' :=
    pageOutMaskWrap2_inClass walletPostProg7Map cs (fixedFallback cs.length hn) allowed dec
      rngCap (aCap A_avail) ioOk ioNext own b (drv.project realKDF) 0 (availState s0) hC
  have hA_s : OwnInClass ownTriv (pageOutBudget b) A_s :=
    untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own ownTriv (pageOutBudget b) () A' hA'
  have hCctx : CtxInClass (pageOutBudget b) Cctx_s :=
    ctxInClass_inlineFree (fun _ _ => ()) ownTriv (pageOutBudget b) A_s () 0 hA_s
  have hCmod : AspisRREnv.InClass (pageOutBudget b) (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s) :=
    inClass_toModel (Witness := ManySpend.Witness F) (pubOf d0) adm (pageOutBudget b) Cctx_s hCctx
  exact AspisRREnv.campBounded_callsBelow (pageOutBudget b).work (pageOutBudget b).submissions b.calls _ hCmod

/-- Abstract per-row fixed-outside common-tape packet law equality. -/
theorem fixedOutside_common_hLaw {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
    {pivot : Fin 10 → Bool} {m D : Nat} [Nonempty (Fin D)]
    (rows : Fin m → Row pivot K E) (fb : Fin m) (en : Nat → Fin m) (serialize : Serializer8)
    (cover : ∀ j, (rowDraw ((MultiTable.protocols rows) j)).Covered D)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fb en mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (p : Explicit AspisRR.Public (ManySpend.Witness K) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (dom : Finset Bytes) (n : Nat) (hCalls : CallsBelow n (forget realKDF p))
    (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (outside : Bytes → State)
    (wallet : Law PC50)
    (test : (Journal AspisRR.Public ManySpend.Request ManySpend2.AspisPublication.Publication Bytes State Unit WalletStore WalletStore ×
      List AspisRR.Public) × List Point → Prop) :
    let P := MultiTable.protocols rows
    let RPL := MultiRpl.provider rows fb en side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := K) (MultiTable.Seed rows) dec parse
    let common := bind (uniformLaw (↥dom → State)) (fun H =>
      push (tapeLaw (commonOrdinalLaw D wallet) n) (Prod.mk H))
    (MultiRpl.lawInd P dom n rest wallet).mass
      (fun d => test (witnessPacket RPL Env x0 p (wview { d with oracle := fixedOutside dom outside d.oracle }) ())) =
    common.mass
      (fun c => test (witnessPacket RPL Env x0 p
        (restoreView P dom n { rest with outside := outside } c.1
          (fun k => fromCommonOrdinals P cover (c.2 k))) ())) := by
  intro P RPL Env common
  rw [lawInd_mass_fixedOutside P dom n rest wallet outside
    (fun d => test (witnessPacket RPL Env x0 p (wview d) ()))]
  have hcm := actual_draw_common_mass rows fb en serialize cover side initial simInitial
    cost charges exposed hdistinct dec parse x0 realKDF p dom n hCalls
    { rest with outside := outside } wallet test
  simp only [Inter.run_toKQ] at hcm
  exact hcm

/-- Per-tape handed-nullifier coverage for any view `v` (including the fixed-outside common-tape view)
at the `scheduleTraceKey` family. -/
theorem observe_common_hHon {I : Type}
    (sched : I → List CompiledPayment) (hnonempty : ∀ i : I, 0 < (sched i).length)
    (i : I) (hm : (sched i).length ≤ 2 ^ 20)
    (side0 : Multi.ScheduleSide (compiledRows (sched i))
      (fixedFallback (sched i).length (hnonempty i))
      (fixedEntry (sched i).length (hnonempty i)) walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (s : Equiv.Perm State) (c' : Bank.Coins)
    (p : Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (hreturned : ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (v : WView Bytes State (MultiTable.Seed (compiledRows (sched i)))) :
    let rows := compiledRows (sched i)
    let fb := fixedFallback (sched i).length (hnonempty i)
    let en := fixedEntry (sched i).length (hnonempty i)
    let RPL_s := MultiRpl.provider rows fb en (sideTag side0 s) initial simInitial cost charges
      (payloadSerializer compactProofVecOfPublication) exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    ∀ u ∈ ((witnessPacket RPL_s Env x0 p v ()).1.2).filterMap AspisRREnv.realSourceParser.parse,
      ∃ j : Fin (2 ^ 20), ∃ salt : Key,
        u.nullifier = R0P.nullifierHash (scheduleTraceKey sched hnonempty i j) salt := by
  intro rows fb en RPL_s Env u hu
  let d_v : TapeDraw sched i := ⟨(), v.oracle, v.simSamplerCoins, v.simCodeCoins, v.simSamplerCoins, v.simCodeCoins, v.ownCoins⟩
  have hHanded : (witnessPacket RPL_s Env x0 p v ()).1.2 =
      (firstObservation RPL_s Env AspisRREnv.realSourceParser () x0 (forget realKDF p)
        (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c') d_v).handed := by
    dsimp only [firstObservation]
    unfold witnessAdversaryFirst
    rw [qeval_bind_done]
    have hTrace := qeval_erase (pubOracle RPL_s.base ()) realKDF (advTree RPL_s Env () x0 v p)
    unfold advTree at hTrace
    rw [erase_compileJ] at hTrace
    exact (congrArg Prod.snd hTrace).symm
  rw [hHanded] at hu
  let salts : Fin (2 ^ 20) → List Key := fun j =>
    [traceInputSalt (sched i)[fixedEntry (sched i).length (hnonempty i) j.val].compiled]
  apply firstObservation_honestNF_of_traceRoster (RP := RPL_s) (E := Env)
    (cs := sched i) (hn := hnonempty i) (salts := salts) (keys := scheduleTraceKey sched hnonempty i)
  · exact F2Fac.actual_eq _ _ _ _ _ _ _ _ _
  · exact hreturned
  · intro row _ _
    let j : Fin (2 ^ 20) := ⟨row.val, row.isLt.trans_le hm⟩
    have he : fixedEntry (sched i).length (hnonempty i) j.val = row := by
      apply Fin.ext
      change min row.val ((sched i).length - 1) = row.val
      have hr := row.isLt
      exact Nat.min_eq_left (by omega)
    exact ⟨j, 0, by simp [scheduleTraceKey, he], by simp [salts, he]⟩
  · exact hu

#print axioms cappedPreparedProbeQAlg_output_congr
#print axioms observeExplicitAt_forget
#print axioms observeExplicitAt_callsBelow
#print axioms fixedOutside_common_hLaw
#print axioms observe_common_hHon
end AspisE2E.F2Morning.Probe
