import F2MorningPublicProbeCoinView
import F2MorningPostChallengeCount

/-! Exact key-recovery guess at the original normalized packet. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisRR.RealWitnessGame AspisRR.TableEnv AspisRR.RealSwap
open ManySpend ManySpend.Multi ManySpend.RrFix ManySpend.AdaptivePublic
open PTOP.R2L PTOP.Satisfier PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open PVSim.Causal
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.IdealKeyRecovery AspisE2E.F2WitnessIdeal
open AspisE2E.WitnessHardnessN1 (Key)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisRefine.Stage2 (EntryContext)
open AspisE2E.F2Morning.Driver
open AspisRRPage AspisRRIdxGame
open F2Fac

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev ScriptK := Explicit AspisRR.Public (ManySpend.Witness F) Request Pub Bytes State Unit

theorem prepared_hOut {W UA : Type} {D m n : Nat} (hn : 0 < n) (hm : 0 < m)
    (rows : Fin m → Row Compile.maskPivot F E) (fallback : Fin m)
    (plan : PreparedWalletPlan) (key : Key) (t : ROMCoins D n)
    (xs : List TypedPublic)
    (hx : restoreRows plan (plan.salts.map (R0P.nullifierHash key)) = xs)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (hTag : restoreProtocols eg tg g4 plan (plan.salts.map (R0P.nullifierHash key)) = (⟨m, MultiTable.protocols rows⟩ : ProtSig))
    (cover : ∀ j, (rowDraw ((MultiTable.protocols rows) j)).Covered D)
    (hAdmit : ∀ r, preparedAdmit plan (plan.salts.map (R0P.nullifierHash key)) r = true ↔ Allowed (schedulePolicy rows (fixedEntry m hm)) r)
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (dom : Finset Bytes) (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (H : ↥dom → State)
    (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (hAvail : ∀ j x k, k < 8 → (rows j).ready x k = avail k)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback (fixedEntry m hm) mu nu epsChk)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (cost : Request → CallCost) (charges : Request → CallCharges) (exposed : Pub → List Bytes)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (driver : List TypedPublic → OwnDriver W EntryContext Unit)
    (own : List TypedPublic → Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (tag : State → Nat) (pubOf : EntryContext → Pub) (adm : EntryContext → Bool)
    (p : ScriptK)
    (hDriver : OwnDriver.compile (MW := ManySpend.Witness F) tag (fun _ _ => ()) (own xs) pubOf adm
      (OwnDriver.pageWrapPublic rngCap aC ioOk ioNext (preparedPageRoute plan (plan.salts.map (R0P.nullifierHash key))) (driver xs) 0 u) () 0 = p)
    (hCalls : CallsBelow n (forget realKDF p))
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) :
    let RP := MultiRpl.provider rows fallback (fixedEntry m hm) side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) dec parse
    let seed := projectROMCoins (⟨m, MultiTable.protocols rows⟩ : ProtSig) cover t
    let v := restoreView (MultiTable.protocols rows) dom n rest H seed
    let A := preparedProbeQAlg (fun a : PreparedWalletPlan × ROMCoins D n => a.1)
      (fun a nfs => postChallengeProbe hn a.1 nfs a.2 eg tg g4 v.oracle avail serialize x0 initial simInitial
        rngCap aC ioOk ioNext u driver own tag pubOf adm dec parse interp hok coins)
    (A.toAlg.output key (plan,t)).1 =
      resultKey (run realKDF (contactExt AspisRREnv.realSourceParser (ManySpend.RplPrem.toInput parse)
        dec interp hok coins RP ((advTree RP Env () x0 v p).eval
          (Function.uncurry (pubOracle RP.base ())) realKDF))) := by
  intro RP Env seed v A
  unfold A
  rw [preparedProbeQAlg_output]
  have hProbe := counted_postChallenge_probe hn hm rows fallback plan
    (plan.salts.map (R0P.nullifierHash key)) t xs hx eg tg g4 hTag cover hAdmit hdistinct
    v.oracle avail serialize hAvail side x0 initial simInitial cost charges exposed rngCap aC ioOk ioNext u
    driver own tag pubOf adm p hDriver dec parse interp hok coins
  dsimp only at hProbe ⊢
  rw [hProbe, F2WitnessIdeal.run_bind, Inter.run_toKQ]
  have hView := publicProbeView_exec_eq rows fallback serialize RP rfl Env
    (fun _ _ _ _ => rfl) dom rest H seed hn x0 p realKDF hCalls
  exact congrArg (fun j => resultKey (run realKDF (contactExt AspisRREnv.realSourceParser
    (ManySpend.RplPrem.toInput parse) dec interp hok coins RP j))) hView.symm

#print axioms prepared_hOut
end AspisE2E.F2Morning.Probe
