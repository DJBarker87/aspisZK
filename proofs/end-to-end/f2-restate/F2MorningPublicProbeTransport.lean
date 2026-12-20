import F2MorningPostChallengeProbe
import F2MorningPreparedProviderReplay

/-! Pointwise program transport from the original driver to the
post-challenge public probe, retaining its first-contact scan. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisRR.RealWitnessGame AspisRR.TableEnv
open ManySpend ManySpend.Multi ManySpend.AdaptivePublic
open PTOP.R2L PTOP.Satisfier PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open PVSim.Causal
open AspisE2E.F2Count AspisE2E.F2Reduction
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisRefine.Stage2 (EntryContext)
open AspisE2E.F2Morning.Driver
open AspisRRPage AspisRRIdxGame

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev ScriptK := Explicit AspisRR.Public (ManySpend.Witness F) Request Pub Bytes State Unit

theorem probeOnPublicRoster_eq_original {m n : Nat} {W UA : Type} (rows : Fin m → Row Compile.maskPivot F E)
    (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (admit : Request → Bool) (post : Request → Option (WireI → Program Bytes State (Reply WireI)))
    (hAdmit : ∀ r, (admit r = true) ↔ Allowed (schedulePolicy rows entry) r)
    (seed : Fin n → ReplayCoin (MultiTable.protocols rows)) (hn : 0 < n) (sha : Bytes → State)
    (avail : Nat → Fin 16 → Bool) (hAvail : ∀ j x k, k < 8 → (rows j).ready x k = avail k)
    (serialize : Serializer8) (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (cost : Request → CallCost) (charges : Request → CallCharges) (exposed : Pub → List Bytes)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (driver : OwnDriver W EntryContext Unit)
    (own : Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (tag : State → Nat) (pubOf : EntryContext → Pub) (adm : EntryContext → Bool)
    (p : ScriptK)
    (hDriver : OwnDriver.compile (MW := ManySpend.Witness F) tag (fun _ _ => ()) own pubOf adm
      (OwnDriver.pageWrapPublic rngCap aC ioOk ioNext post driver 0 u) () 0 = p)
    (D : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) :
    let RP := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let v := publicProbeView (MultiTable.protocols rows) seed hn sha
    probeOnPublicRoster (MultiTable.protocols rows) entry admit post seed hn sha avail serialize x0
      initial simInitial rngCap aC ioOk ioNext u driver own tag pubOf adm D parse interp hok coins =
    ((advTree RP Env () x0 v p).toKQ (Function.uncurry (pubOracle RP.base ()))).bind
      (contactExt AspisRREnv.realSourceParser (ManySpend.RplPrem.toInput parse) D interp hok coins RP) := by
  intro RP Env v
  dsimp only [probeOnPublicRoster]
  rw [hDriver]
  exact (table_prepared_probe rows fallback entry admit avail serialize side x0 initial simInitial
    cost charges exposed D parse hdistinct hAdmit hAvail v p interp hok coins).symm

#print axioms probeOnPublicRoster_eq_original
end AspisE2E.F2Morning.Probe
