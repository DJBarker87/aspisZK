import F2MorningPostChallengeAssembly
import F2MorningPublicProbeTransport

/-! Assemble the original phase program from the prepared public
inputs without normalizing any concrete compiler row. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisRR.RealWitnessGame AspisRR.TableEnv
open ManySpend ManySpend.Multi ManySpend.RrFix ManySpend.AdaptivePublic
open PTOP.R2L PTOP.Satisfier PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open PVSim.Causal
open AspisE2E.F2Count AspisE2E.F2Reduction
open AspisE2E.WitnessHardnessN1 (Key)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisRefine.Stage2 (EntryContext)
open AspisE2E.F2Morning.Driver
open AspisRRPage AspisRRIdxGame
open F2Fac

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev ScriptK := Explicit AspisRR.Public (ManySpend.Witness F) Request Pub Bytes State Unit

theorem counted_postChallenge_probe {W UA : Type} {D m n : Nat} (hn : 0 < n) (hm : 0 < m)
    (rows : Fin m → Row Compile.maskPivot F E) (fallback : Fin m)
    (plan : PreparedWalletPlan) (nfs : List Key) (t : ROMCoins D n)
    (xs : List TypedPublic) (hx : restoreRows plan nfs = xs)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (hTag : restoreProtocols eg tg g4 plan nfs = (⟨m, MultiTable.protocols rows⟩ : ProtSig))
    (cover : ∀ j, (rowDraw ((MultiTable.protocols rows) j)).Covered D)
    (hAdmit : ∀ r, preparedAdmit plan nfs r = true ↔ Allowed (schedulePolicy rows (fixedEntry m hm)) r)
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (sha : Bytes → State) (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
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
      (OwnDriver.pageWrapPublic rngCap aC ioOk ioNext (preparedPageRoute plan nfs) (driver xs) 0 u) () 0 = p)
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) :
    let RP := MultiRpl.provider rows fallback (fixedEntry m hm) side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) dec parse
    let seed := projectROMCoins (⟨m, MultiTable.protocols rows⟩ : ProtSig) cover t
    let v := publicProbeView (MultiTable.protocols rows) seed hn sha
    postChallengeProbe hn plan nfs t eg tg g4 sha avail serialize x0 initial simInitial
      rngCap aC ioOk ioNext u driver own tag pubOf adm dec parse interp hok coins =
      ((advTree RP Env () x0 v p).toKQ (Function.uncurry (pubOracle RP.base ()))).bind
        (contactExt AspisRREnv.realSourceParser (ManySpend.RplPrem.toInput parse) dec interp hok coins RP) := by
  intro RP Env seed v
  exact (postChallengeProbe_select hn plan nfs t eg tg g4 ⟨m,MultiTable.protocols rows⟩ hm hTag cover xs hx
    sha avail serialize x0 initial simInitial rngCap aC ioOk ioNext u
    driver own tag pubOf adm dec parse interp hok coins).trans
      (probeOnPublicRoster_eq_original rows fallback (fixedEntry m hm) side hdistinct
        (preparedAdmit plan nfs) (preparedPageRoute plan nfs) hAdmit seed hn sha avail hAvail
        serialize x0 initial simInitial cost charges exposed rngCap aC ioOk ioNext u
        (driver xs) (own xs) tag pubOf adm p hDriver dec parse interp hok coins)

#print axioms counted_postChallenge_probe
end AspisE2E.F2Morning.Probe
