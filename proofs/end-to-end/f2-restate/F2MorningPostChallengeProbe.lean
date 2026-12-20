import F2MorningPreparedProvider
import F2MorningActualPacketCommon
import F2MorningProbeCallTail

/-! Build the complete counted key probe after the honest nullifier
answers fill the prepared mask. The auxiliary tape has no roster tag. -/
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
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (Key)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisRefine.Stage2 (EntryContext)
open AspisE2E.F2Morning.Driver
open AspisRRPageOut3Final7 AspisRRPage AspisRRIdxGame
open F2Fac F2Night Classical

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev ScriptK := Explicit AspisRR.Public (ManySpend.Witness F) Request Pub Bytes State Unit

def preparedAdmit (p : PreparedWalletPlan) (nfs : List Key) (r : Request) : Bool :=
  (routedRow p nfs r).isSome

theorem preparedAdmit_traceMask (cs : List CompiledPayment) (hn : 0 < cs.length) (key : Key)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (r : Request) :
    preparedAdmit ⟨traceMaskSalts cs, mask cs hn (traceMaskIndex cs key)⟩
      ((traceMaskSalts cs).map (R0P.nullifierHash key)) r = true ↔
        Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r := by
  unfold preparedAdmit
  rw [routedRow_traceMask cs hn key hReturn r]
  split <;> simp_all <;> rfl

def publicProbeView {m n : Nat} (P : Fin m → V1Close.PublicProtocol Compile.maskPivot F E)
    (seed : Fin n → ReplayCoin P) (h : 0 < n) (sha : Bytes → State) :
    WView Bytes State (Multi.TableSeed P) :=
  let d : Multi.TableSeed P := ⟨(seed ⟨0,h⟩).1,(seed ⟨0,h⟩).1,(seed ⟨0,h⟩).2⟩
  ⟨sha, fun j => if hj : j < n then ⟨d.realCoins,(seed ⟨j,hj⟩).1,(seed ⟨j,hj⟩).2⟩ else d,
    fun _ => d, fun _ => d⟩

/-- The counted phases on a typed roster. This consumes public data
only. Simulator coins are obtained by projecting the common tape to
the protocol tag reconstructed from the same prepared plan. -/
def probeOnPublicRoster {W UA : Type} {m n : Nat}
    (P : Fin m → V1Close.PublicProtocol Compile.maskPivot F E) (entry : Nat → Fin m)
    (admit : Request → Bool) (post : Request → Option (WireI → Program Bytes State (Reply WireI)))
    (seed : Fin n → ReplayCoin P) (hn : 0 < n) (sha : Bytes → State)
    (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (driver : OwnDriver W EntryContext Unit) (own : Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (tag : State → Nat) (pubOf : EntryContext → Pub) (adm : EntryContext → Bool)
    (D : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) : KQ (Option (Key × List Answer)) :=
  let RP := preparedProvider P entry admit avail serialize x0 initial simInitial
  let Env := modelEnvT (F := F) (Multi.TableSeed P) D parse
  let wrapped := OwnDriver.pageWrapPublic rngCap aC ioOk ioNext post driver 0 u
  let q := OwnDriver.compile (MW := ManySpend.Witness F) tag (fun _ _ => ()) own pubOf adm wrapped () 0
  let v := publicProbeView P seed hn sha
  ((advTree RP Env () x0 v q).toKQ (preparedPublicAnswers admit)).bind
    (contactExt AspisRREnv.realSourceParser (ManySpend.RplPrem.toInput parse) D interp hok coins RP)

def runWithCover {D : Nat} {R : Type} (P : ProtSig) (pos : 0 < P.1) (refuse : R)
    (run : ∀ Q : ProtSig, 0 < Q.1 → (∀ j, (rowDraw (Q.2 j)).Covered D) → KQ R) : KQ R :=
  if h : ∀ j, (rowDraw (P.2 j)).Covered D then run P pos h else .ret refuse

theorem runWithCover_congr {D : Nat} {R : Type} (P Q : ProtSig) (posP : 0 < P.1) (posQ : 0 < Q.1)
    (he : P = Q) (refuse : R)
    (run : ∀ Q : ProtSig, 0 < Q.1 → (∀ j, (rowDraw (Q.2 j)).Covered D) → KQ R) :
    runWithCover P posP refuse run = runWithCover Q posQ refuse run := by
  cases he
  rfl

theorem runWithCover_active {D : Nat} {R : Type} (P : ProtSig) (pos : 0 < P.1) (refuse : R)
    (run : ∀ Q : ProtSig, 0 < Q.1 → (∀ j, (rowDraw (Q.2 j)).Covered D) → KQ R)
    (cover : ∀ j, (rowDraw (P.2 j)).Covered D) :
    runWithCover P pos refuse run = run P pos cover := dite_eq_left cover

def postChallengeProbe {W UA : Type} {D n : Nat} (hn : 0 < n)
    (plan : PreparedWalletPlan) (nfs : List Key) (t : ROMCoins D n)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (sha : Bytes → State) (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (driver : List TypedPublic → OwnDriver W EntryContext Unit)
    (own : List TypedPublic → Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (tag : State → Nat) (pubOf : EntryContext → Pub) (adm : EntryContext → Bool)
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) : KQ (Option (Key × List Answer)) :=
  let P := restoreProtocols eg tg g4 plan nfs
  let xs := restoreRows plan nfs
  runWithCover P plan.plan.pos none fun Q pos h =>
    probeOnPublicRoster Q.2
      (fixedEntry Q.1 pos)
      (preparedAdmit plan nfs) (preparedPageRoute plan nfs)
      (projectROMCoins Q h t) hn sha avail serialize x0 initial simInitial rngCap aC ioOk ioNext u
      (driver xs) (own xs) tag pubOf adm dec parse interp hok coins

#print axioms preparedAdmit_traceMask
#print axioms probeOnPublicRoster
#print axioms postChallengeProbe
end AspisE2E.F2Morning.Probe
