import F2MorningPostChallengeProbe

/-! All query bounds apply to counterfactual KDF replies as well. -/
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

theorem probeOnPublicRoster_count {W UA : Type} {m n : Nat}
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
    (hok : InterpOK interp) (coins : Bank.Coins)
    (F : Point → Key) (QA : Nat) (hDriver : OwnDriver.Within own driver QA) :
    (qs F (probeOnPublicRoster P entry admit post seed hn sha avail serialize
      x0 initial simInitial rngCap aC ioOk ioNext u driver own tag pubOf adm D parse interp hok coins)).length
      ≤ QA + 100 := by
  dsimp only [probeOnPublicRoster]
  apply qs_length_bind_le F _ _ QA 100
  · rw [Inter.qs_toKQ]
    unfold advTree
    apply queries_compileJ_le
    apply OwnDriver.compile_within
    exact OwnDriver.pageWrapPublic_within rngCap aC ioOk ioNext post own driver 0 u QA hDriver
  · intro packet
    exact contactScan_count _ _ _ _ _ _ _ F _ _

/-- The prepared reduction receives only the original challenge data.
The unused owner reply is retained in the interface. -/
def preparedProbeQAlg {Aux : Type} (plan : Aux → PreparedWalletPlan)
    (probe : Aux → List Key → KQ (Option (Key × List Answer))) : QAlg Aux where
  salts a := (plan a).salts
  prog a _ nfs := (probe a nfs).map resultKey

theorem preparedProbeQAlg_output {Aux : Type} (plan : Aux → PreparedWalletPlan)
    (probe : Aux → List Key → KQ (Option (Key × List Answer))) (key : Key) (a : Aux) :
    ((preparedProbeQAlg plan probe).toAlg.output key a).1 =
      resultKey (run realKDF (probe a ((plan a).salts.map (R0P.nullifierHash key)))) := by
  exact run_map _ _ _

theorem preparedProbeQAlg_count {Aux : Type} (plan : Aux → PreparedWalletPlan)
    (probe : Aux → List Key → KQ (Option (Key × List Answer))) (QA : Nat)
    (h : ∀ a nfs F, (qs F (probe a nfs)).length ≤ QA + 100) :
    (preparedProbeQAlg plan probe).QCountLe (QA + 100) := by
  intro a _ nfs F
  exact (congrArg List.length (qs_map F resultKey (probe a nfs))).le.trans (h a nfs F)

#print axioms probeOnPublicRoster_count
#print axioms preparedProbeQAlg_output
#print axioms preparedProbeQAlg_count
end AspisE2E.F2Morning.Probe
