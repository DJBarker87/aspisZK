import F2MorningPostChallengeCount

/-! Count the public postchallenge probe on every supported answer branch. -/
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
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal
open AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (Key)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisRefine.Stage2 (EntryContext)
open AspisE2E.F2Morning.Driver
open AspisRRPageOut3Final7 AspisRRPage AspisRRIdxGame
open F2Fac F2Night Classical

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev Pub := ManySpend2.AspisPublication.Publication

theorem postChallengeProbe_count {W UA : Type} {D n : Nat} (hn : 0 < n)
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
    (hok : InterpOK interp) (coins : Bank.Coins)
    (F : Point → Key) (QA : Nat)
    (hWithin : OwnDriver.Within (own (restoreRows plan nfs)) (driver (restoreRows plan nfs)) QA) :
    (qs F (postChallengeProbe hn plan nfs t eg tg g4 sha avail serialize x0 initial simInitial
      rngCap aC ioOk ioNext u driver own tag pubOf adm dec parse interp hok coins)).length
      ≤ QA + 100 := by
  unfold postChallengeProbe runWithCover
  dsimp only
  split
  · exact probeOnPublicRoster_count _ _ _ _ _ hn sha avail serialize x0 initial simInitial
      rngCap aC ioOk ioNext u _ _ tag pubOf adm dec parse interp hok coins F QA hWithin
  · exact Nat.zero_le _

#print axioms postChallengeProbe_count
end AspisE2E.F2Morning.Probe
