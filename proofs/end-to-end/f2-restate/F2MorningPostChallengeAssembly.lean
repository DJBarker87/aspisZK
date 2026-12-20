import F2MorningPostChallengeProbe
import F2MorningPreparedProviderReplay

/-! Assemble the concrete checked page driver and contact probe after
filling the canonical public mask. -/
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
open AspisRRPageOut3Final7 AspisRRPage AspisRRIdxGame
open F2Fac F2Night Classical

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev Pub := ManySpend2.AspisPublication.Publication

/-- Selection of a public runtime from the challenge-filled mask. The
dependent tag may be rewritten without reducing the counted program. -/
theorem postChallengeProbe_select {W UA : Type} {D n : Nat} (hn : 0 < n)
    (plan : PreparedWalletPlan) (nfs : List Key) (t : ROMCoins D n)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (Q : ProtSig) (pos : 0 < Q.1) (hq : restoreProtocols eg tg g4 plan nfs = Q)
    (cover : ∀ j, (rowDraw (Q.2 j)).Covered D)
    (xs : List TypedPublic) (hx : restoreRows plan nfs = xs)
    (sha : Bytes → State) (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (driver : List TypedPublic → OwnDriver W EntryContext Unit)
    (own : List TypedPublic → Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (tag : State → Nat) (pubOf : EntryContext → Pub) (adm : EntryContext → Bool)
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) :
    postChallengeProbe hn plan nfs t eg tg g4 sha avail serialize x0 initial simInitial
      rngCap aC ioOk ioNext u driver own tag pubOf adm dec parse interp hok coins =
    probeOnPublicRoster Q.2 (fixedEntry Q.1 pos) (preparedAdmit plan nfs)
      (preparedPageRoute plan nfs) (projectROMCoins Q cover t) hn sha avail serialize
      x0 initial simInitial rngCap aC ioOk ioNext u (driver xs) (own xs)
      tag pubOf adm dec parse interp hok coins := by
  let run := fun (P : ProtSig) (pos : 0 < P.1) (h : ∀ j, (rowDraw (P.2 j)).Covered D) =>
    probeOnPublicRoster P.2 (fixedEntry P.1 pos) (preparedAdmit plan nfs) (preparedPageRoute plan nfs)
      (projectROMCoins P h t) hn sha avail serialize x0 initial simInitial rngCap aC ioOk ioNext u
      (driver (restoreRows plan nfs)) (own (restoreRows plan nfs)) tag pubOf adm dec parse interp hok coins
  calc
    _ = runWithCover Q pos none run :=
      runWithCover_congr (restoreProtocols eg tg g4 plan nfs) Q plan.plan.pos pos hq none run
    _ = run Q pos cover := runWithCover_active Q pos none run cover
    _ = _ := by
      dsimp only [run]
      rw [hx]

#print axioms postChallengeProbe_select
end AspisE2E.F2Morning.Probe
