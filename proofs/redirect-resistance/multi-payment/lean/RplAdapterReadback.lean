import RplProvider
import RplTaskReadback

noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate62
open ManySpend.TraceFold

variable (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

/-- Execute the actual adapter after successful tree reconstruction. The
conclusion exposes reply, next store and the entire smaller patch list. -/
theorem adapterProgram_readback (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (dig : State) (j : Fin PTOP.CallLawPivot.K) (pub originalPub : PVSim.Causal.Publication)
    (replay : List (Bytes × State)) (H : Bytes → State) (originalReader : TreeReader)
    (selected : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape =
        .inr (some (j,pub,replay)))
    (readback : evalProgram H
      (readTasks (treeTasks pub)
        (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr)) =
          originalReader)
    (publication : replacePublication originalReader pub = originalPub) :
    evalProgram H (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available x st pc tape dig) =
    ((some (ManySpend2.AspisPublication.wire serialize x originalPub (publicCoins pc j.val).1),
      transcriptLogX x originalPub (publicTCReader (tape j).tc) ++
        headReadsX x (variant x) dig (publicCoins pc j.val).1 originalReader ++ topPatches originalReader),
      (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).2) := by
  unfold adapterProgram
  dsimp only
  rw [selected, evalProgram_bind, readback]
  simp only [evalProgram, publication, adapterView]

end Simulator
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.adapterProgram_readback
