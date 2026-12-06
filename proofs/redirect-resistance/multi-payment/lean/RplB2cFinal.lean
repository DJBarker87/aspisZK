import RplB2cCall
import RplB2cMapping
import RplB2cRawFinding

noncomputable section
open Classical
namespace ManySpend.Rpl.B2c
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

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => ManySpend.PublicProvider.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges


open ManySpend.PublicProvider
open PTOP.ComposeFactor33P


/-- Final effective-oracle form: actual published paths, actual occurrence log,
actual root patch, and ONE fixed call target list of length 9504. -/
theorem completed_provider_five (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j,pub,replay)))
    (K : Bytes → State) (t : Fin 3) :
    let before := finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr
    let after := (execute K (treeTasks pub) before).1
    AspisRR.BlitzB2cW3.ProviderBelowReads K (publishedOwn (replacePublication after pub) t) (aux K before pub t) ∧
    AspisRR.BlitzB2cW3.ProviderPositions (labels after t 18 0) (subtree after pub t 0) (subtree after pub t 1)
      (publishedOwn (replacePublication after pub) t) (opened pub t) ∧
    AspisRR.BlitzB2cW3.ProviderConstruction (subtree after pub t 0) (subtree after pub t 1) (aux K before pub t) ∧
    AspisRR.BlitzB2cW3.ProviderFrontier (subtree after pub t 0) (subtree after pub t 1)
      (fixedCallTargets pivot g base words layout tower ext terminal queryPoint foldPoint tape) ∧
    AspisRR.BlitzB2cW3.ProviderClosingPoint K (rootPatch after t) (labels after t 18 0)
      (subtree after pub t 0) (subtree after pub t 1) (publishedOwn (replacePublication after pub) t) := by
  dsimp only
  simp only [published_own_eq]
  have five := callDraw_provider_five pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig tape j pub replay h K t
  exact ⟨five.1,five.2.1,five.2.2.1,(fun d hd => List.mem_flatMap.mpr
    ⟨t,List.mem_finRange t,five.2.2.2.1 d hd⟩),five.2.2.2.2⟩

/-- Raw-H form: no raw/effective equality is assumed globally, only consistency
of the actual below-root receipts of this tree with raw H. -/
theorem completed_provider_five_raw (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j,pub,replay)))
    (K H : Bytes → State) (t : Fin 3)
    (raw : ∀ av ∈ aux K (finiteReader (publicTRPositions
      (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr) pub t, av.2 = H av.1) :
    let before := finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr
    let after := (execute K (treeTasks pub) before).1
    AspisRR.BlitzB2cW3.ProviderBelowReads H (publishedOwn (replacePublication after pub) t) (aux K before pub t) ∧
    AspisRR.BlitzB2cW3.ProviderPositions (labels after t 18 0) (subtree after pub t 0) (subtree after pub t 1)
      (publishedOwn (replacePublication after pub) t) (opened pub t) ∧
    AspisRR.BlitzB2cW3.ProviderConstruction (subtree after pub t 0) (subtree after pub t 1) (aux K before pub t) ∧
    AspisRR.BlitzB2cW3.ProviderFrontier (subtree after pub t 0) (subtree after pub t 1)
      (fixedCallTargets pivot g base words layout tower ext terminal queryPoint foldPoint tape) ∧
    AspisRR.BlitzB2cW3.ProviderClosingPoint H (rootPatch after t) (labels after t 18 0)
      (subtree after pub t 0) (subtree after pub t 1) (publishedOwn (replacePublication after pub) t) := by
  dsimp only
  simp only [published_own_eq]
  have five := callDraw_provider_five pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig tape j pub replay h K t
  have rawPair := callDraw_provider_raw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig tape j pub replay h K H t raw
  exact ⟨rawPair.1,five.2.1,five.2.2.1,(fun d hd => List.mem_flatMap.mpr
    ⟨t,List.mem_finRange t,five.2.2.2.1 d hd⟩),rawPair.2⟩

end Simulator
end ManySpend.Rpl.B2c
end
#print axioms ManySpend.Rpl.B2c.completed_provider_five
#print axioms ManySpend.Rpl.B2c.completed_provider_five_raw
