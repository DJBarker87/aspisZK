import RplTree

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

def adapterProgram (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State) :
    Program Bytes State ((Reply Wire × Patch Bytes State) × WalletStore) :=
  let v := adapterView variant available x st
  let obs := callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig id tape
  let original := adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant available serialize x st pc tape dig
  match obs with
  | .inr (some (i, pub, _)) =>
    let tc := publicTCReader (tape i).tc
    let tr := finiteReader (publicTRPositions (decodePublic40 tc).queries) (tape i).tr
    (readTasks (treeTasks pub) tr).bind fun tr' =>
      let pub' := replacePublication tr' pub
      .done ((some (ManySpend2.AspisPublication.wire serialize x pub' (publicCoins pc i.val).1),
        transcriptLogX x pub' tc ++ headReadsX x v.variant dig (publicCoins pc i.val).1 tr' ++ topPatches tr'),
        original.2)
  | _ => .done original

def phases :
    ProgPhases AspisRR.Public Request Wire Bytes State Unit WalletStore
      (S pivot g base words layout tower ext terminal queryPoint foldPoint)
      (SS pivot g base words layout tower ext terminal queryPoint foldPoint) where
  sampler := fun _ _ _ _ st seed => .done ((seed.simCoins,seed.publicTape),st)
  code := fun _ _ _ x sample st _ => .ask x.pubBytes fun dig =>
    adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available x st sample.1 sample.2 dig

/-- Auxiliary provider only; the privacy provider and its base stay unchanged. -/
def provider (exposed : Wire → List Bytes) :=
  { (RP exposed) with
    simulateP := phases pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available }

theorem base_eq (exposed : Wire → List Bytes) :
    (provider pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed).base =
      (RP exposed).base := rfl

/-- The original reservation/history update is retained, for every possible
sequence of answers to the new reads. -/
theorem adapterProgram_store (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (result : (Reply Wire × Patch Bytes State) × WalletStore)
    (h : AspisRR.RealDelivered.returns
      (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x st pc tape dig) result) :
    result.2 = (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).2 := by
  unfold adapterProgram at h
  dsimp only at h
  split at h
  · exact returns_readTasks_bind _ _ (fun r => r.2 = (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).2) (by
      intro tr r hr
      cases hr
      rfl) _ result h
  · cases h; rfl

theorem adapterProgram_aligned (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (pub : Wire) (patch : Patch Bytes State) (st' : WalletStore)
    (h : AspisRR.RealDelivered.returns
      (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x st pc tape dig) ((some pub,patch),st')) :
    pub.statement = x := by
  unfold adapterProgram at h
  dsimp only at h
  split at h
  · have hP := returns_readTasks_bind _ _
        (fun r => ∀ p, r.1.1 = some p → p.statement = x) (by
          intro tr r hr
          cases hr
          intro p hp
          cases hp
          rfl) _ _ h
    exact hP pub rfl
  · have hw := congrArg (fun z => z.1.1) h
    simp only [adapterResult] at hw
    unfold wireReply at hw
    split at hw
    · cases hw; rfl
    · cases hw

theorem aspis_simulatorAligned (exposed : Wire → List Bytes) :
    AspisRR.RealDelivered.SimulatorAligned
      (provider pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed) := by
  intro f i c r m ss seed pub patch ss' _ hret
  obtain ⟨dig, h⟩ := hret
  exact adapterProgram_aligned pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 serialize variant available r.publicInput ss m.1 m.2 dig pub patch ss' h

end Simulator
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.base_eq
#print axioms ManySpend.Rpl.adapterProgram_store
#print axioms ManySpend.Rpl.adapterProgram_aligned
#print axioms ManySpend.Rpl.aspis_simulatorAligned
