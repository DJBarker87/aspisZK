import RplCanonicalBinding

/-! Soundness source pin: archive aspis/blitz-integrate-20261202,
2d69ef36574. preTrace, CallStart, callPatch, ProviderPatchCap are copied
identically below into a local namespace. Publication remains the actual Wire
carrier; it is not OraclePortStoredExperimentC4.Input. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
def preTrace (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed) :
    PTrace Public Request Publication Q A Ctx ((Reply Publication × Patch Q A) × SimStore) :=
  .mark (.samplerStarts i) ((plift (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).bind fun z =>
    .mark (.codeStarts i) (plift (.simulator i .code) (RP.simulateP.code i c r x z.1 z.2 cc)))
structure CallStart (Public Request Q A Ctx SimStore Seed : Type) where
  context : Ctx
  request : Request
  statement : Public
  store : SimStore
  samplerCoins : Seed
  codeCoins : Seed
  oracle : Q → A
  state : OracleState Q A
variable [DecidableEq Q]
def callPatch (i : Nat) (a : CallStart Public Request Q A Ctx SimStore Seed) : Patch Q A :=
  ((preTrace RP i a.context a.request a.statement a.store a.samplerCoins a.codeCoins).runFrom a.oracle a.state).result.1.2

def ProviderPatchCap (P : Nat) : Prop := ∀ i a, (callPatch RP i a).length ≤ P

theorem plift_returns {R : Type} (p : Program Q A R) (o : Origin) (H : Q → A)
    (s : OracleState Q A) : AspisRR.RealDelivered.returns p
      ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).result := by
  induction p generalizing s with
  | done r => rfl
  | ask q next ih => exact ⟨effective s.patches H q, ih _ _⟩
end ManySpend.RplPrem
end

noncomputable section
open Classical
namespace ManySpend.RplPrem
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
local notation "RP" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges


open ManySpend.PublicProvider
open PTOP.ComposeFactor33P


open ManySpend.Rpl

theorem hstmt_wire (exposed : Wire → List Bytes) :
    (RP exposed).base.publicationStatement = ManySpend2.AspisPublication.Publication.statement := rfl

/-- Complete transcript-address list, including order and multiplicity. -/
theorem transcript_addresses (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (tc : Reader40) (tr : TreeReader) :
    (transcriptLogX x (replacePublication tr pub) tc).map Prod.fst =
    (transcriptReads10 x ⟨pub, transcriptAnswersX tc⟩).map Prod.fst := rfl

theorem adapter_patch_cap (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (result : (Reply Wire × Patch Bytes State) × WalletStore)
    (h : AspisRR.RealDelivered.returns
      (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x st pc tape dig) result) :
    result.1.2.length ≤ 120 := by
  unfold adapterProgram at h
  dsimp only at h
  split at h
  · exact returns_readTasks_bind _ _ (fun z => z.1.2.length ≤ 120) (by
      intro tr z hz
      cases hz
      exact le_of_eq (published_patch_length _ _ _ _ _ _ _)) _ result h
  · rename_i hobs
    cases h
    simp only [adapterResult]
    cases ho : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape with
    | inl tag => simp [outputReads62]
    | inr op =>
      cases op with
      | none => simp [outputReads62]
      | some z => exact False.elim (hobs z.1 z.2.1 z.2.2 ho)

theorem hPatchCap (exposed : Wire → List Bytes) : ProviderPatchCap (RP exposed) 120 := by
  intro i a
  change ((plift (.simulator i .code)
    ((ManySpend.Rpl.phases pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available).code i a.context a.request a.statement
        (a.samplerCoins.simCoins, a.samplerCoins.publicTape) a.store a.codeCoins)).runFrom a.oracle a.state).result.1.2.length ≤ 120
  have h := plift_returns (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
    ((ManySpend.Rpl.phases pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available).code i a.context a.request a.statement
        (a.samplerCoins.simCoins, a.samplerCoins.publicTape) a.store a.codeCoins)
    (.simulator i .code) a.oracle a.state
  obtain ⟨dig, hd⟩ := h
  exact adapter_patch_cap pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 serialize variant available a.statement a.store
      a.samplerCoins.simCoins a.samplerCoins.publicTape dig _ hd

end Simulator
end ManySpend.RplPrem
end
#print axioms ManySpend.RplPrem.hstmt_wire
#print axioms ManySpend.RplPrem.transcript_addresses
#print axioms ManySpend.RplPrem.adapter_patch_cap
#print axioms ManySpend.RplPrem.hPatchCap
