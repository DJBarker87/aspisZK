import AspisPublicProvider
import AttSimAdapter
import PublicCampaignSeed
import PublicViewBinding
import NativeOperationalJoin

noncomputable section
open Classical
namespace ManySpend.AttProvider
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
open ManySpend.PublicProvider hiding nativeReply nativeCode nativeCode_run publicPhases provider provider_coherent adapterView_eq_native
local notation "Wire" => ManySpend.AttSampler.Wire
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

/-- Native successful nonce is taken at the native successful attempt index. -/
def nativeReply (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (pc : PC50)
    (r : CallResult21) : Reply Wire :=
  match r.outcome with
  | .published i p => some (ManySpend2.AspisPublication.wire serialize x p (publicCoins pc i).1,i)
  | _ => none

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

def nativeCode (_ : Nat) (_ : Unit) (_ : Request) (x : AspisRR.Public)
    (w : Witness F) (pc : PC50) (st : WalletStore)
    (_ : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    HonestCall.Program Bytes State (Reply Wire × WalletStore) :=
  (convert (PVSim.Causal.record
    (honestCallGuarded21 (withCoins50
      (input pivot g base layout words tower ext terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
        allocateWeights allocateEvaluation w x st.history) pc) st.nonces))).bind fun z =>
    .done (nativeReply serialize x pc z.2, {(retainReads st z.1) with nonces := z.2.store})

/-- Read-for-read native join, retaining the original guarded call and all
returned reservations/history. Only the publication projection is refined. -/
theorem nativeCode_run (i : Nat) (r : Request) (x : AspisRR.Public) (w : Witness F)
    (pc : PC50) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint) (H : Bytes → State) :
    (HonestCall.lift (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
      (Ctx := Unit) (.code i)
      (nativeCode pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize i () r x w pc st seed)).run H =
    let z := AspisV8R19.MemoizedProgramLaw.eval H
      (honestCallGuarded21 (withCoins50
        (input pivot g base layout words tower ext terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
          allocateWeights allocateEvaluation w x st.history) pc) st.nonces)
    ((nativeReply serialize x pc z.2,{(retainReads st z.1) with nonces := z.2.store}),
      z.1.map (fun qa => HonestCall.Entry.read (.code i) qa.1 qa.2)) := by
  exact OperationalJoin.run_receipt _ H (.code i) _

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

def publicPhases :
    ProgPhases AspisRR.Public Request Wire Bytes State Unit WalletStore
      (S pivot g base words layout tower ext terminal queryPoint foldPoint)
      (SS pivot g base words layout tower ext terminal queryPoint foldPoint) where
  sampler := fun _ _ _ _ st seed => .done ((seed.simCoins,seed.publicTape),st)
  code := fun i c r x sample st seed =>
    (ManySpend.AttSampler.simulateP pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize).code i c r x sample st
        (seed.simCoins,seed.publicTape)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

/-- The concrete provider has no arbitrary native-shaped simulator template.
The simulator uses only its public view and its independent fresh coordinates.
Variant/availability alignment with the native family is stated separately. -/
def provider (exposed : Wire → List Bytes) :
    ProgProvider Unit AspisRR.Public (Witness F) Request Wire Bytes State Unit
      WalletStore WalletStore (S pivot g base words layout tower ext terminal queryPoint foldPoint)
      PC50 (SS pivot g base words layout tower ext terminal queryPoint foldPoint) where
  base := {
    publicOf := fun _ _ r => r.publicInput
    allowed := fun _ r => Allowed policy r
    allowedDecidable := fun _ _ => Classical.propDecidable _
    wellFormed := fun x => sourcePublicCheck x = true
    relation := Relation pivot g base layout words tower terminal
    relationDecidable := fun _ _ => Classical.propDecidable _
    fixedFamily := fun _ w => ∃ n, family n = w
    witnessFor := fun _ _ r => family r.note
    witnessFromFamily := fun _ _ r _ => ⟨r.note,rfl⟩
    allowedWellFormed := fun _ _ _ h => h.1
    allowedWitness := fun _ _ r h => ⟨h.1,familyTyped r h,familyValid r h⟩
    witnessValid := WitnessValid pivot g base layout words tower terminal
    allocationTotal := fun _ _ => PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation
    witnessValid_added := fun _ _ r h => familyValid r h
    allocation_total_added := fun _ r h => allocation r h
    observeRead := observeRead
    simObserveRead := observeRead
    initial := initial
    simInitial := simInitial
    sampler := fun _ _ _ _ st seed => .done (seed.realCoins,st)
    code := nativeCode pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize
    simulate := (publicPhases pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available).forget
    publicationStatement := fun p => p.1.statement
    cost := cost
    charges := charges }
  simulateP := publicPhases pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 serialize variant available
  exposed := exposed

set_option hygiene false in
local notation "RP" => provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

theorem provider_coherent (exposed : Wire → List Bytes) : (RP exposed).Coherent := rfl

/-- Exact view binding needed to apply baseline_public at a native call start.
Only the variant and availability are premises; the store/history fields align
by construction. Neither premise follows from WitnessValid. -/
theorem adapterView_eq_native (w : Witness F) (x : AspisRR.Public) (st : WalletStore)
    (hv : (input pivot g base layout words tower ext terminal domain queryPoint foldPoint
      earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history).variant = variant x)
    (ha : ∀ k, ((input pivot g base layout words tower ext terminal domain queryPoint foldPoint
      earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history).data k).available =
        available x st k) :
    pubView (input pivot g base layout words tower ext terminal domain queryPoint foldPoint
      earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history) st.nonces =
      adapterView variant available x st := by
  exact view_binding _ st x variant available rfl rfl hv ha

theorem nativeReply_forget (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public)
    (pc : PC50) (r : CallResult21) :
    (nativeReply serialize x pc r).map Prod.fst =
      ManySpend.PublicProvider.nativeReply serialize x pc r := by
  cases h : r.outcome <;> simp only [nativeReply, PublicProvider.nativeReply, h] <;> rfl

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.nativeCode_run
#print axioms ManySpend.AttProvider.provider_coherent
#print axioms ManySpend.AttProvider.adapterView_eq_native

#print axioms ManySpend.AttProvider.nativeReply_forget
