import ManySpendInstance
import HonestCallProgrammedComposition

/-! Concrete revision-2 simulator adapter. Uses the existing public-template
sim62 and its replay pairs, with the same original simulator after forgetting
patches. Exposure recovery and public-template law remain explicit duties. -/
set_option autoImplicit false
noncomputable section
namespace ManySpend.ProgrammedAspis
open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PVSim.Prelude
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeTerminal31P

/-- Replay from the existing one-payment observation, including bottom. -/
def simPatches : Option (Observation31 (Publication × List (Bytes × State))) → Patch Bytes State
  | none => []
  | some o => outputReads62 o

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable (pivot : Fin 10 → Bool)
  (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
  (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : PTOP.LinkModel.TowerBasis base)
  (ext : _root_.Equiv PVSim.Causal.E5 E)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
  (allocateWeights : OpeningMaterial21 → E5 → Bool)
  (allocateEvaluation : Vector5 256 → Bool)

variable (serialize : PVSim.Causal.Serializer8)
  (uploadKeys : AspisRR.Public → PVSim.Causal.Publication → List Bytes)


def programmedSimulate
    (publicTemplate : AspisRR.Public → CallInputs21 (ArithmeticColumns23 F) (PTOP.EarlyRows.Columns F 10)) :
    ProgPhases AspisRR.Public Request Publication Bytes State Unit WalletStore Seed (J57 → State) where
  sampler := fun _ _ _ _ st seed => .done (seed.simulatorTape, st)
  code := fun _ _ _ x v st _ =>
    .ask x.pubBytes fun a =>
      let s := {publicTemplate x with publicInput := x, history := st.history}
      let z := sim62 s st.nonces (publish serialize uploadKeys x) (fun _ => a) v
      let r := sim58 s st.nonces (fun _ => a) v
      let ns := r.2.elim st.nonces CallResult21.store
      .done ((simReply z.2, simPatches z.2), {(retainReads st z.1) with nonces := ns})

/-- Exactly the old simulator when the programming list is discarded. -/
theorem programmedSimulate_forget
    (publicTemplate : AspisRR.Public → CallInputs21 (ArithmeticColumns23 F) (PTOP.EarlyRows.Columns F 10)) :
    (programmedSimulate serialize uploadKeys publicTemplate).forget =
      ManySpend.simulate serialize uploadKeys publicTemplate := rfl

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (publicTemplate : AspisRR.Public → CallInputs21 (ArithmeticColumns23 F) (PTOP.EarlyRows.Columns F 10))
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)


/-- Exposure is a PUBLICATION function. Identifying it with verifier reads and
showing all installed replay addresses are exposed belongs to item 8. -/
def programmedProvider (exposed : Publication → List Bytes) :
    ProgProvider Unit AspisRR.Public (Witness F) Request Publication Bytes State Unit
      WalletStore WalletStore Seed PC50 (J57 → State) where
  base := provider pivot g base layout words tower ext terminal domain queryPoint foldPoint
    earlyGuard traceGuard guard4 allocateWeights allocateEvaluation serialize uploadKeys family policy
    familyTyped familyValid allocation publicTemplate initial simInitial cost charges
  simulateP := programmedSimulate serialize uploadKeys publicTemplate
  exposed := exposed

set_option hygiene false in
local notation "RP" => programmedProvider pivot g base layout words tower ext terminal domain queryPoint foldPoint
    earlyGuard traceGuard guard4 allocateWeights allocateEvaluation serialize uploadKeys family policy
    familyTyped familyValid allocation publicTemplate initial simInitial cost charges

theorem programmedProvider_coherent (exposed : Publication → List Bytes) : (RP exposed).Coherent :=
  (programmedSimulate_forget serialize uploadKeys publicTemplate).symm

end ManySpend.ProgrammedAspis
end
#print axioms ManySpend.ProgrammedAspis.programmedSimulate_forget
#print axioms ManySpend.ProgrammedAspis.programmedProvider_coherent
