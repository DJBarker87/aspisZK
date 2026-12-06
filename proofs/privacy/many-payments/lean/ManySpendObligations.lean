import ManySpendInstance
import ManySpendContextual
import ManySpendExistingFinal62
import ManySpendExistingDistinct62
import ManySpendExistingNative65
import ManySpendExistingSelfCheck

set_option autoImplicit false
noncomputable section
namespace ManySpend.Obligations
open HonestCall ManySpend
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PVSim.Prelude
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate62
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
  (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (publicTemplate : AspisRR.Public → CallInputs21 (ArithmeticColumns23 F) (PTOP.EarlyRows.Columns F 10))
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "P" => provider pivot g base layout words tower ext terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
  allocateWeights allocateEvaluation serialize uploadKeys family policy familyTyped familyValid allocation publicTemplate initial simInitial cost charges

variable (environment : HonestCall.Environment AspisRR.Public (Witness F) Publication Bytes State Unit Seed)
  (law : HonestCall.Law (HonestCall.Draw Unit Bytes State Seed))

noncomputable def OneCallObligation (loss : Request → Nat → ℚ) : Prop :=
  HonestCall.OneCallObligation P environment () law loss

def ProviderReadEnvelope : Prop := HonestCall.ProviderReadEnvelope P environment ()

def ReachedChargeBound (loss : Request → Nat → ℚ) (bound : Budget → ℚ) : Prop :=
  HonestCall.ReachedChargeBound P environment () law loss bound

noncomputable def ReuseBound (shared cross : Budget → ℚ) : Prop :=
  HonestCall.ReuseBound P environment () law shared cross

def PublicationAligned : Prop := HonestCall.PublicationAligned P

noncomputable def ContextualOneSpend (loss : Request → Nat → ℚ) : Prop :=
  ManySpend.Contextual.ContextualOneSpend P environment () law loss

def SpliceJoin : Prop := ManySpend.Contextual.SpliceJoin P environment ()

noncomputable def ContextualReduction (loss : Request → Nat → ℚ) : Prop :=
  ManySpend.Contextual.ContextualImpliesOneCall P environment () law loss

/-- All five provider implication fields are named separately; the three
nontrivial family/environment premises remain explicit arguments above. -/
def AllowedWellFormed : Prop := ∀ secret c r, (P).allowed c r → (P).wellFormed ((P).publicOf secret c r)
def AllowedWitness : Prop := ∀ secret c r, (P).allowed c r → (P).relation ((P).publicOf secret c r) ((P).witnessFor secret c r)
def AllowedFromFamily : Prop := ∀ secret c r, (P).allowed c r → (P).fixedFamily secret ((P).witnessFor secret c r)
def AllowedWitnessValid : Prop := ∀ secret c r, (P).allowed c r → (P).witnessValid ((P).publicOf secret c r) ((P).witnessFor secret c r)
def AllowedAllocationTotal : Prop := ∀ c r, (P).allowed c r → (P).allocationTotal c r

theorem allowedWellFormed : ∀ secret c r, (P).allowed c r → (P).wellFormed ((P).publicOf secret c r) := (P).allowedWellFormed
theorem allowedWitness : ∀ secret c r, (P).allowed c r → (P).relation ((P).publicOf secret c r) ((P).witnessFor secret c r) := (P).allowedWitness
theorem allowedFromFamily : ∀ secret c r, (P).allowed c r → (P).fixedFamily secret ((P).witnessFor secret c r) := (P).witnessFromFamily
theorem allowedWitnessValid : ∀ secret c r, (P).allowed c r → (P).witnessValid ((P).publicOf secret c r) ((P).witnessFor secret c r) := (P).witnessValid_added
theorem allowedAllocationTotal : ∀ c r, (P).allowed c r → (P).allocationTotal c r := (P).allocation_total_added

/-- Full tuples, not unique draws. Code coins are not substituted for sampler
coins: this adapter uses samplerCoins.privateCoins, and ignores codeCoins. -/
noncomputable def RealOrdinalProduct (marginal : Nat → Law PC50) : Prop :=
  OrdinalProductLaw law (fun d i => (d.samplerCoins i).privateCoins) marginal

noncomputable def SimulatorOrdinalProduct (marginal : Nat → Law (J57 → State)) : Prop :=
  OrdinalProductLaw law (fun d i => (d.simSamplerCoins i).simulatorTape) marginal

noncomputable def CoordinatePointMass (bound : CoinCoord50 → Nat → ℚ) : Prop :=
  ∀ cn, OrdinalPointMassBound law (fun d i => (d.samplerCoins i).privateCoins cn) (bound cn)

/-- One-call key law includes correlations WITHIN the eight attempts. Its
entropy parameter is an ordinal function; no numeric entropy is asserted. -/
noncomputable def WithinCallKeys (marginal : Nat → Law PC50)
    (isKey : CoinCoord50 → Prop) (entropy : Nat → Nat)
    (nu : Nat → CoinCoord50 → State → ℚ) : Prop :=
  ∀ i, PTOP.AspisPrivacyCertificate55fP.KeysProduct55 (_root_.Equiv.refl PC50) isKey
    (fun pc => (marginal i).mass (fun c => c = pc)) (entropy i) (nu i)

/-- Independence only across ordinals does not justify conditioning at a reached
prefix. The original joint draw, prefix, selected request and both stores stay
inside this event; a marginal key-generation lemma is insufficient. -/
noncomputable def ReachedOrdinalFreshness (marginal : Nat → Law (PC50 × (J57 → State))) : Prop :=
  ∀ C earlier k (prefixEvent : _ → Prop) (coinEvent : PC50 × (J57 → State) → Prop),
    let front := ManySpend.Contextual.frontOf P environment () C earlier k
    law.mass (fun d => prefixEvent (front d) ∧
      coinEvent ((d.samplerCoins k).privateCoins, (d.simSamplerCoins k).simulatorTape)) =
    law.mass (fun d => prefixEvent (front d)) * (marginal k).mass coinEvent

noncomputable def OrdinalKeyReuse (isKey : CoinCoord50 → Prop) (bound : Budget → ℚ) : Prop :=
  ∀ b, law.mass (fun d => ∃ i j, i < j ∧ j < b.calls ∧ ∃ a b,
    isKey a ∧ isKey b ∧ (d.samplerCoins i).privateCoins a = (d.samplerCoins j).privateCoins b) ≤ bound b

/-- Public-template joint law, including retained fake reads and reservations.
This is a necessary candidate transport to the CURRENT wrapper, not a theorem
about sim62 being public-input-only by its type. Every family member, prior
history, nonce store, query-answer function and simulator tape law is visible.
Equality here is a strong zero-loss transport; a charged variant may replace it
only with its extra loss entered explicitly in ContextualOneSpend. -/
noncomputable def PublicTemplateLaw
    (simLaw : Law (J57 → State)) : Prop :=
  ∀ r (st : WalletStore) (H : Bytes → State)
    (test : List (Bytes × State) × Option Publication × PVSim.Prelude.Store → Prop),
    Allowed policy r →
    let native := input pivot g base layout words tower ext terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
      allocateWeights allocateEvaluation (family r.note) r.publicInput st.history
    let publicInputTemplate := {publicTemplate r.publicInput with publicInput := r.publicInput, history := st.history}
    simLaw.mass (fun v =>
      let z := sim62 native st.nonces (publish serialize uploadKeys r.publicInput) H v
      let s := sim58 native st.nonces H v
      test (z.1,simReply z.2,s.2.elim st.nonces CallResult21.store)) =
    simLaw.mass (fun v =>
      let z := sim62 publicInputTemplate st.nonces (publish serialize uploadKeys r.publicInput) H v
      let s := sim58 publicInputTemplate st.nonces H v
      test (z.1,simReply z.2,s.2.elim st.nonces CallResult21.store))

/-- The nonce coordinate is the wallet's per-attempt PUBLIC KEY. The caller
of this statement must bind walletPublicKey to the actual key-generation path;
no field element is silently treated as a uniform secret nonce. -/
def NoncePublicKeyRefinement
    (walletPublicKey : HonestCall.Draw Unit Bytes State Seed → Nat → Fin 8 → State) : Prop :=
  ∀ d i a, (d.samplerCoins i).privateCoins (a,.nonce) = walletPublicKey d i a

/-- A whole native-code receipt transport, including all refused attempts,
ordered reads, final reservation store and history. This is structural work,
separate from both the one-spend inequality and SpliceJoin. -/
def NativeOperationalJoin : Prop :=
  ∀ i r x w pc st seed (H : Bytes → State),
    let s := input pivot g base layout words tower ext terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
      allocateWeights allocateEvaluation w x st.history
    let z := AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 (withCoins50 s pc) st.nonces)
    let run := (HonestCall.lift (Public := AspisRR.Public) (Request := Request) (Publication := Publication)
      (Ctx := Unit) (.code i)
      (ManySpend.code pivot g base layout words tower ext terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
        allocateWeights allocateEvaluation serialize uploadKeys i () r x w pc st seed)).run H
    run.1 = (realReply serialize uploadKeys x z.2, {(retainReads st z.1) with nonces := z.2.store}) ∧
      run.2 = z.1.map (fun qa => HonestCall.Entry.read (.code i) qa.1 qa.2)

/-- Nonvacuity is not supplied by conditional Provider construction. -/
def AcceptingSatisfier : Prop :=
  ∃ d r, ∃ H : Bytes → State, ∃ pub st ss,
    ((checkedCall P .real d 0 () r initial simInitial).run H).1 = (some pub,st,ss)

/-- Requested end theorem, with ALL composition hypotheses exposed. These
are model statements; they do not attach the model to deployed proof bytes. -/
noncomputable def ManySpendTarget (baseLoss shared cross : Budget → ℚ) : Prop :=
  ∀ b, ManyCallPrivacy P environment () law b (composedTerms baseLoss shared cross)

/-- Generic theorem already available; its concrete one-call, adaptive-charge
and reuse premises remain owed. ReadEnvelope is a separate operational duty. -/
theorem manySpend_of_obligations (loss : Request → Nat → ℚ)
    (one : HonestCall.OneCallObligation P environment () law loss)
    (baseLoss shared cross : Budget → ℚ)
    (charge : HonestCall.ReachedChargeBound P environment () law loss baseLoss)
    (reuse : HonestCall.ReuseBound P environment () law shared cross) (b : Budget) :
    ManyCallPrivacy P environment () law b (composedTerms baseLoss shared cross) :=
  manyCallPrivacy_of_oneCall P environment () law loss one baseLoss shared cross charge reuse b

#print axioms OneCallObligation
#print axioms ProviderReadEnvelope
#print axioms PublicationAligned
#print axioms ReachedOrdinalFreshness
#print axioms manySpend_of_obligations
#print axioms allowedWitness
end ManySpend.Obligations
end
