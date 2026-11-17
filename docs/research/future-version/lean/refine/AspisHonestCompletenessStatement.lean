import Provenance
import AspisDigTransport
import AspisHonestPublic

/-! Completeness TARGET only. The event producer, refusal annotation and byte
output extension are named parameters, not implementations or assumptions of
acceptance. See COMPLETE-20261117.md for their exact outstanding obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Complete
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open PVSim.Round23.Provenance

/-- Canonical base-q encoding of QM31, q=(2^31-1)^4; not a 256-bit state. -/
abbrev Challenge := Fin ((2^31-1)^4)

/-- Additional data needed from the honest provider: one reached pole cut per
attempt, in order. Compilation is an opaque compilation identifier. -/
structure Attempt (Compilation : Type) where
  compilation : Compilation
  lambda : Challenge
  chi : Challenge

/-- The 1088 bound is per compilation and lambda, never a global chi set. -/
def RefusalBound {C : Type} (refusing : C → Challenge → Finset Challenge) : Prop :=
  ∀ c lambda, (refusing c lambda).card ≤ 1088

/-- Pole cut or retry exhaustion, including an absent attempt or an exceeded cap.
No acceptance test, parser success, or verifier equation defines this event.
An earlier refused attempt is retained even if a later attempt succeeds. -/
def Failure {C : Type} (refusing : C → Challenge → Finset Challenge)
    (attempts : List (Attempt C)) (reply : AspisRR.Reply) : Prop :=
  (∃ a ∈ attempts, a.chi ∈ refusing a.compilation a.lambda) ∨
  attempts = [] ∨ 8 < attempts.length ∨ (attempts.length = 8 ∧ reply = none)

/-- Named byte-output parameter: must depend only on public data and structured
events/coins, with no extra oracle calls or witness argument. -/
abbrev ByteOutput := AspisRR.Public → Bytes → List SEvent → AspisRR.Reply

/-- Result-blind application: the serializer cannot read r.result. -/
def output (byteOutput : ByteOutput) (pub : AspisRR.Public) (r : SRun) : AspisRR.Reply :=
  byteOutput pub r.coins r.events

/-- Structured honest causal provider, still requiring the privacy extension.
This type stores DATA only and contains no validity or acceptance field. -/
abbrev HonestEvents := AspisRR.Public → AspisRR.Witness → Bytes → Program Bytes State SRun

/-- The output function is applied to the actual structured oracle execution. -/
def Prove_h (honestEvents : HonestEvents) (byteOutput : ByteOutput)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) : AspisRR.Reply :=
  output byteOutput pub (eval H (honestEvents pub w coins)).2

/-- Minimal machine-readable output obligations; the full byte/event readback
and transcript domain specification is in the record. No verifier decision
occurs here. Erasure is result-blind because output is precisely the missing
extension of the event model. -/
def OutputProperties (honestEvents : HonestEvents) (byteOutput : ByteOutput) : Prop :=
  (∀ pub r s, r.erase = s.erase → output byteOutput pub r = output byteOutput pub s) ∧
  (∀ pub w coins H,
    let r := (eval H (honestEvents pub w coins)).2
    output byteOutput pub r = r.result ∧
    ∀ i, output byteOutput pub r = some i → i.statement = pub ∧
      ∃ p, AspisOneTx.parseSummed i.stored = some p)

/-- Provider coherence, separate from the completeness target: preserve coins,
actual oracle log, and the reached-attempt count. These do not assert honest
arithmetic or any verifier check. The lambda/chi/compilation attachment is an
additional specification in the record. -/
def ProviderProperties {C : Type} (honestEvents : HonestEvents)
    (audit : SRun → List (Attempt C)) : Prop :=
  ∀ pub w coins H,
    let executed := eval H (honestEvents pub w coins)
    let r := executed.2
    r.coins = coins ∧
    (PVSim.Round23.execute pub PVSim.Round23.Provenance.empty.history r.erase).log = executed.1 ∧
    (audit r).length = (PVSim.Round23.attempts r.erase.events).length

/-- ONE DELIVERABLE: a Prop, deliberately without a proof. Quantification is
pointwise over every total oracle and every tape outside the stated event.
The existential requires publication as well as acceptance, avoiding a vacuous
implication from a returned proof. No output property assumes ModelAccepts. -/
def Completeness {C : Type} (D : LiteralByteProtocol.Decoder)
    (honestEvents : HonestEvents) (byteOutput : ByteOutput)
    (audit : SRun → List (Attempt C))
    (refusing : C → Challenge → Finset Challenge) : Prop :=
  ∀ (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (pub : AspisRR.Public),
    pub.tag = 2 →
    SemanticPublicWire.parsePublic pub.pubBytes = some x →
    SpendRelation.Rspend x w →
    ∀ (H : Bytes → State) (coins : Bytes),
      let run := (eval H (honestEvents pub w coins)).2
      ¬ Failure refusing (audit run) run.result →
      ∃ input, Prove_h honestEvents byteOutput pub w coins H = some input ∧
        Transport.ModelAccepts D H input

/-- Failure-event teeth: an actual pole is excluded independently of reply. -/
theorem pole_violator {C : Type} (refusing : C → Challenge → Finset Challenge)
    (a : Attempt C) (hit : a.chi ∈ refusing a.compilation a.lambda)
    (reply : AspisRR.Reply) : Failure refusing [a] reply :=
  Or.inl ⟨a, List.mem_singleton_self a, hit⟩

/-- Failure-event teeth: eight attempts returning bottom exhaust the cap. -/
theorem cap_violator {C : Type} (refusing : C → Challenge → Finset Challenge)
    (a : Attempt C) : Failure refusing (List.replicate 8 a) none := by
  exact Or.inr (Or.inr (Or.inr ⟨List.length_replicate, rfl⟩))

/-- The allowed event has teeth in both directions: one off-pole attempt is
outside Failure, independently of its reply. -/
theorem off_pole_allowed {C : Type} (refusing : C → Challenge → Finset Challenge)
    (a : Attempt C) (miss : a.chi ∉ refusing a.compilation a.lambda)
    (reply : AspisRR.Reply) : ¬ Failure refusing [a] reply := by
  simp only [Failure, List.mem_singleton, exists_eq_left, List.cons_ne_nil,
    List.length_singleton, Nat.reduceLT, Nat.reduceEqDiff, false_and, or_false]
  exact miss

/-- Explicit bounded refusal set and violator, with no pole-membership premise. -/
theorem explicit_failure :
    RefusalBound (fun (_ : Unit) (_ : Challenge) => ({0} : Finset Challenge)) ∧
    Failure (fun (_ : Unit) (_ : Challenge) => ({0} : Finset Challenge))
      [⟨(),0,0⟩] none := by
  constructor
  · intro c lambda
    simp only [Finset.card_singleton]
    omega
  · exact pole_violator _ ⟨(),0,0⟩ (Finset.mem_singleton_self 0) none

/-- Explicit allowed audit. This is event-predicate satisfiability, not an
assertion that this synthetic audit is the honest provider's recorded run. -/
theorem explicit_allowed :
    ¬ Failure (fun (_ : Unit) (_ : Challenge) => (∅ : Finset Challenge))
      [⟨(),0,0⟩] none :=
  off_pole_allowed _ ⟨(),0,0⟩ (Finset.notMem_empty 0) none

/-- The public/relation premises have an explicit inhabitant on X20. This
is not yet an inhabitant of the missing honest-event/output premises. -/
theorem relation_inhabited :
    SemanticPublicWire.parsePublic (HonestPublic.protocolPublic HonestSpend.explicitData).pubBytes =
      some (HonestSpend.statement HonestSpend.explicitData) ∧
    SpendRelation.Rspend (HonestSpend.statement HonestSpend.explicitData)
      (HonestSpend.witness HonestSpend.explicitData) :=
  HonestPublic.honest_public_spend HonestSpend.explicitData

#print Completeness
#print axioms Completeness
#print axioms pole_violator
#print axioms cap_violator
#print axioms off_pole_allowed
#print axioms explicit_failure
#print axioms explicit_allowed
#print axioms relation_inhabited
end AspisRefine.Complete
end
