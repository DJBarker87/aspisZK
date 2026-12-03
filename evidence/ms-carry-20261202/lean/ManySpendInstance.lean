import HonestCallComposition
import AspisPrivacyCertificate63_65r
import ComposeCheckZeroWitnessFinal
import SatEpsInstance

/-! Operational adapter and explicit input conditions. No security bound.
A fixed family is a parameter, so Secrets=Unit specializes the shared law to
that family. No second prover is implemented: code calls I52's unchanged native
honestCallGuarded21. The coin installation/code boundary is withCoins50;
all rejection sampling and all eight native attempts stay inside code. -/
set_option autoImplicit false
noncomputable section
namespace ManySpend
open HonestCall
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PVSim.Prelude
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P
open PTOP.ComposeArithmetic23P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate62

structure Request where
  note : Nat
  publicInput : AspisRR.Public

/-- Data, not a package of assumed theorems. -/
structure Witness (F : Type) where
  pre : PTOP.EarlyRows.Columns F 10
  index : Nat
  variant : R0P.Variant
  data : Nat → AttemptData

/-- Nonce reservations and chronological history survive calls, including bottom. -/
structure WalletStore where
  nonces : PVSim.Prelude.Store
  history : AspisRR.History

structure Publication where
  statement : AspisRR.Public
  proofBytes : Bytes
  uploadKeys : List Bytes

structure Seed where
  privateCoins : PC50
  simulatorTape : J57 → State

abbrev NativeProgram := AspisV8R19.MemoizedProgramLaw.Program

def convert {R : Type} : NativeProgram Bytes State R → HonestCall.Program Bytes State R
  | .done r => .done r
  | .ask q next => .ask q (fun a => convert (next a))

def observeRead (q : Bytes) (a : State) (st : WalletStore) : WalletStore :=
  {st with history := ⟨AspisV8PairedCommitment.put st.history.table q a,
    st.history.log ++ [(q,a)], st.history.replies⟩}

def retainReads (st : WalletStore) (rs : List (Bytes × State)) : WalletStore :=
  rs.foldl (fun s z => observeRead z.1 z.2 s) st

def sampler (_ : Nat) (_ : Unit) (_ : Request) (_ : AspisRR.Public)
    (st : WalletStore) (seed : Seed) : HonestCall.Program Bytes State (PC50 × WalletStore) :=
  .done (seed.privateCoins, st)

section Model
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

/-- Historical unrestricted predicate, retained for the pinned-payment regression. -/
def WitnessValidUnrestricted (_ : AspisRR.Public) (w : Witness F) : Prop :=
  PTOP.ComposeCheckZero.witnessValid_added pivot g base layout words tower
    w.pre w.index w.variant terminal

/-- The clear-restricted witness condition of the published one-payment headline.
The other five fields are unchanged; pole attempts are covered by its explicit
self-check error term. The provider's witnessValid_added field uses this predicate. -/
def WitnessValid (_ : AspisRR.Public) (w : Witness F) : Prop :=
  PTOP.ComposeCheckZero.witnessValidClear_added pivot g base layout words tower
    w.pre w.index w.variant terminal

def Relation (x : AspisRR.Public) (w : Witness F) : Prop :=
  sourcePublicCheck x = true ∧ w.pre ∈ PTOP.TypedSpecPivot.typedColumns base ∧
    WitnessValid pivot g base layout words tower terminal x w

/-- Existing instance constructor; no arithmetic callback is transcribed here. -/
def input (w : Witness F) (x : AspisRR.Public) (h : AspisRR.History) :=
  PTOP.ComposeFinal52P.I52 pivot g base layout words tower ext w.pre w.index w.variant terminal
    w.data x h domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation

variable (serialize : PVSim.Causal.Serializer8)
  (uploadKeys : AspisRR.Public → PVSim.Causal.Publication → List Bytes)

def publish (x : AspisRR.Public) (p : PVSim.Causal.Publication) : Publication :=
  ⟨x, serialize p, uploadKeys x p⟩

def realReply (x : AspisRR.Public) (r : CallResult21) : Option Publication :=
  match r.outcome with
  | .published _ p => some (publish serialize uploadKeys x p)
  | _ => none

/-- Index, terminal tags and decoder replay are private model bookkeeping. -/
def simReply : Option (PTOP.ComposeTerminal31P.Observation31 (Publication × List (Bytes × State))) → Option Publication
  | some (.inr (some (_, p))) => some p.1
  | _ => none

def code (_ : Nat) (_ : Unit) (_ : Request) (x : AspisRR.Public)
    (w : Witness F) (pc : PC50) (st : WalletStore) (_ : Seed) :
    HonestCall.Program Bytes State (Option Publication × WalletStore) :=
  (convert (PVSim.Causal.record
    (honestCallGuarded21 (withCoins50
      (input pivot g base layout words tower ext terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
        allocateWeights allocateEvaluation w x st.history) pc) st.nonces))).bind fun z =>
    .done (realReply serialize uploadKeys x z.2,
      {(retainReads st z.1) with nonces := z.2.store})

/-- Public-template wrapper around the EXISTING sim62, not a new simulator.
The template has public inputs only. Its agreement with the public call law and
with the witness-indexed sim62 is OWED. No such agreement is a Provider field.
Only the public statement oracle address is read from the common table; private
simulator answers use its tape. Their later-table consistency is contextual work.
The matching sim58 run retains the native nonce store dropped by emit62. -/
def simulate
    (publicTemplate : AspisRR.Public → CallInputs21 (ArithmeticColumns23 F) (PTOP.EarlyRows.Columns F 10)) :
    HonestCall.Phases AspisRR.Public Request Publication Bytes State Unit WalletStore Seed (J57 → State) where
  sampler := fun _ _ _ _ st seed => .done (seed.simulatorTape, st)
  code := fun _ _ _ x v st _ =>
    .ask x.pubBytes fun a =>
      let s := {publicTemplate x with publicInput := x, history := st.history}
      let z := sim62 s st.nonces (publish serialize uploadKeys x) (fun _ => a) v
      let r := sim58 s st.nonces (fun _ => a) v
      let ns := r.2.elim st.nonces CallResult21.store
      .done (simReply z.2, {(retainReads st z.1) with nonces := ns})

def Allowed (policy : Request → Prop) (r : Request) : Prop :=
  sourcePublicCheck r.publicInput = true ∧ policy r

/-- Every mathematical input assumption is an explicit argument. No assumption
is stored in Witness, WalletStore, Seed or Request. An accepting satisfier and
source-to-semantic-family refinement are still owed. -/
def provider (family : Nat → Witness F) (policy : Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (publicTemplate : AspisRR.Public → CallInputs21 (ArithmeticColumns23 F) (PTOP.EarlyRows.Columns F 10))
    (initial : WalletStore) (simInitial : WalletStore)
    (cost : Request → CallCost) (charges : Request → CallCharges) :
    HonestCall.Provider Unit AspisRR.Public (Witness F) Request Publication Bytes State Unit WalletStore WalletStore Seed PC50 (J57 → State) where
  publicOf := fun _ _ r => r.publicInput
  allowed := fun _ r => Allowed policy r
  allowedDecidable := fun _ _ => Classical.propDecidable _
  wellFormed := fun x => sourcePublicCheck x = true
  relation := Relation pivot g base layout words tower terminal
  relationDecidable := fun _ _ => Classical.propDecidable _
  fixedFamily := fun _ w => ∃ n, family n = w
  witnessFor := fun _ _ r => family r.note
  witnessFromFamily := fun _ _ r _ => ⟨r.note, rfl⟩
  allowedWellFormed := fun _ _ _ h => h.1
  allowedWitness := fun _ _ r h => ⟨h.1, familyTyped r h, familyValid r h⟩
  witnessValid := WitnessValid pivot g base layout words tower terminal
  allocationTotal := fun _ _ => PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation
  witnessValid_added := fun _ _ r h => familyValid r h
  allocation_total_added := fun _ r h => allocation r h
  observeRead := observeRead
  simObserveRead := observeRead
  initial := initial
  simInitial := simInitial
  sampler := sampler
  code := code pivot g base layout words tower ext terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
    allocateWeights allocateEvaluation serialize uploadKeys
  simulate := simulate serialize uploadKeys publicTemplate
  publicationStatement := Publication.statement
  cost := cost
  charges := charges

end Model

/-- Model erasure respects the required publication, independently of attempt. -/
theorem publication_forgets_attempt (serialize : PVSim.Causal.Serializer8)
    (keys : AspisRR.Public → PVSim.Causal.Publication → List Bytes)
    (x : AspisRR.Public) (p : PVSim.Causal.Publication) (i j : Nat)
    (st : PVSim.Prelude.Store) (attempts : List AttemptReceipt21) :
    realReply serialize keys x ⟨st,.published i p,attempts⟩ =
      realReply serialize keys x ⟨st,.published j p,attempts⟩ := rfl

#print axioms provider
#print axioms publication_forgets_attempt
end ManySpend
end
