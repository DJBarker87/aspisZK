import HonestCallProgrammed
import Mathlib.Data.Nat.Choose.Basic

/-! Statement design only. No theorem, axiom or proof is introduced here.
See RR-REAL-STATEMENT.md for the scope, counterexamples and unproved instance
obligations. In particular, the round-340 coefficients below are a TARGET for
porting, not an application of its EMPTY-fixture theorem. -/
set_option autoImplicit false
namespace AspisRR.RealStatement
open HonestCall HonestCall.Rev2

/-- Statement identity is the ENTIRE parsed semantic object. Parsing failure
never denotes a nullifier. Inactive/padding nullifier slots must be omitted. -/
structure PublicParser (Public Statement Nullifier : Type) where
  parse : Public → Option Statement
  nullifiers : Statement → List Nullifier

/-- Pending adapter, not a landed v2 codec. The Statement type must include
all v2 fields, including fee, fee payout, delivery digest and anchor sequence.
No old codec is imported and no implementation of this structure is supplied. -/
structure RelayerV2Pending (Public Statement Nullifier : Type) where
  parser : PublicParser Public Statement Nullifier
  semanticBytes : Nat
  paddedBytes : Nat
  lengths : semanticBytes = 1596 ∧ paddedBytes = 1600
  fee : Statement → Nat
  feePayout : Statement → List UInt8
  deliveryDigest : Statement → List UInt8
  anchorSequence : Statement → Nat

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}

abbrev RunLog := Log (Public := Public) (Request := Request) (Publication := Publication)
  (Q := Q) (A := A) (Ctx := Ctx)

variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)

def shares (s u : Statement) : Prop :=
  ∃ nf, nf ∈ V.nullifiers s ∧ nf ∈ V.nullifiers u

/-- ALL checked requests in the complete campaign, including bottom, withheld,
repeated-note and later calls. No distinct-nullifier premise. -/
def honestBook (log : RunLog (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : List Statement :=
  (honestStatements log).filterMap V.parse

/-- Use the actual successful reply's statement; bottom excludes nothing. -/
def ownBook (log : RunLog (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : List Statement :=
  log.filterMap fun
    | .event (.ownReply _ (some pub)) => V.parse (P.publicationStatement pub)
    | _ => none

def freshAt (log : RunLog (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) (pos : Nat) (s : Statement) : Prop :=
  s ∉ honestBook V log ∧ s ∉ ownBook P V (log.take pos)

/-- The weak redirect event: acceptance, NEW semantic statement, nullifier
contact. Extraction failure is deliberately NOT a conjunct. -/
def Redirect (log : RunLog (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ pos j pub s,
    log[pos]? = some (.event (.submitted j pub true)) ∧
    V.parse (P.publicationStatement pub) = some s ∧ freshAt P V log pos s ∧
    ∃ u ∈ honestBook V log, shares V s u

/-- Independent extraction-failure event: no nullifier-contact requirement. -/
def FreshExtractionFailure
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (log : RunLog (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ pos j pub s,
    log[pos]? = some (.event (.submitted j pub true)) ∧
    V.parse (P.publicationStatement pub) = some s ∧ freshAt P V log pos s ∧
    ¬ ∃ w, extract (oracleTable (log.take (pos+1))) pub = some w ∧
      P.relation (P.publicationStatement pub) w

/-- A witness-exposure event, stronger than successful redirection: the verdict
may be FALSE. Its bound must be derived from wallet key/commitment/nullifier
hardness under simulated proofs, not postulated from the redirect conclusion.
The extractor receives only table pairs and the candidate publication. -/
def WitnessExposure
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (log : RunLog (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ pos j pub ok s w,
    log[pos]? = some (.event (.submitted j pub ok)) ∧
    V.parse (P.publicationStatement pub) = some s ∧ freshAt P V log pos s ∧
    (∃ u ∈ honestBook V log, shares V s u) ∧
    extract (oracleTable (log.take (pos+1))) pub = some w ∧
    P.relation (P.publicationStatement pub) w

/-- Owner work: own-prover and requester reads are Q_H; each attempted honest
call, failed or withheld included, and each submission costs one more unit. -/
def work (b : Budget) : Nat := b.work + b.submissions + b.calls

def chargedReads (b : Budget) (extraReads : Nat) : Nat :=
  b.work + 786507*b.calls + 1111*(b.submissions+1) + extraReads

def residualCharge (b : Budget) (extraReads : Nat) : ℚ :=
  let q : ℚ := chargedReads b extraReads
  let c : ℚ := (Nat.choose 264 22 : ℚ) / (Nat.choose 262144 22 : ℚ)
  q*c + 6*q^2/(2:ℚ)^256 + 6*q^2/(2:ℚ)^256 +
    (b.calls:ℚ)*262145*q/(2:ℚ)^256 +
    (Nat.choose b.calls 2:ℚ)/(2:ℚ)^256 + (Nat.choose b.calls 2:ℚ)/(2:ℚ)^256

/-- Every quantity is an exposed parameter. In particular zero extra work or
zero simulation/programming/hardness loss is NOT asserted. -/
structure Losses where
  delta : ℚ
  extraReads : Budget → Nat
  simulation : Budget → ℚ
  programming : Budget → ℚ
  witness : Budget → ℚ

def Losses.admissible (eps : Losses) : Prop :=
  0 ≤ eps.delta ∧ eps.delta < 1 ∧
  ∀ b, 0 ≤ eps.simulation b ∧ 0 ≤ eps.programming b ∧ 0 ≤ eps.witness b

def Losses.pole (eps : Losses) (b : Budget) : ℚ :=
  (1 / (1-eps.delta))^(8*b.calls)

def Losses.bound (eps : Losses) (b : Budget) : ℚ :=
  eps.pole b * (residualCharge b (eps.extraReads b) +
    eps.simulation b + eps.programming b + eps.witness b)

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
variable (law : Law (Draw Secrets Q A Seed))

def realLog (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :=
  (execution RP.base E .real ctx C d).2

def simLog (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :=
  entries (pexecution RP E .simulated ctx C d).journal

/-- Augment the visible history by the honest reference book, including hidden
or withheld requests. This is for analysis only; Campaign does NOT receive it.
Ordinary visible-output privacy does not imply privacy for this augmentation. -/
def referenceView (log : RunLog (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) :=
  (honestStatements log, visible log)

/-- Uniform in tests and adaptive campaigns. It is intentionally a stronger,
explicit obligation than ordinary many-call privacy of the output bit. -/
noncomputable def AugmentedTransport (b : Budget) (eps : Losses) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C →
    ∀ test : List Public × List (Seen Public Request Publication Q A Ctx) → Prop,
    law.mass (fun d => test (referenceView (realLog RP E ctx C d))) ≤
      eps.pole b * (law.mass (fun d => test (referenceView (simLog RP E ctx C d))) +
        eps.simulation b + eps.programming b)

/-- The new soundness port, NOT Round340's fixture theorem. Real-budget to
simulated/hybrid-work transport is part of this obligation. -/
noncomputable def SimulatedExtractionBound (b : Budget) (eps : Losses)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C →
    law.mass (fun d => FreshExtractionFailure RP.base V extract (simLog RP E ctx C d)) ≤
      residualCharge b (eps.extraReads b)

noncomputable def SimulatedWitnessBound (b : Budget) (eps : Losses)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C →
    law.mass (fun d => WitnessExposure RP.base V extract (simLog RP E ctx C d)) ≤ eps.witness b

/-- Provider obligation, quantified over ALL schedules, not a campaign premise. -/
def ProgrammedReadEnvelope : Prop :=
  ∀ mode C d, ReadEnvelope RP.base
    (entries (pscheduledExecution RP E mode ctx C d).journal)

/-- Nonempty-payment shape on permitted requests. Source retry/broadcast and
wallet-law conformance are additional implementation gates, described in the
record; the shared interface does not yet represent attempt-level statements. -/
def PaymentShape : Prop :=
  ∀ secret c r, RP.base.allowed c r →
    ∃ s, V.parse (RP.base.publicOf secret c r) = some s ∧ V.nullifiers s ≠ []

/-- Desired model theorem, with the campaign FIXED OUTSIDE the mass. Random
family secrets are d.family; neither the campaign nor ctx is a function of d. -/
noncomputable def RRRealTarget (b : Budget) (eps : Losses) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C →
    law.mass (fun d => Redirect RP.base V (realLog RP E ctx C d)) ≤ eps.bound b

/-- Complete sufficient-premise statement to prove later. All obligations are
visible. Only CampaignBudget constrains the adversary. The other premises are
provider/law/cryptographic obligations to discharge for a fixed implementation;
none has been discharged by this file. No arbitrary 'secure' predicate is used. -/
noncomputable def RRRealStatement (b : Budget) (eps : Losses)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) : Prop :=
  eps.admissible →
  PublicationAligned RP.base →
  ProgrammedReadEnvelope RP E ctx →
  PaymentShape V RP →
  AugmentedTransport RP E ctx law b eps →
  SimulatedExtractionBound V RP E ctx law b eps extract →
  SimulatedWitnessBound V RP E ctx law b eps extract →
  RRRealTarget V RP E ctx law b eps

/-- Named future v2 specialization. Still requires the future parser/provider,
not an executable v2 instance or a proof about v2. -/
noncomputable def RRRealRelayerV2Target (v2 : RelayerV2Pending Public Statement Nullifier)
    (b : Budget) (eps : Losses) : Prop :=
  RRRealTarget v2.parser RP E ctx law b eps

#print axioms Redirect
#print axioms RRRealTarget
#print axioms RRRealStatement
#print axioms RRRealRelayerV2Target
end AspisRR.RealStatement
