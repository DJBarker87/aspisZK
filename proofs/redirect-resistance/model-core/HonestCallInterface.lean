import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.List.Basic

/-! Shared DRAFT: definitions and statement shapes only. No security result.
The provider is fixed first; retained family secrets are drawn by the coin law.
The campaign is fixed outside the probability mass, independently of that draw.
The diagnostic log is semantic data, NOT an extra observation given to the caller.
Only the continuations of Campaign specify what the other party learns. -/
set_option autoImplicit false
namespace HonestCall

inductive Program (Q A R : Type) where
  | done : R → Program Q A R
  | ask : Q → (A → Program Q A R) → Program Q A R

def Program.bind {Q A R S : Type} : Program Q A R → (R → Program Q A S) → Program Q A S
  | .done r, f => f r
  | .ask q next, f => .ask q (fun a => (next a).bind f)

inductive Phase where | sampler | code
  deriving DecidableEq

inductive Origin where
  | requester
  | sampler (ordinal : Nat)
  | code (ordinal : Nat)
  | simulator (ordinal : Nat) (phase : Phase)
  | ownProver (ordinal : Nat)
  | verifier (submission : Nat)
  deriving DecidableEq

abbrev Reply (Publication : Type) := Option Publication

/-- A request may contain a family index, anchor, lane snapshot, destination and
amount. Their concrete representation and public policy are lane parameters. -/
structure Phases (Public Request Publication Q A Ctx Store Seed Sample : Type) where
  sampler : Nat → Ctx → Request → Public → Store → Seed → Program Q A (Sample × Store)
  code : Nat → Ctx → Request → Public → Sample → Store → Seed →
    Program Q A (Reply Publication × Store)

structure CallCost where
  samplerReads : Nat
  codeReads : Nat

/-- Named losses per request, distinct from physical read envelopes and from
the owner's one-unit call work metric. Values are data, never claimed bounds.
A lane must prove the connection to its campaign-level named terms. -/
structure CallCharges where
  extraction : ℚ
  beforeRead : ℚ
  afterRead : ℚ
  retryPole : ℚ
  selfCheck : ℚ
  keys : ℚ
  replayReads : Nat

/-- Store and SimStore are deliberately distinct: the simulator has no retained
note/witness input. Each mode has its own persistent store and per-ordinal coins.
Retry counts and local errors belong inside Sample/Store, never in Reply. -/
structure Provider (Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type) where
  publicOf : Secrets → Ctx → Request → Public
  allowed : Ctx → Request → Prop
  allowedDecidable : ∀ c r, Decidable (allowed c r)
  wellFormed : Public → Prop
  relation : Public → Witness → Prop
  relationDecidable : ∀ x w, Decidable (relation x w)
  fixedFamily : Secrets → Witness → Prop
  witnessFor : Secrets → Ctx → Request → Witness
  witnessFromFamily : ∀ secret c r, allowed c r → fixedFamily secret (witnessFor secret c r)
  allowedWellFormed : ∀ secret c r, allowed c r → wellFormed (publicOf secret c r)
  allowedWitness : ∀ secret c r, allowed c r → relation (publicOf secret c r) (witnessFor secret c r)
  witnessValid : Public → Witness → Prop
  allocationTotal : Ctx → Request → Prop
  witnessValid_added : ∀ secret c r, allowed c r → witnessValid (publicOf secret c r) (witnessFor secret c r)
  allocation_total_added : ∀ c r, allowed c r → allocationTotal c r
  /-- Update a persistent history carrier on reads outside provider phases. The
  phases themselves retain their own reads in Store; neither hook is public. -/
  observeRead : Q → A → Store → Store
  simObserveRead : Q → A → SimStore → SimStore
  initial : Store
  simInitial : SimStore
  sampler : Nat → Ctx → Request → Public → Store → Seed → Program Q A (Sample × Store)
  code : Nat → Ctx → Request → Public → Witness → Sample → Store → Seed →
    Program Q A (Reply Publication × Store)
  simulate : Phases Public Request Publication Q A Ctx SimStore Seed SimSample
  publicationStatement : Publication → Public
  /-- An upper envelope, not an assertion that the realized count is public or
  a function of the refusal class. Counts also depend on state, coins and answers. -/
  cost : Request → CallCost
  charges : Request → CallCharges

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
abbrev ProviderT := Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample

def Provider.honest (P : ProviderT (Secrets := Secrets) (Public := Public) (Witness := Witness) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store)
    (SimStore := SimStore) (Seed := Seed) (Sample := Sample) (SimSample := SimSample)) (secret : Secrets) :
    Phases Public Request Publication Q A Ctx Store Seed Sample :=
  ⟨P.sampler, fun i c r x s st seed => P.code i c r x (P.witnessFor secret c r) s st seed⟩

inductive Event (Public Request Publication Ctx : Type) where
  | request (ordinal : Nat) (request : Request) (statement : Public)
  | checked (ordinal : Nat) (statement : Public) (allowed : Bool)
  | samplerStarts (ordinal : Nat)
  | codeStarts (ordinal : Nat)
  | replyReturned (ordinal : Nat) (reply : Reply Publication) (delivered : Bool)
  | ownReply (statement : Public) (reply : Reply Publication)
  | submitted (ordinal : Nat) (publication : Publication) (verdict : Bool)
  | contextChanged (context : Ctx)

inductive Entry (Public Request Publication Q A Ctx : Type) where
  | read (origin : Origin) (query : Q) (answer : A)
  | event (event : Event Public Request Publication Ctx)

inductive Trace (Public Request Publication Q A Ctx R : Type) where
  | done : R → Trace Public Request Publication Q A Ctx R
  | read : Origin → Q → (A → Trace Public Request Publication Q A Ctx R) →
    Trace Public Request Publication Q A Ctx R
  | mark : Event Public Request Publication Ctx → Trace Public Request Publication Q A Ctx R →
    Trace Public Request Publication Q A Ctx R

def Trace.bind {R S : Type} : Trace Public Request Publication Q A Ctx R →
    (R → Trace Public Request Publication Q A Ctx S) → Trace Public Request Publication Q A Ctx S
  | .done r, f => f r
  | .read o q next, f => .read o q (fun a => (next a).bind f)
  | .mark e next, f => .mark e (next.bind f)

def lift {R : Type} (origin : Origin) : Program Q A R → Trace Public Request Publication Q A Ctx R
  | .done r => .done r
  | .ask q next => .read origin q (fun a => lift origin (next a))

def Trace.run {R : Type} (H : Q → A) : Trace Public Request Publication Q A Ctx R →
    R × List (Entry Public Request Publication Q A Ctx)
  | .done r => (r, [])
  | .read o q next => let z := (next (H q)).run H; (z.1, .read o q (H q) :: z.2)
  | .mark e next => let z := next.run H; (z.1, .event e :: z.2)

/-- Exact diagnostic prefix before entry position i, including completed marks.
Observers/extractors below receive this execution's own prefix, never a free trace. -/
def Trace.stopBefore {R : Type} : Nat → Trace Public Request Publication Q A Ctx R →
    Trace Public Request Publication Q A Ctx Unit
  | _, .done _ => .done ()
  | 0, _ => .done ()
  | i+1, .read o q next => .read o q (fun a => (next a).stopBefore i)
  | i+1, .mark e next => .mark e (next.stopBefore i)

inductive World where | real | simulated

/-- No constructor supplies a provider witness or the hidden world bit. A caller
may supply its OWN pair. Withheld replies still run the full call and keep state;
the continuation receives none for withheld and some bottom for delivered bottom. -/
inductive Campaign (Public Witness Request Publication Q A Ctx : Type) where
  | stop : Bool → Campaign Public Witness Request Publication Q A Ctx
  | ask : Q → (A → Campaign Public Witness Request Publication Q A Ctx) →
    Campaign Public Witness Request Publication Q A Ctx
  | call : Request → (deliver : Bool) →
    (Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx) →
    Campaign Public Witness Request Publication Q A Ctx
  | prove : Public → Witness → (Reply Publication → Campaign Public Witness Request Publication Q A Ctx) →
    Campaign Public Witness Request Publication Q A Ctx
  | submit : Program Q A Publication → (Bool → Campaign Public Witness Request Publication Q A Ctx) →
    Campaign Public Witness Request Publication Q A Ctx
  | advance : Ctx → Campaign Public Witness Request Publication Q A Ctx →
    Campaign Public Witness Request Publication Q A Ctx

structure Environment (Public Witness Publication Q A Ctx Seed : Type) where
  verify : Publication → Program Q A Bool
  ownProve : Ctx → Public → Witness → Seed → Program Q A (Reply Publication)
  contextStep : Ctx → Ctx → Ctx

structure Draw (Secrets Q A Seed : Type) where
  family : Secrets
  oracle : Q → A
  samplerCoins : Nat → Seed
  codeCoins : Nat → Seed
  simSamplerCoins : Nat → Seed
  simCodeCoins : Nat → Seed
  ownCoins : Nat → Seed

variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

def phaseCall {S M : Type} (F : Phases Public Request Publication Q A Ctx S Seed M)
    (samplerOrigin codeOrigin : Origin) (i : Nat) (c : Ctx) (r : Request) (x : Public)
    (st : S) (sc cc : Seed) : Trace Public Request Publication Q A Ctx (Reply Publication × S) :=
  .mark (.samplerStarts i) ((lift samplerOrigin (F.sampler i c r x st sc)).bind fun z =>
    .mark (.codeStarts i) (lift codeOrigin (F.code i c r x z.1 z.2 cc)))

/-- One common check/failure branch. No reads are erased by bottom. A failed
check has no sampler/code start (boundary projections therefore return none). -/
def checkedCall (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) :
    Trace Public Request Publication Q A Ctx (Reply Publication × Store × SimStore) :=
  let x := P.publicOf d.family c r
  .mark (.request i r x) (if @decide (P.allowed c r) (P.allowedDecidable c r) then
    .mark (.checked i x true) (match world with
      | .real => (phaseCall (P.honest d.family) (.sampler i) (.code i) i c r x st
          (d.samplerCoins i) (d.codeCoins i)).bind (fun z => .done (z.1, z.2, ss))
      | .simulated => (phaseCall P.simulate (.simulator i .sampler) (.simulator i .code)
          i c r x ss (d.simSamplerCoins i) (d.simCodeCoins i)).bind
          (fun z => .done (z.1, st, z.2)))
    else .mark (.checked i x false) (.done (none, st, ss)))

/-- External programs (including submission preparation and verification) share
the chronological history carried to the next call. Hooks may retain that history
in a lane-specific store; they do not receive a future oracle or hidden coins. -/
def external {R : Type} (origin : Origin) : Program Q A R → Store → SimStore →
    Trace Public Request Publication Q A Ctx (R × Store × SimStore)
  | .done r, st, ss => .done (r, st, ss)
  | .ask q next, st, ss => .read origin q (fun a =>
      external origin (next a) (P.observeRead q a st) (P.simObserveRead q a ss))

def game (E : Environment Public Witness Publication Q A Ctx Seed)
    (world : World) (d : Draw Secrets Q A Seed) : Campaign Public Witness Request Publication Q A Ctx →
    Ctx → Store → SimStore → Nat → Nat → Nat → Trace Public Request Publication Q A Ctx (Bool × Store × SimStore)
  | .stop b, _, st, ss, _, _, _ => .done (b, st, ss)
  | .ask q next, c, st, ss, i, j, o => .read .requester q (fun a =>
      game E world d (next a) c (P.observeRead q a st) (P.simObserveRead q a ss) i j o)
  | .call r deliver next, c, st, ss, i, j, o =>
      (checkedCall P world d i c r st ss).bind fun z =>
        .mark (.replyReturned i z.1 deliver)
          (game E world d (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o)
  | .prove x w next, c, st, ss, i, j, o =>
      (external P (.ownProver o) (if @decide (P.relation x w) (P.relationDecidable x w) then E.ownProve c x w (d.ownCoins o)
        else .done none) st ss).bind fun z => .mark (.ownReply x z.1)
          (game E world d (next z.1) c z.2.1 z.2.2 i j (o+1))
  | .submit code next, c, st, ss, i, j, o =>
      (external P .requester code st ss).bind fun z =>
        (external P (.verifier j) (E.verify z.1) z.2.1 z.2.2).bind fun v =>
          .mark (.submitted j z.1 v.1) (game E world d (next v.1) c v.2.1 v.2.2 i (j+1) o)
  | .advance proposed next, c, st, ss, i, j, o =>
      let c' := E.contextStep c proposed
      .mark (.contextChanged c') (game E world d next c' st ss i j o)

def execution (E : Environment Public Witness Publication Q A Ctx Seed) (world : World)
    (c : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :=
  (game P E world d C c P.initial P.simInitial 0 0 0).run d.oracle

abbrev Log := List (Entry Public Request Publication Q A Ctx)

/-- Positions refer to the full chronological entry stream; read positions can
be obtained by counting read entries in the corresponding prefix. -/
def positions (log : Log (Public := Public) (Request := Request) (Publication := Publication)
    (Q := Q) (A := A) (Ctx := Ctx)) (test : Event Public Request Publication Ctx → Bool) : List Nat :=
  (log.zipIdx.filterMap fun z => match z.1 with
    | .read _ _ _ => none
    | .event e => if test e then some z.2 else none)

structure Boundaries where
  requested : List Nat
  samplerStarts : List Nat
  codeStarts : List Nat
  returned : List Nat

def boundaries (log : Log (Public := Public) (Request := Request) (Publication := Publication)
    (Q := Q) (A := A) (Ctx := Ctx)) (i : Nat) : Boundaries :=
  ⟨positions log (fun | .request j _ _ => j == i | _ => false),
   positions log (fun | .samplerStarts j => j == i | _ => false),
   positions log (fun | .codeStarts j => j == i | _ => false),
   positions log (fun | .replyReturned j _ _ => j == i | _ => false)⟩

def readsFrom (log : Log (Public := Public) (Request := Request) (Publication := Publication)
    (Q := Q) (A := A) (Ctx := Ctx)) (test : Origin → Bool) : Nat :=
  (log.filter fun | .read o _ _ => test o | _ => false).length

/-- Request-selected losses can be summed over the ACTUAL reached requests;
no uniformity, refusal-class count, or n-times-one-call bound is assumed. -/
def requestChargeSum (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (select : CallCharges → ℚ) : ℚ :=
  (log.filterMap (fun e => match e with
    | .event (.request _ r _) => some (select (P.charges r))
    | _ => none)).sum

/-- Owner metric: requester oracle work (including its own proving work), plus
one unit for each submission and each observed/withheld honest call. Internal
reads stay in the raw log and obey the separate request-dependent envelopes. -/
structure Budget where
  work : Nat
  submissions : Nat
  calls : Nat
  total : Nat
  total_eq : total = work + submissions + calls

def Budgeted (b : Budget) (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  readsFrom log (fun | .requester | .ownProver _ => true | _ => false) ≤ b.work ∧
  (positions log (fun | .submitted _ _ _ => true | _ => false)).length ≤ b.submissions ∧
  (positions log (fun | .request _ _ _ => true | _ => false)).length ≤ b.calls

/-- Provider fact, NEVER part of the other party's budget. An instance must
prove this for every reached request in both worlds, including withheld calls. -/
def ReadEnvelope (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∀ i r x, Entry.event (.request i r x) ∈ log →
    readsFrom log (fun | .sampler j | .simulator j .sampler => j == i | _ => false) ≤ (P.cost r).samplerReads ∧
    readsFrom log (fun | .code j | .simulator j .code => j == i | _ => false) ≤ (P.cost r).codeReads

/-- Finite weighted laws keep the probability model explicit without forcing a
finite full random oracle. No independent-key/freshness law is asserted here. -/
structure Law (T : Type) where
  weights : List (T × ℚ)
  nonnegative : ∀ z ∈ weights, 0 ≤ z.2
  normalized : (weights.map Prod.snd).sum = 1

noncomputable def Law.mass {T : Type} (law : Law T) (event : T → Prop) : ℚ :=
  (law.weights.map fun z => @ite ℚ (event z.1) (Classical.propDecidable _) z.2 0).sum

/-- Optional, named randomness obligation for a future lane instance. Applied
to a tuple of all keys/salts/seeds used by one call, this states independence
across ORDINALS. Repeated values are permitted; this is not injectivity. -/
noncomputable def OrdinalProductLaw {Coins : Type} (law : Law (Draw Secrets Q A Seed))
    (project : Draw Secrets Q A Seed → Nat → Coins) (marginal : Nat → Law Coins) : Prop :=
  ∀ (indices : List Nat), indices.Nodup → ∀ events : Nat → Coins → Prop,
    law.mass (fun d => ∀ i ∈ indices, events i (project d i)) =
      (indices.map (fun i => (marginal i).mass (events i))).prod

noncomputable def OrdinalPointMassBound {Coins : Type} (law : Law (Draw Secrets Q A Seed))
    (project : Draw Secrets Q A Seed → Nat → Coins) (pointBound : Nat → ℚ) : Prop :=
  ∀ i value, law.mass (fun d => project d i = value) ≤ pointBound i

def OrdinalRepeat {Coins : Type} (project : Draw Secrets Q A Seed → Nat → Coins)
    (b : Budget) (d : Draw Secrets Q A Seed) : Prop :=
  ∃ i j, i < j ∧ j < b.calls ∧ project d i = project d j

variable (E : Environment Public Witness Publication Q A Ctx Seed) (c : Ctx)
  (law : Law (Draw Secrets Q A Seed))

def CampaignBudget (b : Budget) (world : World)
    (C : Campaign Public Witness Request Publication Q A Ctx) : Prop :=
  ∀ d, d ∈ law.weights.map Prod.fst → Budgeted b (execution P E world c C d).2

/-- All-execution provider obligation. It is deliberately not a premise on
CampaignBudget or any security statement shape. -/
def ProviderReadEnvelope : Prop :=
  ∀ world C d, ReadEnvelope P (execution P E world c C d).2

structure PrivacyTerms where
  beforePublication : Budget → ℚ
  afterPublication : Budget → ℚ
  retryPole : Budget → ℚ
  selfCheck : Budget → ℚ
  collisions : Budget → ℚ
  ordinalKeys : Budget → ℚ
  other : Budget → ℚ

def PrivacyTerms.bound (eps : PrivacyTerms) (b : Budget) : ℚ :=
  eps.beforePublication b + eps.afterPublication b + eps.retryPole b + eps.selfCheck b +
    eps.collisions b + eps.ordinalKeys b + eps.other b

/-- Simulation, not two-witness indistinguishability. The SAME campaign is fixed
outside both masses; the hidden mode is fixed for the complete run. No n-times-
one-call reduction, numeric coefficient or key independence is claimed. -/
def distributionDistance (p q : ℚ) : ℚ := max (p-q) (q-p)

noncomputable def ManyCallPrivacy (b : Budget) (eps : PrivacyTerms) : Prop :=
  ∀ C, CampaignBudget P E c law b .real C → CampaignBudget P E c law b .simulated C →
    distributionDistance (law.mass (fun d => (execution P E .real c C d).1.1 = true))
      (law.mass (fun d => (execution P E .simulated c C d).1.1 = true)) ≤ eps.bound b

/-- The ordered oracle-table history forgets every origin tag and event. It
retains repeated query/answer occurrences, including honest internal reads. -/
def oracleTable (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : List (Q × A) :=
  log.filterMap fun | .read _ q a => some (q, a) | _ => none

/-- Extractors cannot inspect phase marks or distinguish reads by origin. -/
abbrev Extractor := List (Q × A) → Publication → Option Witness

def ExtractionFailure (extract : Extractor (Witness := Witness)
    (Publication := Publication) (Q := Q) (A := A))
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ pos j pub, log[pos]? = some (.event (.submitted j pub true)) ∧
    ¬ ∃ w, extract (oracleTable (log.take (pos+1))) pub = some w ∧ P.relation (P.publicationStatement pub) w

structure ExtractionTerms where
  perWork : ℚ
  seedCollision : Nat → ℚ

/-- Work-form RR_end_NK shape: acceptance with failed relation extraction, NOT
redirect resistance. Named unit and seed term deliberately have no numbers. -/
noncomputable def ExtractionFailureBound (b : Budget) (eps : ExtractionTerms)
    (extract : Extractor (Witness := Witness)
      (Publication := Publication) (Q := Q) (A := A)) : Prop :=
  ∀ C, CampaignBudget P E c law b .real C →
    law.mass (fun d => ExtractionFailure P extract (execution P E .real c C d).2) ≤
      (b.total : ℚ) * eps.perWork + eps.seedCollision b.calls

/-- Statements of earlier CHECKED honest calls, including a bottom or withheld
call. Invalid requests do not add a statement. A publication-only projection is
a lane choice, explicitly recorded in OPEN-POINTS. -/
def honestStatements (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : List Public :=
  log.filterMap fun | .event (.checked _ x true) => some x | _ => none

/-- Only successful own-prover replies exclude a statement; bottom does not. -/
def ownStatements (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : List Public :=
  log.filterMap fun | .event (.ownReply x (some _)) => some x | _ => none

def RedirectTerminal {Nullifier : Type} (nullifier : Public → Nullifier)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ pos j pub, log[pos]? = some (.event (.submitted j pub true)) ∧
    let xs := honestStatements (log.take pos)
    P.publicationStatement pub ∉ xs ∧
    P.publicationStatement pub ∉ ownStatements (log.take pos) ∧
      ∃ x ∈ xs, nullifier x = nullifier (P.publicationStatement pub)

noncomputable def RedirectResistance {Nullifier : Type} (nullifier : Public → Nullifier)
    (b : Budget) (bound : Budget → ℚ) : Prop :=
  ∀ C, CampaignBudget P E c law b .real C →
    law.mass (fun d => RedirectTerminal P nullifier (execution P E .real c C d).2) ≤ bound b

/-- PLACEHOLDER: the salt lane must define the actual guessing/observation game,
its private salt projection and law. This parameter is NOT an asserted axiom or
an inhabited salt-hiding contract. Budget is already explicit. -/
def SaltHiding (b : Budget)
    (unresolvedSaltGoal : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample →
      Budget → Campaign Public Witness Request Publication Q A Ctx → Prop) : Prop :=
  ∀ C, CampaignBudget P E c law b .real C → unresolvedSaltGoal P b C

/-- Named obligation linking publications to the selected public statement;
kept separate from cryptographic bounds and from the lane's source refinement. -/
def PublicationAligned : Prop :=
  ∀ world d i ctx req st ss H pub st' ss',
    ((checkedCall P world d i ctx req st ss).run H).1 = (some pub, st', ss') →
      P.publicationStatement pub = P.publicOf d.family ctx req

#print axioms ProviderReadEnvelope
#print axioms Provider.honest
#print axioms checkedCall
#print axioms game
#print axioms ManyCallPrivacy
#print axioms ExtractionFailureBound
#print axioms RedirectResistance
#print axioms SaltHiding
end HonestCall
