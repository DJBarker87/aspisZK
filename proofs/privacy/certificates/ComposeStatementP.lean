import TypedCallPivot
import CausalCall7
import CausalEval
import CausalCallFacts8
import CausalGamePublication10
import CausalClosedCall8
/- Pass 36 pivot port of lean/ComposeStatement.lean (sha256 ef034ac0d0fccea8): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Per-proof composition interface at the merged source revision.
No specification hypothesis is discharged by packaging it below. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeP
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.CallLawPivot PTOP.T1AssemblyPivot
open PTOP.TypedAssemblyPivot PTOP.TypedSpecPivot PTOP.SpecBoundPivot
open PTOP.SpecAttemptPivot PTOP.ProtocolRecords PTOP.EarlyRows PTOP.EndRecord PTOP.FoldCoset PTOP.LateRowsPivot
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance] Classical.propDecidable Classical.decEq
set_option linter.unusedSectionVars false

/-- All addresses on every answer branch through the first n reads. State is
finite, so this is a finite carrier even when Bytes and encoders are unbounded.
Never compute this enormous union: its role is a symbolic coverage condition. -/
def addresses {O : Type} : Nat → Program Bytes State O → Finset Bytes
  | 0, _ => ∅
  | _+1, .done _ => ∅
  | n+1, .ask a k => insert a (Finset.univ.biUnion fun b => addresses n (k b))

/-- Strong branchwise capacity, unlike a bound only on consistent-oracle runs. -/
def Fits {O : Type} : Nat → Program Bytes State O → Prop
  | _, .done _ => True
  | 0, .ask _ _ => False
  | n+1, .ask _ k => ∀ b, Fits n (k b)

/-- Total finite-carrier recoding. Coverage must establish that the fallback
branch is never used. D may be the symbolic union of addresses over finite
columns, finite private coins and all State branches, plus the statement hash. -/
def recode (D : Finset Bytes) (anchor : ↥D) (a : Bytes) : ↥D :=
  if h : a ∈ D then ⟨a,h⟩ else anchor

/-- Padding consumes skip slots; a still-live ask at zero fuel returns cut.
Fits is an explicit obligation excluding that case for the honest program.
The conservative policy labels EVERY non-shared read renew (including deliberate
rereads); shared S overrides it. Thus all such rereads require alias charges.
A later memo policy must identify intentional reuse without hiding collisions. -/
def toTree {Addr O Z : Type} (encode : Bytes → Addr) (mode : Bytes → Mode)
    (observe : O → Z) (cut : Z) : (n : Nat) → Program Bytes State O →
      PTOP.PrivacyGame.Chain.Tree Addr State Z n
  | 0, .done o => .done (observe o)
  | 0, .ask _ _ => .done cut
  | n+1, .done o => .skip (toTree encode mode observe cut n (.done o))
  | n+1, .ask a k => .ask (mode a) (encode a)
      (fun b => toTree encode mode observe cut n (k b))

/-- Program-side operational extension to the game's oracle/tape semantics.
It retains the result AND cache/reads/alias flag. It is not the existing eval:
a renew collision may receive different answers at the same Bytes address. -/
def tapeEval {Addr O Z : Type} [Fintype Addr] (S : Finset Addr)
    (encode : Bytes → Addr) (mode : Bytes → Mode) (observe : O → Z) (cut : Z) :
    (n : Nat) → Program Bytes State O → Cache Addr State →
      (Fin n → State) → (↥S → State) → FreshResult Addr State Z
  | 0, .done o, c, _, _ => ⟨observe o,c,∅,false⟩
  | 0, .ask _ _, c, _, _ => ⟨cut,c,∅,false⟩
  | n+1, .done o, c, u, sigma => tapeEval S encode mode observe cut n (.done o) c (Fin.tail u) sigma
  | n+1, .ask a k, c, u, sigma =>
      let a' := encode a
      let b := if h : a' ∈ S then sigma ⟨a',h⟩ else
        if mode a = .renew then u 0 else (c a').getD (u 0)
      let r := tapeEval S encode mode observe cut n (k b)
        (Function.update c a' (some b)) (Fin.tail u) sigma
      ⟨r.output,r.cache,if a' ∈ S then r.reads else insert a' r.reads,
        ((!decide (a' ∈ S) && decide (mode a = .renew) && (c a').isSome) || r.aliased)⟩

/-- Routine structural transport, including padding, result and cache.
This does not assert fresh = eval H on inconsistent renew-collision branches. -/
theorem toTree_fresh {Addr O Z : Type} [Fintype Addr] (S : Finset Addr)
    (encode : Bytes → Addr) (mode : Bytes → Mode) (observe : O → Z) (cut : Z)
    (n : Nat) (p : Program Bytes State O) (c : Cache Addr State)
    (u : Fin n → State) (sigma : ↥S → State) :
    fresh S (toTree encode mode observe cut n p) c u sigma =
      tapeEval S encode mode observe cut n p c u sigma := by
  induction n generalizing p c with
  | zero => cases p <;> rfl
  | succ n ih =>
      cases p with
      | done o => exact ih (.done o) c (Fin.tail u)
      | ask a k =>
          simp only [toTree,fresh,tapeEval]
          rw [ih]

/-- Transport to the EXISTING evaluator on a consistent oracle and within the
read budget. The oracle here is H on the finite carrier, pulled back to Bytes.
No address-length reduction or concrete 28-million-step evaluation is used. -/
theorem toTree_real {Addr O Z : Type} [Fintype Addr]
    (encode : Bytes → Addr) (mode : Bytes → Mode) (observe : O → Z) (cut : Z)
    (n : Nat) (p : Program Bytes State O) (H : Addr → State)
    (bound : (eval (fun a => H (encode a)) p).1.length ≤ n) :
    real (toTree encode mode observe cut n p) H =
      observe (eval (fun a => H (encode a)) p).2 := by
  induction n generalizing p with
  | zero =>
      cases p with
      | done o => rfl
      | ask a k => simp [eval] at bound
  | succ n ih =>
      cases p with
      | done o => simpa only [toTree,real] using ih (.done o) (by simp [eval])
      | ask a k =>
          exact ih (k (H (encode a))) (by simpa only [eval,List.length_cons,Nat.succ_le_succ_iff] using bound)

/-- The desired publication adds interior path-node answers locally, without
claiming that the other worktree already contains that change. -/
structure PublicationView where
  game : PVSim.Causal.GamePublication
  pathAnswers : List State

/-- Finite encodings of reachable publication views are required; the unbounded
list-based PublicationView itself has no Fintype instance. The two selectors
are interfaces to the pending readback work, not asserted coverage results. -/
structure Observation (Pi : Type) where
  transcriptAnswers : PVSim.Causal.AttemptReceipt7 → List State
  pathAnswers : PVSim.Causal.AttemptReceipt7 → List State
  encode : PublicationView → Pi
  decode : Pi → PublicationView

def publicationMap {Pi : Type} (o : Observation Pi) (r : PVSim.Causal.CallResult7) :
    PTOP.CallLawPivot.Publication Pi K :=
  match r.outcome with
  | .published k p =>
      if hk : k < K then
        (r.attempts.find? (fun a => a.index = k)).map fun a =>
          (⟨k,hk⟩,o.encode ⟨⟨p,o.transcriptAnswers a⟩,o.pathAnswers a⟩)
      else none
  | _ => none

/-- Actual source program at fixed public statement, with abstract arithmetic
still visible. Columns and private coins select inputs; their required semantic
instantiation is an obligation, not a change to honestCallGuarded. -/
structure ProgramInstance (F : Type) (n : Nat) (PC Pi : Type) (D : Finset Bytes) where
  C4 : Type
  C5 : Type
  inputs : Columns F n → PC → PVSim.Causal.CallInputs7 C4 C5
  publicInput : AspisRR.Public
  fixedPublic : ∀ T pc, (inputs T pc).publicInput = publicInput
  store : PVSim.Prelude.Store
  anchor : ↥D
  observation : Observation Pi

def programCode {F PC Pi : Type} {n : Nat} {D : Finset Bytes}
    (p : ProgramInstance F n PC Pi D) (T : Columns F n) (pc : PC) :=
  PVSim.Causal.honestCallGuarded (p.inputs T pc) p.store

def programFamily {F PC Pi : Type} {n N : Nat} {D : Finset Bytes}
    (p : ProgramInstance F n PC Pi D) (T : Columns F n) (pc : PC) :
    PTOP.PrivacyGame.Chain.Tree (↥D) State (PTOP.CallLawPivot.Publication Pi K) N :=
  toTree (recode D p.anchor) (fun _ => .renew) (publicationMap p.observation)
    none N (programCode p T pc)

/-- The remaining native-evaluator join is STATED, not discharged. A renew
collision can contradict every consistent Hash, so the condition is necessary.
Even off that event, branch_capacity and address_coverage must first be supplied.
The cache equation uses the last occurrence in the chronological native trace. -/
def NativeEvaluation {F PC Pi : Type} {n N : Nat} {D : Finset Bytes}
    (p : ProgramInstance F n PC Pi D) (S : Finset (↥D)) : Prop :=
  ∀ T pc sigma u,
    let r := tapeEval S (recode D p.anchor) (fun _ => .renew) id
      (PVSim.Causal.CallResult7.mk p.store .exhausted []) N
      (programCode p T pc) (fun _ => none) u sigma
    r.aliased = false → ∃ H : Bytes → State,
      (eval H (programCode p T pc)).2 = r.output ∧
      ∀ a : ↥D, r.cache a =
        (((eval H (programCode p T pc)).1.reverse.find? (fun q => q.1 = a.val)).map Prod.snd)

/-- Keep finite-space instance synthesis polymorphic, as in TypedCallPivot. This
avoids specializing finite-function enumerations to the concrete State type.
This is the same product-law proposition, not a discharged assumption. -/
def ProductSplit {W Addr Ans PC Rest Car I : Type}
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC]
    [Fintype Rest] [Fintype Car] {N : Nat}
    (valid : W → Prop) (rest : W → I → Space Addr Ans PC N → Rest)
    (carrier : W → I → Space Addr Ans PC N → Car) (wr : W → I → Rest → ℚ) : Prop :=
  ∀ T, valid T → ∀ i,
    PTOP.PrivacyGame.SameLaw PTOP.PrivacyGame.Chain.weight
      (fun x => (rest T i x,carrier T i x))
      (fun z : Rest × Car => wr T i z.1 / Fintype.card Car) id

/-- Raw.spec_shape_bound's conclusion, with generic finite dictionaries retained
until after synthesis. Its witness index is W; the concrete use below is Columns
and programFamily. This definition adds no privacy premise or conclusion. -/
def AdvantageBound {W Addr Ans PC Pi OC R : Type}
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi] [Fintype OC]
    {N Q1 Q2 : Nat} (S : Finset Addr)
    (family : W → PC → PTOP.PrivacyGame.Chain.Tree Addr Ans (Publication Pi K) N)
    (valid : W → Prop) (det : Publication Pi K → Addr → Option Ans)
    (pub : (↥S → Ans) → Publication Pi K → ℚ) (ow : OC → ℚ)
    (P M V : Nat) (eps : ℚ) : Prop :=
  ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |PTOP.PrivacyGame.mass (PTOP.PrivacyGame.productWeight ow PTOP.PrivacyGame.Chain.weight)
        (fun z => G0 (family T) (d z.1) z.2 = true) -
      PTOP.PrivacyGame.mass (PTOP.PrivacyGame.productWeight ow (idealW S pub))
        (fun z => G4 det (d z.1) z.2 = true)| ≤
      (P : ℚ) / M + (Q1 : ℚ) * N / M + (Q2 : ℚ) * N * V / M + K * eps

/-- Organisation, not progress on the privacy target: these are the real
hypotheses of Raw.spec_shape_bound at programFamily, whose code is exactly
honestCallGuarded. Additional fields expose the finite transport, public view,
arithmetic and retry gaps. No field is proved here. In particular leakage_factor
is retained solely to type the current theorem; replace it later by an adaptive
 guessing argument rather than reporting it as an implementation assumption. -/
structure ComposeObligations {F E A B Ch C TC TA TB TR PC Pi Rest Car Leak ARest ACar R OC : Type}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype State] [Nonempty State]
    [Fintype PC] [Nonempty PC] [Fintype Pi]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak]
    [Fintype ARest] [Fintype ACar] [Nonempty ACar] [Fintype OC]
    {L P n m nq N Q1 Q2 : Nat} (pivot : Fin n → Bool) (D : Finset Bytes) [Fintype (↥D)] where
  S : Finset (↥D)
  base : Subfield F
  aSource : A →+ Columns F n
  bSource : B →+ Columns F n
  terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F
  bTyped : ∀ b, bSource b ∈ typedColumns base
  aTyped : ∀ a, aSource a ∈ typedColumns base
  issued : (↥S → State) → C → Public F E Ch n m nq
  cOf : (↥S → State) → TC → C
  aOf : (↥S → State) → TA → Option A
  bOf : (↥S → State) → TB → Option B
  publishOut : (↥S → State) → TC × (URecord F nq × V F E n m nq) → TR → Pi
  failed : (↥S → State) → Pi
  refused : (↥S → State) → Pi
  stop : (↥S → State) → Columns F n → C → Prop
  program : ProgramInstance F n PC Pi D
  /-- Source dimensions: ten Boolean variables, 1024=16*64 coefficients,
  and the scanner's 22 distinct positions. These equalities are not proofs of
  the issued geometry or the source/specification arithmetic correspondence. -/
  dimension_n : n = 10
  dimension_m : m = 64
  dimension_nq : nq = 22
  capacity : N = PVSim.Causal.N_call
  valid : Columns F n → Prop
  validTyped : ∀ T, valid T → T ∈ typedColumns base
  split : ∀ _sigma : ↥S → State, _root_.Equiv (Tape State PC N) (Fin K → AttemptTape TC TA TB TR)
  factor : ∀ T (ht : valid T), ∀ sigma z,
    (fresh S ((programFamily (N:=N) program) T z.1) (fun _ => none) z.2 sigma).output =
      call (stoppedAttemptT pivot base aSource bSource terminal bTyped (fun tc => issued sigma (cOf sigma tc)) id
        (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
        (fun T tc => stop sigma T (cOf sigma tc)) T (validTyped T ht)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z)
  degree : ∀ sigma i, terminalDegree terminal (issued sigma (cOf sigma i))
  aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
    Nat.card {t // aOf sigma t = some a'}
  bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
    Nat.card {t // bOf sigma t = some b'}
  validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T
  eps : ℚ
  stopBound : ∀ sigma T, T ∈ typedColumns base → specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T →
    PTOP.PrivacyGame.mass (PTOP.PrivacyGame.uniform : TC → ℚ) (fun tc => stop sigma T (cOf sigma tc)) ≤ eps
  mark : Publication Pi K → (↥D) → Prop
  det : Publication Pi K → (↥D) → Option State
  b1 : ∀ T, valid T → ∀ c, B1 S ((programFamily (N:=N) program) T c) mark det
  ow : OC → ℚ
  how : ∀ o, 0 ≤ ow o
  total : ∑ o, ow o = 1
  site : ∀ (T : Columns F n), Fin N → Space (↥D) State PC N → (↥D)
  read_coverage : ∀ T, valid T → ∀ x a,
    a ∈ (freshRun S ((programFamily (N:=N) program) T) x).reads → ∃ i, site T i x = a
  rest : ∀ (T : Columns F n), Fin N → Space (↥D) State PC N → Rest
  carrier : ∀ (T : Columns F n), Fin N → Space (↥D) State PC N → Car
  wr : ∀ (T : Columns F n), Fin N → Rest → ℚ
  carrier_nonneg : ∀ T i r, 0 ≤ wr T i r
  carrier_total : ∀ T i, ∑ r, wr T i r = 1
  carrier_product : ProductSplit valid rest carrier wr
  oracle : ∀ (T : Columns F n), Fin N → Rest → (↥D) → State
  oracle_rest : ∀ T, valid T → ∀ i x, x.1 = oracle T i (rest T i x)
  enc : ∀ (T : Columns F n), Fin N → Rest → Car → (↥D)
  carrier_injective : ∀ T i r, Function.Injective (enc T i r)
  carrier_address : ∀ T, valid T → ∀ i x,
    site T i x = enc T i (rest T i x) (carrier T i x)
  ell : ∀ (T : Columns F n), Fin N → Rest → Car → Leak
  publicView : ∀ (T : Columns F n), Fin N → Rest → Leak → Publication Pi K × ((↥D) → State)
  leakage_factor : ∀ T, valid T → ∀ i x,
    Hidden S det (freshRun S ((programFamily (N:=N) program) T) x).output (freshRun S ((programFamily (N:=N) program) T) x).cache (site T i x) →
    ((freshRun S ((programFamily (N:=N) program) T) x).output, x.1) =
      publicView T i (rest T i x) (ell T i (rest T i x) (carrier T i x))
  M : ℕ
  V : ℕ
  positive : 0 < M
  carrier_size : M ≤ Fintype.card Car
  leakage_size : Fintype.card Leak ≤ V
  slot : ∀ (T : Columns F n), Fin N → Space (↥D) State PC N → (↥D)
  earlier : Fin L → Fin N
  later : Fin L → Fin N
  ordered : ∀ l, earlier l < later l
  alias_coverage : ∀ T, valid T → ∀ x, Alias S ((programFamily (N:=N) program) T) x →
    ∃ l, slot T (earlier l) x = slot T (later l) x
  charge : Fin P → Fin L
  pair_discharge : ∀ T, valid T → ∀ l,
    (∀ x, slot T (earlier l) x ≠ slot T (later l) x) ∨ ∃ i, charge i = l
  ar : ∀ (T : Columns F n), Fin P → Space (↥D) State PC N → ARest
  ac : ∀ (T : Columns F n), Fin P → Space (↥D) State PC N → ACar
  aw : ∀ (T : Columns F n), Fin P → ARest → ℚ
  alias_nonneg : ∀ T i r, 0 ≤ aw T i r
  alias_total : ∀ T i, ∑ r, aw T i r = 1
  alias_product : ProductSplit valid ar ac aw
  ae : ∀ (T : Columns F n), Fin P → ARest → ACar → (↥D)
  aj : ∀ (T : Columns F n), Fin P → ARest → (↥D)
  alias_injective : ∀ T i r, Function.Injective (ae T i r)
  alias_addresses : ∀ T, valid T → ∀ i x,
    slot T (later (charge i)) x = ae T i (ar T i x) (ac T i x) ∧
    slot T (earlier (charge i)) x = aj T i (ar T i x)
  alias_size : M ≤ Fintype.card ACar
  /-- Excludes truncation on ALL answer branches, including renew collisions. -/
  branch_capacity : ∀ T pc, Fits N (programCode program T pc)
  address_coverage : ∀ T pc, addresses N (programCode program T pc) ⊆ D
  native_evaluation : NativeEvaluation (N:=N) program S
  statement_in_carrier :
    (PVSim.Prelude.ExtraFrame.statement program.publicInput.pubBytes).address ∈ D
  /-- S is exactly the single statement-hash address at the fixed statement. -/
  shared_address : S = ({(recode D program.anchor
    ((PVSim.Prelude.ExtraFrame.statement program.publicInput.pubBytes).address))} : Finset (↥D))
  /-- Source quartic/octet representations need algebra-preserving transports;
  the equivalences alone do not establish the source operation laws. -/
  fieldRepresentation : _root_.Equiv PVSim.Causal.Q4 F
  extensionRepresentation : _root_.Equiv PVSim.Causal.E5 E
  source_zero : fieldRepresentation (fun _ => 0) = 0
  source_one : fieldRepresentation PVSim.Causal.qone4 = 1
  source_add : ∀ a b, fieldRepresentation (PVSim.Semantic.add a b) =
    fieldRepresentation a + fieldRepresentation b
  source_mul : ∀ a b, fieldRepresentation (PVSim.Causal.qm4 a b) =
    fieldRepresentation a * fieldRepresentation b
  challengeOf : PVSim.Causal.PublicChallenges7 → C
  /-- Select helper/padding/EncodeC2/MaskSum/Arith4/Arith5 so records_value
  below holds, and select pass by THIS equation, not an arbitrary predicate. -/
  pass_instance : ∀ T pc sigma c,
    (program.inputs T pc).pass c =
      decide (specPassT pivot base aSource bSource (issued sigma (challengeOf c)) bTyped)
  decodeRecords : PVSim.Causal.Publication → URecord F nq × PTOP.SpecAttemptPivot.V F E n m nq
  /-- Arithmetic source-refinement at the ACTUAL published attempt receipt.
  valueT's UT pivot subtype is erased only to its underlying URecord. -/
  records_value : ∀ T (ht : valid T) sigma (z : Tape State PC N)
      (i : Fin K) (r : PVSim.Causal.AttemptReceipt7) (p : PVSim.Causal.Publication),
    r ∈ (tapeEval S (recode D program.anchor) (fun _ => .renew) id
      (PVSim.Causal.CallResult7.mk program.store .exhausted []) N
      (programCode program T z.1) (fun _ => none) z.2 sigma).output.attempts →
    r.index = i.val → r.result.outcome = .published p →
    ∃ a b, aOf sigma ((split sigma z i).2.1) = some a ∧
      bOf sigma ((split sigma z i).2.2.1) = some b ∧
      let y := valueT pivot base aSource bSource terminal
        (issued sigma (cOf sigma (split sigma z i).1)) bTyped T (validTyped T ht) (a,b)
      decodeRecords p = (y.1.val,y.2)
  /-- Finite encoding must preserve the enlarged view on reachable successes.
  No claim that transcript/path selectors have coverage is made here. -/
  publication_encoding : ∀ T pc sigma u r p,
    r ∈ (tapeEval S (recode D program.anchor) (fun _ => .renew) id
      (PVSim.Causal.CallResult7.mk program.store .exhausted []) N
      (programCode program T pc) (fun _ => none) u sigma).output.attempts →
    r.result.outcome = .published p →
    let v : PublicationView := ⟨⟨p,program.observation.transcriptAnswers r⟩,
      program.observation.pathAnswers r⟩
    program.observation.decode (program.observation.encode v) = v

attribute [local irreducible] PTOP.PrivacyGame.Chain.weight
  PTOP.PrivacyGame.SameLaw

/-- Applies the existing bound after ALL obligations are supplied. This is
organisation, not progress: it neither constructs a ComposeObligations instance
nor proves privacy of this program. The conclusion observes publicationMap;
visible terminal errors require a larger experiment and a separate transport. -/
theorem compose_bound {F E A B Ch C TC TA TB TR PC Pi Rest Car Leak ARest ACar R OC : Type}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype State] [Nonempty State]
    [Fintype PC] [Nonempty PC] [Fintype Pi]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak]
    [Fintype ARest] [Fintype ACar] [Nonempty ACar] [Fintype OC]
    {L P n m nq N Q1 Q2 : Nat} (pivot : Fin n → Bool) (D : Finset Bytes) [Fintype (↥D)]
    (o : ComposeObligations (F:=F) (E:=E) (A:=A) (B:=B) (Ch:=Ch) (C:=C) (TC:=TC) (TA:=TA) (TB:=TB) (TR:=TR) (PC:=PC) (Pi:=Pi) (Rest:=Rest) (Car:=Car) (Leak:=Leak) (ARest:=ARest) (ACar:=ACar) (R:=R) (OC:=OC) (L:=L) (P:=P) (n:=n) (m:=m) (nq:=nq) (N:=N) (Q1:=Q1) (Q2:=Q2) pivot D) :
    let pub := fun sigma => callLaw
      (attemptLawT pivot o.base o.aSource o.bSource o.terminal o.bTyped (fun tc => o.issued sigma (o.cOf sigma tc)) id (o.aOf sigma)
        (o.bOf sigma) (o.publishOut sigma) (o.failed sigma) (o.refused sigma))
      (fun out => out = o.failed sigma ∨ out = o.refused sigma) K
    AdvantageBound (R:=R) (Q1:=Q1) (Q2:=Q2) o.S
      (programFamily (N:=N) o.program) o.valid o.det pub o.ow P o.M o.V o.eps := by
  exact PTOP.TypedCallPivot.Raw.spec_shape_bound (F:=F) (E:=E) (A:=A) (B:=B) (Ch:=Ch) (C:=C) (TC:=TC) (TA:=TA) (TB:=TB) (TR:=TR) (PC:=PC) (Pi:=Pi) (Rest:=Rest) (Car:=Car) (Leak:=Leak) (ARest:=ARest) (ACar:=ACar) (R:=R) (OC:=OC) (L:=L) (P:=P) (n:=n) (m:=m) (nq:=nq) (N:=N) (Q1:=Q1) (Q2:=Q2)
    (Addr := ↥D) (Ans := State)
    o.S pivot o.base o.aSource o.bSource o.terminal o.bTyped
    o.aTyped o.issued o.cOf o.aOf o.bOf o.publishOut
    o.failed o.refused o.stop (programFamily (N:=N) o.program) o.valid o.validTyped
    o.split o.factor o.degree o.aBalanced o.bBalanced o.validSpec
    o.eps o.stopBound o.mark o.det o.b1 o.ow
    o.how o.total o.site o.read_coverage o.rest o.carrier
    o.wr o.carrier_nonneg o.carrier_total o.carrier_product o.oracle o.oracle_rest
    o.enc o.carrier_injective o.carrier_address o.ell o.publicView o.leakage_factor
    o.M o.V o.positive o.carrier_size o.leakage_size o.slot
    o.earlier o.later o.ordered o.alias_coverage o.charge o.pair_discharge
    o.ar o.ac o.aw o.alias_nonneg o.alias_total o.alias_product
    o.ae o.aj o.alias_injective o.alias_addresses o.alias_size

#print axioms toTree_fresh
#print axioms toTree_real
#print axioms compose_bound
#print axioms PTOP.TypedCallPivot.Raw.spec_shape_bound
end PTOP.ComposeP
