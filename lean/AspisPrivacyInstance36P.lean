import ComposeStaged32P
/- Certificate P lexical pivot port of lean/AspisPrivacyInstance36.lean (sha256 c3c6e66a834c1a5d): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! A whole legacy consumer constructor and a separate terminal-aware numerical
consumer at instance23. The legacy factor/records fields are retained with their
EXACT stronger types, not advertised as the killed law of pass32. They are named
residuals, and their joint satisfiability is NOT asserted. privacy_conditional36
uses ONLY the terminal-aware consumer and does not assume those legacy fields.
No constant observation, false valid predicate, singleton hidden carrier, or
constant leakage map is chosen to manufacture a program fact. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyInstance36P
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open PTOP.SpecAttempt (Public)
open TypedAssemblyPivot CausalWitness20P T1AssemblyPivot PrivacyGame PrivacyGame.Chain CallLawPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P ComposeArithmetic24P
open ComposeArithmetic25P ComposeObligations26P ComposeArithmetic27P ComposeSplit28P
open ComposeMemo29P ComposeCollision30P ComposeTerminal31P ComposeStaged32P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Arithmetic
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  {PC : Type} (data : PC → Nat → AttemptData)
  (publicInput : AspisRR.Public) (history : AspisRR.History)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
  (allocateWeights : OpeningMaterial21 → E5 → Bool)
  (allocateEvaluation : Vector5 256 → Bool)

/-- Validity is a genuine typed, adjusted input condition, not False. Native
compiler attachment and honest zero boundary are not hidden in this predicate. -/
def valid36 (T : Columns F 10) : Prop :=
  T ∈ typedColumns base ∧ TraceValidityP.adjustedTrace pivot g T = T

def extension36 (T : Columns F 10) : Extension20 T (Q4 × Q4) where
  extend e l r := if l = 26 then TraceValidityP.helperR T index variant (rep e.1) (rep e.2) r else T l r
  agrees e l hl r := ite_eq_right hl

theorem helperOnly36 (T : Columns F 10) (e e' : Q4 × Q4) (h : id e = id e') :
    (extension36 rep index variant T).extend e = (extension36 rep index variant T).extend e' := by
  exact congrArg (extension36 rep index variant T).extend h

theorem extension_native36 (T : Columns F 10) (ht : valid36 pivot g base T) (e : Q4 × Q4) :
    (extension36 rep index variant T).extend e = witnessAt23 pivot g T index variant (rep e.1) (rep e.2) := by
  funext l r
  simp only [extension36,witnessAt23,ht.2]

theorem typed36 (T : Columns F 10) (ht : valid36 pivot g base T) (e : Q4 × Q4) :
    (extension36 rep index variant T).extend e ∈ typedColumns base := by
  rw [extension_native36 pivot g base rep index variant T ht e]
  exact witness_typed23 pivot g base T index variant ht.1 _ _

def inputs36 (T : Columns F 10) (pc : PC) :=
  instance23 pivot g base layout words tower rep ext T index variant terminal (data pc) publicInput history
    domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation

end Arithmetic

attribute [local irreducible] inputs36

section Legacy
variable {F E C Late TR PC Pi Rest Car Leak OC : Type}
  [Field F] [Field E] [Fintype F] [Fintype E] [Fintype C] [Fintype Late]
  [Nonempty Late] [Fintype TR] [Nonempty TR] [Fintype PC] [Nonempty PC] [Fintype Pi]
  [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak] [Fintype OC]
  (D : Finset Bytes) [Fintype (↥D)] (anchor : ↥D) (S : Finset (↥D))
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (data : PC → Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
  (store : Store)
  (issued0 : C → Public F E (SemanticChallenges22 F) 10 64 22)
  (cOf0 : (↥S → State) → ((Q4 × Q4) × Late) → C)
  (publishOut : (↥S → State) → ((Q4 × Q4) × Late) × (URecord F 22 × V F E 10 64 22) → TR → Pi)
  (failed refused : (↥S → State) → Pi)
  (stop : (↥S → State) → Columns F 10 → C → Prop)
  (observation : CallResult21 → CallLawPivot.Publication Pi K)

local notation "A" => ConcreteSources.A base 10
local notation "B" => BIndependent pivot g base (TraceModelP.elig pivot g)
local notation "aSource" => ConcreteSources.aSource base 10
local notation "bSource" => ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
local notation "bTyped" => ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
local notation "TC" => ((Q4 × Q4) × Late)
local notation "J" => ReceivedTape18 42750 8192
local notation "issued" => (fun (_ : ↥S → State) => issued0)
local notation "cOf" => cOf0
local notation "joint" => (fun (_ : ↥S → State) => jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower zero zero 42750 8192)
local notation "inputs" => inputs36 pivot g base layout words tower rep ext index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
local notation "family" => (programFamily29 (N:=N_call) anchor inputs store observation)
local notation "valid" => valid36 pivot g base
local notation "order" => (ChallengeOrder20.mk (Equiv.refl TC) : ChallengeOrder20 TC (Q4 × Q4) Late)
local notation "decodeEarly" => (id : Q4 × Q4 → Q4 × Q4)
local notation "extension" => (fun (T : Columns F 10) (_ : ↥S → State) => extension36 rep index variant T)
local notation "helperOnly" => (fun (T : Columns F 10) (_ : ↥S → State) => helperOnly36 rep index variant T)
local notation "typed" => (fun (T : Columns F 10) (ht : valid T) (_ : ↥S → State) => typed36 pivot g base rep index variant T ht)
local notation "decodeRecords" => decodeRecords23 g base words rep ext

/-- Exact residual fields of the LEGACY block. A finite public coding and its
all-public attachment are NOT supplied by challengeOf22 (its Public codomain
contains unbounded query integers). pass_instance below is conditional on this
coding. In particular this is not an assertion that all residuals coexist. -/
structure Residual29_36 where
  earlyOf : C → (Q4 × Q4)
  early_correct : ∀ sigma tc, earlyOf (cOf sigma tc) = ((order).split tc).1
  validSpec : ∀ T0, valid T0 → ∀ sigma tc,
    specPassT pivot base aSource bSource (issued sigma (cOf sigma tc)) bTyped →
    boundaryValid pivot aSource bSource terminal (issued sigma (cOf sigma tc))
      (liftExtension20 order (extension T0 sigma) tc)
  eps : ℚ
  stopBound : ∀ T0, valid T0 → ∀ sigma,
    mass (uniform : TC → ℚ) (fun tc => stop sigma
      (liftExtension20 order (extension T0 sigma) tc) (cOf sigma tc)) ≤ eps
  split : ∀ sigma : ↥S → State,
    _root_.Equiv (Tape State PC N_call) (Fin K → AttemptTape26 TC J TR)
  factor : ∀ T0 (ht : valid T0) sigma z,
    (fresh S (family T0 z.1) (fun _ => none) z.2 sigma).output =
    call (stoppedAttempt22 pivot base aSource bSource terminal bTyped
      (fun tc => issued sigma (cOf sigma tc)) id (joint sigma)
      (publishOut sigma) (failed sigma) (refused sigma)
      (fun T tc => stop sigma T (cOf sigma tc))
      (liftExtension20 order (extension T0 sigma))
      (fun tc => typed T0 ht sigma ((order).split tc).1))
      (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z)
  challengeOf : PVSim.Causal.PublicChallenges7 → C
  early_attachment : ∀ c, decodeEarly (earlyOf (challengeOf c)) = (c.lambda,c.chi)
  pass_instance : ∀ T0 pc sigma c,
    (inputs T0 pc).publicCheck c =
      decide (specPassT pivot base aSource bSource (issued sigma (challengeOf c)) bTyped)
  records_value : ∀ T0 (ht : valid T0) sigma (z : Tape State PC N_call)
      (i : Fin K) (r : PVSim.Causal.AttemptReceipt21) (p : PVSim.Causal.Publication),
    (PTOP.ComposeP.tapeEval S (PTOP.ComposeP.recode D anchor) (fun _ => .cache) id
      (PVSim.Causal.CallResult21.mk store .exhausted []) N_call
      (PVSim.Causal.honestCallGuarded21 (inputs T0 z.1) store)
      (fun _ => none) z.2 sigma).aliased = false →
    r ∈ (PTOP.ComposeP.tapeEval S (PTOP.ComposeP.recode D anchor) (fun _ => .cache) id
      (PVSim.Causal.CallResult21.mk store .exhausted []) N_call
      (PVSim.Causal.honestCallGuarded21 (inputs T0 z.1) store)
      (fun _ => none) z.2 sigma).output.attempts →
    r.index = i.val → r.result.outcome = .published p →
    ∃ a b, joint sigma ((split sigma z i).2.1) = some (a,b) ∧
      let tc := (split sigma z i).1
      let y := valueT pivot base aSource bSource terminal (issued sigma (cOf sigma tc)) bTyped
        (liftExtension20 order (extension T0 sigma) tc)
        (typed T0 ht sigma ((order).split tc).1) (a,b)
      decodeRecords p = (y.1.val,y.2)
  degree : ∀ sigma tc, specPassT pivot base aSource bSource (issued sigma (cOf sigma tc)) bTyped →
    terminalDegree terminal (issued sigma (cOf sigma tc))
  mark : Publication Pi K → (↥D) → Prop
  det : Publication Pi K → (↥D) → Option State
  b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det
  ow : OC → ℚ
  how : ∀ o, 0 ≤ ow o
  total : ∑ o, ow o = 1
  site : ∀ T, Fin N_call → Space (↥D) State PC N_call → (↥D)
  read_coverage : ∀ T, valid T → ∀ x a,
      a ∈ (freshRun S (family T) x).reads → ∃ i, site T i x = a
  rest : ∀ T, Fin N_call → Space (↥D) State PC N_call → Rest
  carrier : ∀ T, Fin N_call → Space (↥D) State PC N_call → Car
  wr : ∀ T, Fin N_call → Rest → ℚ
  carrier_nonneg : ∀ T i r, 0 ≤ wr T i r
  carrier_total : ∀ T i, ∑ r, wr T i r = 1
  carrier_product : ComposeP.ProductSplit valid rest carrier wr
  oracle : ∀ T, Fin N_call → Rest → (↥D) → State
  oracle_rest : ∀ T, valid T → ∀ i x, x.1 = oracle T i (rest T i x)
  enc : ∀ T, Fin N_call → Rest → Car → (↥D)
  carrier_injective : ∀ T i r, Function.Injective (enc T i r)
  carrier_address : ∀ T, valid T → ∀ i x,
      site T i x = enc T i (rest T i x) (carrier T i x)
  ell : ∀ T, Fin N_call → Rest → Car → Leak
  publicView : ∀ T, Fin N_call → Rest → Leak → Publication Pi K × ((↥D) → State)
  leakage_factor : ∀ T, valid T → ∀ i x,
      Hidden S det (freshRun S (family T) x).output (freshRun S (family T) x).cache (site T i x) →
      ((freshRun S (family T) x).output, x.1) =
        publicView T i (rest T i x) (ell T i (rest T i x) (carrier T i x))
  M : ℕ
  V : ℕ
  positive : 0 < M
  carrier_size : M ≤ Fintype.card Car
  leakage_size : Fintype.card Leak ≤ V

/-- Complete literal 69-field constructor, with P=L=0 because cache mode has
no Alias event. Empty alias families are justified by off_Alias29; they do not
remove AnswerCollision30. The legacy all-tape factor is expressly NOT used by
privacy_conditional36. -/
def consumer29_36 (r : Residual29_36 pivot (Rest:=Rest) (Car:=Car) (Leak:=Leak) (OC:=OC) D anchor S g base layout words tower rep ext index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation store issued0 cOf0 publishOut failed refused stop observation) :
    ComposeObligations29 pivot (Rest:=Rest) (Car:=Car) (Leak:=Leak) (ARest:=Unit)
      (ACar:=Car) (OC:=OC) (L:=0) (P:=0) (Early:=Q4 × Q4) (Late:=Late)
      D anchor S base aSource bSource terminal bTyped issued cOf joint publishOut failed refused stop family inputs store where
  «observe» := observation
  «family_attachment» := by intros; rfl
  «capacity» := Nat.le_refl _
  «valid» := valid
  «order» := order
  «earlyOf» := r.earlyOf
  «decodeEarly» := decodeEarly
  «early_correct» := r.early_correct
  «extension» := extension
  «helperOnly» := helperOnly
  «typed» := typed
  «validSpec» := r.validSpec
  «eps» := r.eps
  «stopBound» := r.stopBound
  «split» := r.split
  «factor» := r.factor
  «challengeOf» := r.challengeOf
  «early_attachment» := r.early_attachment
  «pass_instance» := r.pass_instance
  «decodeRecords» := decodeRecords
  «records_value» := r.records_value
  «balanced» := by
    intro sigma p q
    exact jointBalanced23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower zero zero 42750 8192
      (by omega) (by omega) (by norm_num) (by norm_num) p q
  «aTyped» := ConcreteSources.aTyped_concrete base 10
  «degree» := r.degree
  «mark» := r.mark
  «det» := r.det
  «b1» := r.b1
  «ow» := r.ow
  «how» := r.how
  «total» := r.total
  «site» := r.site
  «read_coverage» := r.read_coverage
  «rest» := r.rest
  «carrier» := r.carrier
  «wr» := r.wr
  «carrier_nonneg» := r.carrier_nonneg
  «carrier_total» := r.carrier_total
  «carrier_product» := r.carrier_product
  «oracle» := r.oracle
  «oracle_rest» := r.oracle_rest
  «enc» := r.enc
  «carrier_injective» := r.carrier_injective
  «carrier_address» := r.carrier_address
  «ell» := r.ell
  «publicView» := r.publicView
  «leakage_factor» := r.leakage_factor
  «M» := r.M
  «V» := r.V
  «positive» := r.positive
  «carrier_size» := r.carrier_size
  «leakage_size» := r.leakage_size
  «slot» := r.site
  «earlier» := Fin.elim0
  «later» := Fin.elim0
  «ordered» := fun l => Fin.elim0 l
  «alias_coverage» := by
    intro T ht x h
    exact (off_Alias29 S (ComposeP.recode D anchor) observation (observation ⟨store,.exhausted,[]⟩)
      N_call (fun pc => honestCallGuarded21 (inputs T pc) store) x h).elim
  «charge» := Fin.elim0
  «pair_discharge» := fun _ _ l => Fin.elim0 l
  «ar» := fun _ i => Fin.elim0 i
  «ac» := fun _ i => Fin.elim0 i
  «aw» := fun _ i => Fin.elim0 i
  «alias_nonneg» := fun _ i => Fin.elim0 i
  «alias_total» := fun _ i => Fin.elim0 i
  «alias_product» := fun _ _ i => Fin.elim0 i
  «ae» := fun _ i => Fin.elim0 i
  «aj» := fun _ i => Fin.elim0 i
  «alias_injective» := fun _ i => Fin.elim0 i
  «alias_addresses» := fun _ _ i => Fin.elim0 i
  «alias_size» := r.carrier_size

end Legacy

/- The actual 32 consumer is deliberately separate. Its observation retains
terminal tags and the attempt index. D/encode are public encoding data; their
native address coverage is not inferred from total recoding. Pi/publish must
carry the whole observable view; constant maps would trivialize the result. -/
section Numerical
variable {F E PC Pi Y : Type} [Field F] [Field E] [Fintype PC] [Nonempty PC] [Fintype Pi] [Fintype Y]
  (D : Finset Bytes) [Fintype (↥D)] (anchor : ↥D) (S : Finset (↥D))
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (data : PC → Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
  (store : Store) (publish : PVSim.Causal.Publication → Pi)
  (T : Columns F 10) (sigma : ↥S → State)
  (kind : PC → (Fin N_call → State) → Fin N_call → Option WholeKind30)
  (model : Y → Observation31 Pi) (v : Y → ℚ) (badI : Y → Prop)
  (preAny hit real : Tape State PC N_call → Prop) (test : Observation31 Pi → Prop)
  (P M Q1 Q2 V : Nat) (eps baseline : ℚ)

local notation "inp" => inputs36 pivot g base layout words tower rep ext index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
local notation "tree" => (fun pc => observationTree29 (ComposeP.recode D anchor) (sourceOutput31 publish) (.inr none) N_call (honestCallGuarded21 (inp T pc) store))
local notation "source" => (fun z : Tape State PC N_call => (fresh S (tree z.1) (fun _ => none) z.2 sigma).output)
local notation "collision" => (fun z : Tape State PC N_call => AnswerCollision30 S (tree z.1) sigma (kind z.1) z.2)
local notation "aliasE" => (fun z : Tape State PC N_call => (fresh S (tree z.1) (fun _ => none) z.2 sigma).aliased = true)

/-- Literal whole numerical consumer, with all hypotheses visible. No axiom,
security conclusion, or record equation is hidden in a data-type inhabitant. -/
structure Consumer32_36 where
  hw : ∀ x : Tape State PC N_call, 0 ≤ (uniform x : ℚ)
  hv : ∀ y, 0 ≤ v y
  law : SameLaw (uniform : Tape State PC N_call → ℚ)
    (kill30 (fun x => aliasE x ∨ collision x) source)
    v (fun y => if badI y then none else some (model y))
  off : ∀ x, ¬((aliasE x ∨ collision x) ∨ (preAny x ∨ hit x)) → (real x ↔ test (source x))
  aliasBound : mass (uniform : Tape State PC N_call → ℚ) aliasE ≤ (P:ℚ)/M
  collisionBound : mass (uniform : Tape State PC N_call → ℚ) collision ≤ Coll30
  preAnyBound : mass (uniform : Tape State PC N_call → ℚ) preAny ≤ (Q1:ℚ)*N_call/M
  hitBound : mass (uniform : Tape State PC N_call → ℚ) hit ≤ (Q2:ℚ)*N_call*V/M
  approx : |mass v (fun y => test (model y)) - baseline| ≤ K*eps

/-- A real-program conditional32 conclusion. ONLY the six unsupplied numerical
fields occur as proof hypotheses; alias and collision bounds and nonnegativity
of the source weight are constructed. Fallback is named and retained, not
silently discharged by setting omitted allocation bits to true. This theorem
makes no claim that arbitrary model/observer/encoding data have native meaning;
that is precisely what law/off/approx and the event-bound fields must attach. -/
theorem numerical_bound36
    (e : Environment32 PC) (missing : MissingAllocation32 → PC → Bool)
    (lateAllocation : LateAllocationFailureOutsideModel32 e missing)
    (hv : ∀ y, 0 ≤ v y)
    (law : SameLaw (uniform : Tape State PC N_call → ℚ)
      (kill30 (fun x => aliasE x ∨ collision x) source)
      v (fun y => if badI y then none else some (model y)))
    (off : ∀ x, ¬((aliasE x ∨ collision x) ∨ (preAny x ∨ hit x)) → (real x ↔ test (source x)))
    (preAnyBound : mass (uniform : Tape State PC N_call → ℚ) preAny ≤ (Q1:ℚ)*N_call/M)
    (hitBound : mass (uniform : Tape State PC N_call → ℚ) hit ≤ (Q2:ℚ)*N_call*V/M)
    (approx : |mass v (fun y => test (model y)) - baseline| ≤ K*eps) :
    |mass (uniform : Tape State PC N_call → ℚ) real - baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N_call/M + (Q2:ℚ)*N_call*V/M + K*eps + Coll30 := by
  have noAlias (z : Tape State PC N_call) : ¬ aliasE z := by
    dsimp only
    rw [toTree_fresh29,never_alias29]
    exact Bool.noConfusion
  have ha : mass (uniform : Tape State PC N_call → ℚ) aliasE = 0 := by
    simp only [mass,noAlias,ite_false,Finset.sum_const_zero]
  have hc : mass (uniform : Tape State PC N_call → ℚ) collision ≤ Coll30 := by
    rw [mass_uniform_average]
    simp only [average_prod]
    have hpc (pc : PC) : average (fun u : Fin N_call → State => indicator (AnswerCollision30 S (tree pc) sigma (kind pc) u)) ≤ Coll30 := by
      unfold indicator
      rw [← mass_uniform_average]
      exact call_collision_bound30 S (tree pc) sigma (kind pc)
    exact (average_mono31 _ (fun _ : PC => Coll30) hpc).trans_eq (average_const Coll30)
  let consumer : Consumer32_36 pivot D anchor S g base layout words tower rep ext index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation store publish T sigma kind model v badI preAny hit real test P M Q1 Q2 V eps baseline := {
    hw := uniform_nonneg
    hv := hv
    law := law
    off := off
    aliasBound := by rw [ha]; positivity
    collisionBound := hc
    preAnyBound := preAnyBound
    hitBound := hitBound
    approx := approx }
  exact compose_bound32 uniform v consumer.hw consumer.hv source model aliasE collision badI preAny hit real test consumer.law consumer.off P M Q1 Q2 N_call V eps baseline consumer.aliasBound consumer.collisionBound consumer.preAnyBound consumer.hitBound consumer.approx

end Numerical

/- This specialization removes the numerical approximation premise. It uses
actual concrete source carriers, the protocol-size joint decoder, the helper
extension above, and the staged32 law, with each surviving premise explicit. -/
/-- The two explicit staged-model conditions, distinct from the numerical
consumer and from the legacy all-tape interface. -/
structure StagedConditions36 {PC T C R : Type}
    (env : Nat → Environment32 PC) (missing : Nat → MissingAllocation32 → PC → Bool)
    (stop : T → C → Prop)
    (arith : Nat → T → C → R → ArithmeticSite32 → Option ArithmeticCut32) (W : C → T) where
  lateAllocation : ∀ j, LateAllocationFailureOutsideModel32 (env j) (missing j)
  classCoverage : ∀ j, ClassCoverage32 stop (arith j) W

section Staged
variable {F E C TC TR PC Pi : Type}
  [Field F] [Field E] [Fintype F] [Fintype E] [Fintype C] [Fintype TC]
  [Nonempty TC] [Fintype TR] [Nonempty TR] [Fintype PC] [Nonempty PC] [Fintype Pi]
  (D : Finset Bytes) [Fintype (↥D)] (anchor : ↥D) (S : Finset (↥D))
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (data : PC → Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
  (store : Store) (publish : PVSim.Causal.Publication → Pi)
  (T : Columns F 10) (ht : valid36 pivot g base T) (sigma : ↥S → State)
  (kind : PC → (Fin N_call → State) → Fin N_call → Option WholeKind30)
  (issued : C → Public F E (SemanticChallenges22 F) 10 64 22)
  (cOf : TC → C) (earlyOf : C → Q4 × Q4)
  (publishModel : C × (URecord F 22 × V F E 10 64 22) → TR → Pi)
  (env : Nat → Environment32 PC) (gates : Nat → Gates32 C)
  (stop : Columns F 10 → C → Prop)
  (arith : Nat → Columns F 10 → C → (ReceivedTape18 42750 8192 × TR) → ArithmeticSite32 → Option ArithmeticCut32)
  (badI : PC × (Fin K → JointTape22 TC (ReceivedTape18 42750 8192) TR) → Prop)
  (preAny hit real : Tape State PC N_call → Prop) (test : Observation31 Pi → Prop)
  (P M Q1 Q2 V : Nat) (eps : ℚ)

local notation "asrc" => ConcreteSources.aSource base 10
local notation "bsrc" => ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
local notation "bt" => ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
local notation "jsrc" => jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower zero zero 42750 8192
local notation "W" => (fun c => (extension36 rep index variant T).extend (earlyOf c))
local notation "wt" => (fun c => typed36 pivot g base rep index variant T ht (earlyOf c))
local notation "attempt" => (fun pc j => stagedAttempt32 pivot base asrc bsrc terminal bt issued cOf jsrc publishModel (env j) (gates j) pc (arith j) W wt)
local notation "ideal" => (fun y : PC × (Fin K → JointTape22 TC (ReceivedTape18 42750 8192) TR) => modelOutput31 (stagedCall32 attempt y.1 K 0 y.2))
local notation "baseline" => mass (fun o => average (fun pc => callLaw31 (fun j => attemptLaw32 pivot base asrc bsrc terminal bt issued cOf jsrc publishModel (env j) (gates j) pc) retry31 K 0 o)) (fun o => test (modelOutput31 o))
local notation "inp" => inputs36 pivot g base layout words tower rep ext index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
local notation "tree" => (fun pc => observationTree29 (ComposeP.recode D anchor) (sourceOutput31 publish) (.inr none) N_call (honestCallGuarded21 (inp T pc) store))
local notation "source" => (fun z : Tape State PC N_call => (fresh S (tree z.1) (fun _ => none) z.2 sigma).output)
local notation "collision" => (fun z : Tape State PC N_call => AnswerCollision30 S (tree z.1) sigma (kind z.1) z.2)
local notation "aliasE" => (fun z : Tape State PC N_call => (fresh S (tree z.1) (fun _ => none) z.2 sigma).aliased = true)

/-- Exact32 numerical conclusion at honestCallGuarded21/instance23. The
approximation field is supplied by call_near_mixture32; the remaining
mathematical/source fields are degree, validSpec, stopBound, classCoverage,
law, off and the two guessing bounds (eight fields, not one hidden bundle).
Native received records are not promoted to independent global records.
The adopted availability exclusion is separately visible. -/
theorem privacy_conditional36
    (missing : Nat → MissingAllocation32 → PC → Bool)
    (lateAllocation : ∀ j, LateAllocationFailureOutsideModel32 (env j) (missing j))
    (degree : ∀ c, specPassT pivot base asrc bsrc (issued c) bt → terminalDegree terminal (issued c))
    (validSpec : valid20 pivot base asrc bsrc terminal bt issued W)
    (stopBound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ eps)
    (classCoverage : ∀ j, ClassCoverage32 stop (arith j) W)
    (law : SameLaw (uniform : Tape State PC N_call → ℚ)
      (kill30 (fun x => aliasE x ∨ collision x) source)
      (uniform : (PC × (Fin K → JointTape22 TC (ReceivedTape18 42750 8192) TR)) → ℚ)
      (fun y => if badI y then none else some (ideal y)))
    (off : ∀ x, ¬((aliasE x ∨ collision x) ∨ (preAny x ∨ hit x)) → (real x ↔ test (source x)))
    (preAnyBound : mass (uniform : Tape State PC N_call → ℚ) preAny ≤ (Q1:ℚ)*N_call/M)
    (hitBound : mass (uniform : Tape State PC N_call → ℚ) hit ≤ (Q2:ℚ)*N_call*V/M) :
    |mass (uniform : Tape State PC N_call → ℚ) real - baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N_call/M + (Q2:ℚ)*N_call*V/M + K*eps + Coll30 := by
  let conditions : StagedConditions36 env missing stop arith W := ⟨lateAllocation,classCoverage⟩
  have balanced : ∀ p q, Nat.card {t // jsrc t = some p} = Nat.card {t // jsrc t = some q} := by
    intro p q
    exact jointBalanced23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower zero zero 42750 8192
      (by omega) (by omega) (by norm_num) (by norm_num) p q
  have near := call_near_mixture32 pivot base asrc bsrc terminal bt issued cOf jsrc publishModel
    (ConcreteSources.aTyped_concrete base 10) degree balanced env gates stop arith W wt conditions.classCoverage eps validSpec stopBound K 0
  have approx : |mass (uniform : (PC × (Fin K → JointTape22 TC (ReceivedTape18 42750 8192) TR)) → ℚ) (fun y => test (ideal y)) - baseline| ≤ K*eps := by
    have h := near (fun o => test (modelOutput31 o))
    rw [push_event] at h
    exact h
  exact numerical_bound36 pivot D anchor S g base layout words tower rep ext index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation store publish T sigma kind ideal uniform badI preAny hit real test P M Q1 Q2 V eps baseline
    (env 0) (missing 0) (conditions.lateAllocation 0) uniform_nonneg law off preAnyBound hitBound approx

end Staged

end PTOP.AspisPrivacyInstance36P

#print axioms PTOP.AspisPrivacyInstance36P.valid36
#print axioms PTOP.AspisPrivacyInstance36P.helperOnly36
#print axioms PTOP.AspisPrivacyInstance36P.extension36
#print axioms PTOP.AspisPrivacyInstance36P.extension_native36
#print axioms PTOP.AspisPrivacyInstance36P.typed36
#print axioms PTOP.AspisPrivacyInstance36P.inputs36
#print axioms PTOP.AspisPrivacyInstance36P.Residual29_36
#print axioms PTOP.AspisPrivacyInstance36P.consumer29_36
#print axioms PTOP.AspisPrivacyInstance36P.Consumer32_36
#print axioms PTOP.AspisPrivacyInstance36P.numerical_bound36
#print axioms PTOP.AspisPrivacyInstance36P.StagedConditions36
#print axioms PTOP.AspisPrivacyInstance36P.Residual29_36.mk
#print axioms PTOP.AspisPrivacyInstance36P.Consumer32_36.mk
#print axioms PTOP.AspisPrivacyInstance36P.StagedConditions36.mk
#print axioms PTOP.AspisPrivacyInstance36P.privacy_conditional36
