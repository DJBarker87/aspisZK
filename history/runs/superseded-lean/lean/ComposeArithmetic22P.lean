import ComposeInterface21P
import ComposeArithmetic18P
import CausalWitness20P
import TraceValidityP
/- Pass 36 pivot port of lean/ComposeArithmetic22.lean (sha256 21129b992f669368): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Per-proof tenth pass on the salt-free 21 program, stopped in item B.
The joint attempt law and its diagonal-stop version are established below;
layout22 constructs the requested original obligation at the ruled maps.
W22 is the source-free challenge-indexed witness. The source/public decoders
are preliminary definitions, NOT seven callbacks or a records equation.

STOP: c.order is used both for physical draw placement and coefficient
conversion. TraceLayoutP.PhysicalOrder identifies it with physical rows, but
transport.rs:4,10-17 at aee17fea8c4 uses a nontrivial S2 permutation. The
coefficient-value diagnostic and the ORIGINAL paddingIncreasing obstruction
below rule out attaching this single-chart layout to the client. Even changing
c.order alone cannot repair the full-row decoder, as raw_m_coefficient22 shows.
The two charts must be separated before the remaining arithmetic instance.

No source refinement, tape factorization or security conclusion is asserted.
Only authored mathematics is changed; no emitted Lean or client code is edited. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeArithmetic22P
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open TypedAssemblyPivot CausalWitness20P T1AssemblyPivot PrivacyGame PrivacyGame.Chain CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false
local infix:25 " ≃ₑ " => _root_.Equiv

section JointLaw
variable {F E A B Ch C TC TJ TR O : Type}
  [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype TJ] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TJ] [Nonempty TR] {n m nq : Nat}
  (pivot : Fin n → Bool) (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (joint : TJ → Option (A × B))
  (publishOut : C × (URecord F nq × V F E n m nq) → TR → O) (failed refused : O)

abbrev JointTape22 (TC TJ TR : Type) := TC × TJ × TR

def jointAttempt22 (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (t : JointTape22 TC TJ TR) : O :=
  (joint t.2.1).elim failed (fun p =>
    (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf t.1) p.1 p.2).elim
      refused (fun y => publishOut y t.2.2))

/-- Its only sampler coefficient is the success mass of the JOINT decoder. -/
def jointAttemptLaw22 (o : O) : ℚ :=
  push uniform joint none * indicator (failed = o) +
  (1-push uniform joint none) * expect
    (publicLawT pivot base aSource bSource terminal bTyped issued (push uniform cOf))
    (fun x => average (fun r : TR => indicator (x.elim refused (fun y => publishOut y r) = o)))

local instance outputFinite22 : Fintype
    (SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) := by
  unfold SpecAttemptPivot.Output SpecAttemptPivot.V LateRowsPivot.URecord LateRowsPivot.Full LateRowsPivot.Late LateRowsPivot.Tail
    LateRowsPivot.Endpoints LateRowsPivot.Originals EarlyRows.Chart EarlyRows.Early EarlyRows.Rounds
    EarlyRows.Wire EarlyRows.Free EarlyRows.Claims EarlyRows.UClaims FoldCoset.Opening ProtocolRecords.Vec
  infer_instance

/-- Pair balance supplies uniform A×B on success. The two decoded sources
need no independent input tapes; TC, TJ and TR still have a product law.
Exhaustion is unconditioned, and W has no source argument. -/
theorem attempt_public_law22
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W) :
    push uniform (jointAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint
      publishOut failed refused W hW) =
    jointAttemptLaw22 pivot base aSource bSource terminal bTyped issued cOf joint publishOut failed refused := by
  funext o
  rw [push, mass_uniform_average]
  unfold jointAttemptLaw22
  rw [← field_expect20 pivot base aSource bSource terminal bTyped issued (push uniform cOf)
    aTyped degree W hW valid]
  rw [← mean_map cOf]
  change average (fun t : JointTape22 TC TJ TR => indicator
    (jointAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint publishOut failed refused W hW t = o)) = _
  simp only [average_prod]
  have h (c : TC) :
      average (fun t : TJ => average (fun r : TR => indicator
        ((joint t).elim failed (fun p =>
          (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf c) p.1 p.2).elim
            refused (fun y => publishOut y r)) = o))) =
      push uniform joint none * indicator (failed=o) +
      (1-push uniform joint none) * average (fun p : A × B => average (fun r : TR => indicator
        ((obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf c) p.1 p.2).elim
          refused (fun y => publishOut y r) = o))) := by
    have move (t : TJ) : average (fun r : TR => indicator
        ((joint t).elim failed (fun p =>
          (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf c) p.1 p.2).elim
            refused (fun y => publishOut y r)) = o)) =
        (joint t).elim (indicator (failed=o)) (fun p => average (fun r : TR => indicator
          ((obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf c) p.1 p.2).elim
            refused (fun y => publishOut y r) = o))) := by
      cases joint t <;> simp only [Option.elim_none, Option.elim_some, average_const]
    simp_rw [move]
    exact sampler_mean joint balanced _ _
  change average (fun c : TC => average (fun t : TJ => average (fun r : TR => indicator
    ((joint t).elim failed (fun p =>
      (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf c) p.1 p.2).elim
        refused (fun y => publishOut y r)) = o)))) = _
  simp_rw [h]
  simp only [average_prod]
  unfold average
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hn : (Fintype.card TC : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The diagonal stop premise remains explicit in the joint-tape version. -/
def stoppedAttempt22 (stop : Columns F n → C → Prop) (W : C → Columns F n)
    (hW : ∀ c, W c ∈ typedColumns base) (t : JointTape22 TC TJ TR) : O :=
  if (joint t.2.1).isSome ∧ stop (W (cOf t.1)) (cOf t.1) then refused else
    jointAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint publishOut failed refused W hW t

theorem attempt_near_public22
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    (stop : Columns F n → C → Prop) (eps : ℚ)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (bound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ eps) :
    Near (push uniform (stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint publishOut failed refused stop W hW))
      (jointAttemptLaw22 pivot base aSource bSource terminal bTyped issued cOf joint publishOut failed refused) eps := by
  rw [← attempt_public_law22 pivot base aSource bSource terminal bTyped issued cOf joint publishOut failed refused
    aTyped degree balanced W hW valid]
  apply near_coupling uniform uniform_nonneg _ _ (fun t => stop (W (cOf t.1)) (cOf t.1))
  · intro t ht; simp [stoppedAttempt22,ht]
  · rw [mass_uniform_average]
    change average (fun t : JointTape22 TC TJ TR => indicator (stop (W (cOf t.1)) (cOf t.1))) ≤ eps
    simp only [average_prod,average_const]
    unfold indicator
    rw [← mass_uniform_average]
    simpa only [push_event] using bound
/-- Restatement of the raw factor field for ONE joint received tape, at a
fixed shared-answer function. Quantify sigma outside this predicate for the
ComposeObligations20 form. It is a TARGET, not an asserted split of the 21
program. In particular retrying failed/refused still needs terminal handling. -/
def factorTarget22 {Addr Ans PC : Type} [Fintype Addr] [Fintype Ans]
    [Nonempty Ans] [Fintype PC] {N : Nat}
    (S : Finset Addr)
    (family : Columns F n → PC → Tree Addr Ans (CallLawPivot.Publication O K) N)
    (validInput : Columns F n → Prop) (W : Columns F n → C → Columns F n)
    (hW : ∀ T, validInput T → ∀ c, W T c ∈ typedColumns base)
    (stop : Columns F n → C → Prop)
    (split : Tape Ans PC N ≃ₑ (Fin K → JointTape22 TC TJ TR))
    (sigma : ↥S → Ans) : Prop :=
  ∀ T (ht : validInput T) z,
    (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
      call (stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint publishOut
        failed refused stop (W T) (hW T ht))
        (fun o => o = failed ∨ o = refused) K (split z)

end JointLaw

section Layout
variable {F E Ch : Type} [Field F] [Field E] (c : Public F E Ch 10 64 22)

/-- Original consumer structure, with exactly the ruled placement maps.
The linking module's separately declared structure is nominally distinct;
conversion below identifies its entire data, not an assumed type equality. -/
def layout22 (h : TraceModelP.PublicShape pivot c) (hz : pivot ∉ c.inactive)
    (hc : TraceReadsP.CountShape c) (ho : TraceLayoutP.PhysicalOrder c) :
    ComposeArithmetic18P.TraceLayoutObligation18 pivot c (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) where
  dependent := (TraceLayoutP.layout pivot c h hz hc ho).dependent
  position := TraceLayoutP.positionR pivot c h
  columnMajor := TraceLayoutP.column_major pivot c h
  paddingOrder := TraceLayoutP.paddingOrderR pivot c hz hc
  paddingIncreasing := TraceLayoutP.padding_increasing pivot c hz hc ho

/-- The verbatim field blocks have an explicit inverse conversion. -/
def layoutEquiv22 : TraceLayoutP.TraceLayoutObligation18 pivot c (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) ≃ₑ
    ComposeArithmetic18P.TraceLayoutObligation18 pivot c (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) where
  toFun x := ⟨x.dependent,x.position,x.columnMajor,x.paddingOrder,x.paddingIncreasing⟩
  invFun x := ⟨x.dependent,x.position,x.columnMajor,x.paddingOrder,x.paddingIncreasing⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem layout_attached22 (h : TraceModelP.PublicShape pivot c) (hz : pivot ∉ c.inactive)
    (hc : TraceReadsP.CountShape c) (ho : TraceLayoutP.PhysicalOrder c) :
    layoutEquiv22 pivot c (TraceLayoutP.layout pivot c h hz hc ho) = layout22 pivot c h hz hc ho := rfl
end Layout

section Witness
variable {F E Ch C : Type} [Field F] [Field E]
  (issued : C → Public F E Ch 10 64 22) (pre : Columns F 10)
  (index : Nat) (variant : R0P.Variant) (early : C → F × F)

/-- The layout may depend on the whole issued public; no source is read. -/
def W22 (c : C) : Columns F 10 := fun l r =>
  if l = 26 then TraceValidityP.helperR pre index variant (early c).1 (early c).2 r
  else TraceValidityP.adjustedTrace pivot (issued c) pre l r

theorem witness_extension22 : TraceValidityP.WitnessExtension pivot issued pre (W22 pivot issued pre index variant early) := by
  intro c l hl r; exact ite_eq_right hl

theorem witness_no_late22 : TraceValidityP.WitnessNoLate pre index variant early (W22 pivot issued pre index variant early) := by
  intro c r; exact ite_eq_left rfl

theorem witness_balanced22
    (hs : ∀ c, TraceReadsP.TerminalShape pivot (issued c))
    (hz : ∀ c, pivot ∉ (issued c).inactive) :
    ∀ c i, inactiveLAt pivot (issued c).inactive (W22 pivot issued pre index variant early c (uLane i)) = 0 :=
  TraceValidityP.witness_balanced pivot issued pre index variant early _
    (witness_extension22 pivot issued pre index variant early)
    (witness_no_late22 pivot issued pre index variant early) hs hz
end Witness

section Arithmetic
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open ComposeArithmetic18P LinkModel LinkModelPivot

/-- The twelve terminal challenges; eta is a separate multiplier. -/
structure SemanticChallenges22 (F : Type) where
  lambda : F
  chi : F
  theta : F
  zc : Fin 10 → F
  mu : F

variable {F E : Type} [Field F] [Field E]

def semanticChallenges22 (rep : Q4 ≃ₑ F) (s : Semantic21) : SemanticChallenges22 F :=
  ⟨rep s.lambda,rep s.chi,rep (s.later.getD 0 Semantic.zero),
    fun i => rep (s.later.getD (i.val+1) Semantic.zero),rep (s.later.getD 11 Semantic.zero)⟩

variable (g : Public F E (SemanticChallenges22 F) 10 64 22)
  (base : Subfield F) (layout : TraceLayoutObligation18 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)

/-- Canonical coordinate representation; additive/tower attachment remains
an explicit representation obligation, never a records equation. -/
def canonicalRep22 : Q4 ≃ₑ F :=
  (Equiv.piCongrRight (fun _ => words.decode)).trans tower.coords.toEquiv.symm

/-- Both lists must parse before any coordinates are projected. -/
def readySources22 (r : Ready21) : Option (ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) := do
  let m ← parseWords18 21375 r.maskWords
  let d ← parseWords18 4096 r.dWords
  pure ((jointEquiv18 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower) (m,d)).1

def early22 (c : PublicChallenges7) : F × F := (rep c.lambda,rep c.chi)

/-- Fully decoded public, with all queries taken in their received order.
The two point charts are public domain functions, not free sampled points. -/
def challengeOf22 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (c : PublicChallenges7) : Public F E (SemanticChallenges22 F) 10 64 22 :=
  {g with
    alpha := fun i => rep (c.alpha.getD i.val Semantic.zero)
    zx := fun i => if i = 0 then rep c.z0.1 else rep c.z1.1
    zy := fun i => if i = 0 then rep c.z0.2 else rep c.z1.2
    gamma := ext c.gamma
    kappa := ext c.kappa
    alpha0 := ext c.alpha0
    alpha1 := ext c.alpha1
    queries := fun i => c.queries.getD i.val 0
    cx := fun i => (queryPoint (c.queries.getD i.val 0)).1
    cy := fun i => (queryPoint (c.queries.getD i.val 0)).2
    lx := fun i => (foldPoint (c.queries.getD i.val 0)).1
    ly := fun i => (foldPoint (c.queries.getD i.val 0)).2
    challenge := semanticChallenges22 rep ⟨c.lambda,c.chi,c.later,[],0⟩
    eta := rep (c.later.getD 12 Semantic.zero)}

theorem early_attachment22 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (c : PublicChallenges7) :
    ((challengeOf22 g rep ext queryPoint foldPoint c).challenge.lambda,
      (challengeOf22 g rep ext queryPoint foldPoint c).challenge.chi) = early22 rep c := rfl

variable (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)

def instanceWitness22 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) :=
  W22 pivot (challengeOf22 g rep ext queryPoint foldPoint) pre index variant (early22 rep)

end Arithmetic

section ReceivedLaw
open ComposeArithmetic18P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
variable {F E Ch C TC TR O : Type} [Field F] [Field E]
  [Fintype F] [Fintype E] [Fintype C] [Fintype TC] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TR]
  (g : Public F E Ch 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation18 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (maskSeed dSeed : State) (nMask nD : Nat)
  (hm : 21375*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
  (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (issued : C → Public F E Ch 10 64 22) (cOf : TC → C)
  (publishOut : C × (URecord F 22 × V F E 10 64 22) → TR → O) (failed refused : O)

include hm hd bm bd in
/-- Exact consumer instantiation: TC × ReceivedTape18 × TR, one jointOf18,
ConcreteSources.aSource and ConcreteSources2Pivot.bSource2. The balance argument
is precisely jointBalanced18, with no assumption about two input mask tapes. -/
theorem received_attempt_public_law22
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) (issued c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued c))
    (W : C → Columns F 10) (hW : ∀ c, W c ∈ typedColumns base)
    (valid : valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) issued W) :
    push uniform (jointAttempt22 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) issued cOf
      (jointOf18 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower maskSeed dSeed nMask nD)
      publishOut failed refused W hW) =
    jointAttemptLaw22 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) issued cOf
      (jointOf18 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower maskSeed dSeed nMask nD)
      publishOut failed refused :=
  attempt_public_law22 pivot base _ _ terminal _ issued cOf _ publishOut failed refused
    (ConcreteSources.aTyped_concrete base 10) degree
    (jointBalanced18 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
      maskSeed dSeed nMask nD hm hd bm bd) W hW valid
end ReceivedLaw

section LayoutStop
open LinkModel LinkModelPivot ComposeArithmetic18P TraceModelP
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)

/-- The client has TWO row charts. transport.rs:10-17 at the pin converts
coefficient 1 to physical row 64; this is not a sampled-value assumption. -/
theorem s2_one22 : ProtocolRecords.s2Row 1 = 64 := rfl

theorem source_s2_one22 : TraceLinkP.s2Row 1 = 64 := by
  norm_num [TraceLinkP.s2Row,Fin.sum_univ_succ]

/-- PhysicalOrder cannot coexist with the already named S2 source dictionary.
Only its rowBits/order fields are used; no rank or sampled-value field is read. -/
theorem physical_dictionary_obstruction22 (d : TraceLinkP.RawOwn F base)
    (ho : TraceLayoutP.PhysicalOrder c) : ¬ TraceLinkP.OwnDictionary base c d := by
  intro hd
  have hr (j : Fin 1024) : d.rows j = physicalRow j := funext (hd.rowBits j)
  have h1 : c.order 1 = d.rows 1 := (ho 1).trans (hr 1).symm
  have he := hd.order (1 : Fin 1024)
  rw [h1,d.rows.symm_apply_apply] at he
  change (1 : Nat) = TraceLinkP.s2Row 1 at he
  rw [source_s2_one22] at he
  omega

/-- ADDED premise `hp1 : pivot ≠ physicalRow 1` (old statement: physicalRow 1 ≠ zeroRow, true by
computation; at a free pivot it is the hypothesis, mask-only/A-column family). -/
theorem row_one_ne_zero22 (hp1 : pivot ≠ physicalRow 1) : physicalRow 1 ≠ (pivot : TraceRows) :=
  fun h => hp1 h.symm

/-- ADDED premise `hp64 : pivot ≠ physicalRow 64` (old: physicalRow 64 ≠ zeroRow; mask-only/A-column family). -/
theorem row_sixtyfour_ne_zero22 (hp64 : pivot ≠ physicalRow 64) : physicalRow 64 ≠ (pivot : TraceRows) :=
  fun h => hp64 h.symm

theorem rows_one_sixtyfour_differ22 : physicalRow 1 ≠ physicalRow 64 := by
  intro h
  have h := congrFun h 9
  change true = false at h
  cases h

/-- One legitimate free M column. Its values at rows 1 and 64 survive
rebalance at Boolean zero, regardless of the inactive set. -/
def diagnosticA22 : ConcreteSources.A base 10 :=
  (fun _ r => if r = physicalRow 64 then 1 else 0,0,0)

/-- ADDED premises `hp1`, `hp64` (see row_one_ne_zero22, row_sixtyfour_ne_zero22); mask-only family. -/
theorem diagnostic_m_cells22 (hp1 : pivot ≠ physicalRow 1) (hp64 : pivot ≠ physicalRow 64) :
    balancedAt pivot c.inactive (ConcreteSources.aSource base 10 (diagnosticA22 base) 16) (physicalRow 1) = 0 ∧
    balancedAt pivot c.inactive (ConcreteSources.aSource base 10 (diagnosticA22 base) 16) (physicalRow 64) = 1 := by
  have hb (r : TraceRows) (hr : r ≠ pivot) (v : Column F 10) :
      balancedAt pivot c.inactive v r = v r := by
    simp only [balancedAt,LinearMap.coe_mk,AddHom.coe_mk]
    change (if r = pivot then -(∑ j ∈ c.inactive, v j) else v r) = v r
    exact ite_eq_right hr
  constructor
  · rw [hb _ (row_one_ne_zero22 pivot hp1)]
    simp [ConcreteSources.aSource,diagnosticA22,rows_one_sixtyfour_differ22]
  · rw [hb _ (row_sixtyfour_ne_zero22 pivot hp64)]
    simp [ConcreteSources.aSource,diagnosticA22]

/-- On exactly the source requested for the instance, spec's coefficient 1
is zero, while the pinned S2 conversion of the SAME masked/balanced column is
one. No helper, witness, public challenge, or B source can change this A lane.
This is a pre-publication operand diagnostic, not a passing-run counterexample. -/
theorem coefficient_value_obstruction22 (hp1 : pivot ≠ physicalRow 1) (hp64 : pivot ≠ physicalRow 64)
    (ho : TraceLayoutP.PhysicalOrder c) :
    coefficient c.order
      (balancedAt pivot c.inactive (ConcreteSources.aSource base 10 (diagnosticA22 base) 16)) 1 ≠
    balancedAt pivot c.inactive (ConcreteSources.aSource base 10 (diagnosticA22 base) 16)
      (physicalRow (ProtocolRecords.s2Row 1)) := by
  change balancedAt pivot c.inactive _ (c.order 1) ≠ _
  rw [ho 1,s2_one22,(diagnostic_m_cells22 pivot c base hp1 hp64).1,(diagnostic_m_cells22 pivot c base hp1 hp64).2]
  exact zero_ne_one

/-- Before this obstruction the decoder already fixes the raw M order:
its coefficient chart cancels its full-row input reindexing. Thus merely
changing c.order to the S2 permutation would move raw draws to wrong rows. -/
theorem raw_m_coefficient22
    (layout : TraceLayoutObligation18 pivot c (elig pivot c) (depR pivot c))
    (words : CanonicalWords18 base) (tower : TowerBasis base) (raw : RawWords18)
    (j : Fin 1024) :
    coefficient c.order
      (ConcreteSources.aSource base 10
        (sourceEquiv18 pivot c base (elig pivot c) (depR pivot c) layout words tower raw).1 16) j =
    (words.decode (raw.1 ⟨3803+j.val,by omega⟩) : F) := by
  change ((sourceEquiv18 pivot c base (elig pivot c) (depR pivot c) layout words tower raw).1.1 0 (c.order j) : F) = _
  rw [a_m18]
  rw [c.order.symm_apply_apply]
  have hv := (blocks_values18 (fun i => words.decode (raw.1 i))).2.1
    (finProdFinEquiv ((0 : Fin 10),j))
  exact congrArg (fun z : base => (z : F)) hv


/-- The diagnosed A is realized by the SAME bijective pre-discard decoder,
not an invented source shape. This is a raw accepted-word realization, not
an assertion that a complete call publishes or passes all guards. -/
theorem diagnostic_raw_realization22
    (layout : TraceLayoutObligation18 pivot c (elig pivot c) (depR pivot c))
    (words : CanonicalWords18 base) (tower : TowerBasis base) :
    ∃ raw : RawWords18,
      (sourceEquiv18 pivot c base (elig pivot c) (depR pivot c) layout words tower raw).1 = diagnosticA22 base ∧
      (sourceEquiv18 pivot c base (elig pivot c) (depR pivot c) layout words tower raw).2.1 = 0 := by
  let e := sourceEquiv18 pivot c base (elig pivot c) (depR pivot c) layout words tower
  refine ⟨e.symm (diagnosticA22 base,(0,0)),?_,?_⟩
  · exact congrArg Prod.fst (e.apply_symm_apply _)
  · exact congrArg (fun x => x.2.1) (e.apply_symm_apply _)

/-- S2 chart extracted using only two source-dictionary fields. -/
theorem dictionary_chart22 (d : TraceLinkP.RawOwn F base)
    (hd : TraceLinkP.OwnDictionary base c d) (j k : Fin 1024)
    (hk : TraceLinkP.s2Row j.val = k.val) : c.order j = physicalRow k := by
  have he : d.rows.symm (c.order j) = k := Fin.ext ((hd.order j).trans hk)
  calc
    c.order j = d.rows (d.rows.symm (c.order j)) := (d.rows.apply_symm_apply _).symm
    _ = d.rows k := congrArg d.rows he
    _ = physicalRow k := funext (hd.rowBits k)

/-- This obstruction is in the ORIGINAL obligation, even if one attempts to
avoid the stronger PhysicalOrder premise used by the linking constructor.
Two inactive physical rows reverse order in the S2 coefficient chart. -/
theorem padding_order_obstruction22 (d : TraceLinkP.RawOwn F base)
    (hd : TraceLinkP.OwnDictionary base c d)
    (hz : pivot ∉ c.inactive) (hc : TraceReadsP.CountShape c)
    (h13 : physicalRow 13 ∈ ComposeArithmetic18P.PaddingRows18 pivot c)
    (h16 : physicalRow 16 ∈ ComposeArithmetic18P.PaddingRows18 pivot c) :
    ¬ ∃ l : TraceLayoutObligation18 pivot c (elig pivot c) (depR pivot c),
      l.paddingOrder = TraceLayoutP.paddingOrderR pivot c hz hc := by
  rintro ⟨l,hl⟩
  have h832 : TraceLinkP.s2Row 832 = 13 := by norm_num [TraceLinkP.s2Row,Fin.sum_univ_succ]
  have h16r : TraceLinkP.s2Row 16 = 16 := by norm_num [TraceLinkP.s2Row,Fin.sum_univ_succ]
  have c13 := dictionary_chart22 c base d hd (832:Fin 1024) 13 h832
  have c16 := dictionary_chart22 c base d hd (16:Fin 1024) 16 h16r
  let p := TraceLayoutP.paddingOrderR pivot c hz hc
  let i := p.symm ⟨physicalRow 13,h13⟩
  let j := p.symm ⟨physicalRow 16,h16⟩
  have hm : StrictMono (fun k : Fin 809 => (R0P.rowOf (p k).val).val) :=
    fun _ _ h => TraceLayoutP.padding_physical_increasing pivot c hz hc _ _ h
  have hp : (R0P.rowOf (p i).val).val < (R0P.rowOf (p j).val).val := by
    dsimp only [i,j]
    rw [p.apply_symm_apply,p.apply_symm_apply,TraceReadGeometryP.row_physical,TraceReadGeometryP.row_physical]
    decide
  have hij := hm.lt_iff_lt.mp hp
  have hbad := l.paddingIncreasing i j hij
  rw [hl] at hbad
  change (c.order.symm (p i).val).val < (c.order.symm (p j).val).val at hbad
  dsimp only [i,j] at hbad
  rw [p.apply_symm_apply,p.apply_symm_apply] at hbad
  change (c.order.symm (physicalRow 13)).val < (c.order.symm (physicalRow 16)).val at hbad
  rw [← c13,← c16,c.order.symm_apply_apply,c.order.symm_apply_apply] at hbad
  change (832:Nat) < 16 at hbad
  omega

/-- The two row-membership premises used above hold in the linking lane's
public inactive schedule; neither is a premise about sampled words.
ADDED premises `hpi` (fixture pivot is an inactive row of the 810-row set), `hp13`, `hp16`. -/
theorem reversed_padding_rows22 (hpi : pivot∈R0P.copyInactiveRows.image physicalRow)
    (hp13 : pivot ≠ physicalRow 13) (hp16 : pivot ≠ physicalRow 16) :
    physicalRow 13 ∈ ComposeArithmetic18P.PaddingRows18 pivot (TraceLayoutFixtureP.pub pivot) ∧
    physicalRow 16 ∈ ComposeArithmetic18P.PaddingRows18 pivot (TraceLayoutFixtureP.pub pivot) := by
  have hz13 : physicalRow 13 ≠ (pivot : TraceRows) := fun h => hp13 h.symm
  have hz16 : physicalRow 16 ≠ (pivot : TraceRows) := fun h => hp16 h.symm
  constructor
  · apply Finset.mem_erase.mpr
    refine ⟨hz13,?_⟩
    rw [TraceLayoutFixtureP.all_inactive pivot hpi]
    apply Finset.mem_image.mpr
    refine ⟨13,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    change ¬ (6144:Nat).testBit 13 = true
    decide
  · apply Finset.mem_erase.mpr
    refine ⟨hz16,?_⟩
    rw [TraceLayoutFixtureP.all_inactive pivot hpi]
    apply Finset.mem_image.mpr
    refine ⟨16,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    change ¬ (6144:Nat).testBit 0 = true
    decide

end LayoutStop

end PTOP.ComposeArithmetic22P
#print axioms PTOP.ComposeArithmetic22P.jointAttempt22
#print axioms PTOP.ComposeArithmetic22P.jointAttemptLaw22
#print axioms PTOP.ComposeArithmetic22P.attempt_public_law22
#print axioms PTOP.ComposeArithmetic22P.stoppedAttempt22
#print axioms PTOP.ComposeArithmetic22P.attempt_near_public22
#print axioms PTOP.ComposeArithmetic22P.factorTarget22
#print axioms PTOP.ComposeArithmetic22P.layout22
#print axioms PTOP.ComposeArithmetic22P.layoutEquiv22
#print axioms PTOP.ComposeArithmetic22P.layout_attached22
#print axioms PTOP.ComposeArithmetic22P.W22
#print axioms PTOP.ComposeArithmetic22P.witness_extension22
#print axioms PTOP.ComposeArithmetic22P.witness_no_late22
#print axioms PTOP.ComposeArithmetic22P.witness_balanced22
#print axioms PTOP.ComposeArithmetic22P.semanticChallenges22
#print axioms PTOP.ComposeArithmetic22P.canonicalRep22
#print axioms PTOP.ComposeArithmetic22P.readySources22
#print axioms PTOP.ComposeArithmetic22P.early22
#print axioms PTOP.ComposeArithmetic22P.challengeOf22
#print axioms PTOP.ComposeArithmetic22P.early_attachment22
#print axioms PTOP.ComposeArithmetic22P.instanceWitness22
#print axioms PTOP.ComposeArithmetic22P.received_attempt_public_law22
#print axioms PTOP.ComposeArithmetic22P.s2_one22
#print axioms PTOP.ComposeArithmetic22P.source_s2_one22
#print axioms PTOP.ComposeArithmetic22P.physical_dictionary_obstruction22
#print axioms PTOP.ComposeArithmetic22P.row_one_ne_zero22
#print axioms PTOP.ComposeArithmetic22P.row_sixtyfour_ne_zero22
#print axioms PTOP.ComposeArithmetic22P.rows_one_sixtyfour_differ22
#print axioms PTOP.ComposeArithmetic22P.diagnosticA22
#print axioms PTOP.ComposeArithmetic22P.diagnostic_m_cells22
#print axioms PTOP.ComposeArithmetic22P.coefficient_value_obstruction22
#print axioms PTOP.ComposeArithmetic22P.raw_m_coefficient22
#print axioms PTOP.ComposeArithmetic22P.diagnostic_raw_realization22
#print axioms PTOP.ComposeArithmetic22P.dictionary_chart22
#print axioms PTOP.ComposeArithmetic22P.padding_order_obstruction22
#print axioms PTOP.ComposeArithmetic22P.reversed_padding_rows22
