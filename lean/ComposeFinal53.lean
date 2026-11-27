import ComposeFinal52dP
import PivotInstanceTop
/- Pass 36, segment S5: compose_final53.

compose_final53 is the conclusion of the pivot theorem compose_final52 (ComposeFinal52dP) with the two premises
`hz : pivot not in g.inactive` and `hc : CountShape g` REPLACED by one interface hypothesis
`hfacts : FamilyInactiveFacts pivot g.inactive Code` together with `hcode : Code.card = 810`.
Premises REMOVED: hz, hc.  Premises ADDED: Code (a Finset of rows), hfacts, hcode.  Everything else is the premise list of
compose_final52 unchanged (the pivot is a free parameter; terminalShape is `TerminalShape pivot g`).

COUNT RECONCILIATION.  `CountShape g` counts `g.inactive`, the listed set WITHOUT the pivot, as 809 rows.  The code's
inactive set has 810 rows and contains the pivot: `LinkModelPivot.allInactive pivot g = insert pivot g.inactive` (by
definition), which equals `Code` by `hfacts.insert_pv`; hence `g.inactive = Code.erase pivot` has card 810 - 1 = 809.
This is `count_of_family` / `countShape_of_family` below; `allInactive_eq_code` records allInactive pivot g = Code.

INSTANTIATION IS THE LINKING LANE'S.  Which row is the pivot (d = row 0 for the mask-only / g / h1_padding columns,
d = row 1023 = all-true for the 16 trace columns) and the proof of `FamilyInactiveFacts d Iss Code` for the code's
inactive set are NOT done here.  Here: the facts of `DomainInactive` (as in PivotInstanceTop.DomainInactiveFacts, which
fixes pv = all-true) imply FamilyInactiveFacts at pv = all-true (`of_domain`), and a family with pivot all-false is also
an instance (`of_allFalse`).  `instantiation_false` / `instantiation_last` show at the rational fixture, for both
pivots, that the inactive-set premises (TerminalShape, w26, hz, CountShape, FamilyInactiveFacts, Code.card = 810) are
jointly satisfiable.  Source helper statements; no claim about the Rust source. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeFinal53
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq

/-- GENERIC inactive-set facts of one family: the pivot `pv` is not among the listed inactive rows `Iss`, and the
listed rows together with the pivot are the code's inactive set `Code` (card 810 is a separate hypothesis). -/
structure FamilyInactiveFacts (pv : Fin 10 → Bool) (Iss Code : Finset (Fin 10 → Bool)) : Prop where
  pv_notin : pv ∉ Iss
  insert_pv : insert pv Iss = Code

theorem FamilyInactiveFacts.erase_eq {pv : Fin 10 → Bool} {Iss Code : Finset (Fin 10 → Bool)}
    (h : FamilyInactiveFacts pv Iss Code) : Iss = Code.erase pv := by
  rw [← h.insert_pv, Finset.erase_insert h.pv_notin]

/-- 810 rows in the code's set, pivot among them: 809 listed rows without the pivot. -/
theorem FamilyInactiveFacts.card_iss {pv : Fin 10 → Bool} {Iss Code : Finset (Fin 10 → Bool)}
    (h : FamilyInactiveFacts pv Iss Code) (hcode : Code.card = 810) : Iss.card = 809 := by
  have hm : pv ∈ Code := by rw [← h.insert_pv]; exact Finset.mem_insert_self _ _
  rw [h.erase_eq, Finset.card_erase_of_mem hm, hcode]

/-- (a) hz: the pivot is not among the listed inactive rows. -/
theorem FamilyInactiveFacts.hz {pv : Fin 10 → Bool} {Iss Code : Finset (Fin 10 → Bool)}
    (h : FamilyInactiveFacts pv Iss Code) : pv ∉ Iss := h.pv_notin

/-- The four `DomainInactive` facts (PivotInstanceTop.DomainInactiveFacts, pv = all-true) give the generic facts. -/
theorem FamilyInactiveFacts.of_domain {pv : Fin 10 → Bool} {Iss Code : Finset (Fin 10 → Bool)}
    (h : PTOP.SpecAttemptPivot.DomainInactiveFacts pv Iss Code) : FamilyInactiveFacts pv Iss Code :=
  ⟨h.issued_pivot_notin, h.issued_insert_pivot⟩

/-- ... at the pivot all-true. -/
theorem FamilyInactiveFacts.of_domain_allTrue {pv : Fin 10 → Bool} {Iss Code : Finset (Fin 10 → Bool)}
    (h : PTOP.SpecAttemptPivot.DomainInactiveFacts pv Iss Code) :
    pv = (fun _ => true) ∧ FamilyInactiveFacts (fun _ => true) Iss Code := by
  refine ⟨h.pivotVec_all_true, ?_⟩
  have e := h.pivotVec_all_true
  subst e
  exact FamilyInactiveFacts.of_domain h

/-- The family with pivot all-false (the old convention: row 0 is the pivot, not listed) is also an instance. -/
theorem FamilyInactiveFacts.of_allFalse {Iss Code : Finset (Fin 10 → Bool)}
    (hn : (fun _ => false : Fin 10 → Bool) ∉ Iss) (hi : insert (fun _ => false : Fin 10 → Bool) Iss = Code) :
    FamilyInactiveFacts (fun _ => false) Iss Code := ⟨hn, hi⟩

/-- The facts at pivot all-true carry the DomainInactive four facts back (needs all-false listed). -/
theorem FamilyInactiveFacts.to_domain {Iss Code : Finset (Fin 10 → Bool)}
    (h : FamilyInactiveFacts (fun _ => true) Iss Code) (hf : (fun _ => false : Fin 10 → Bool) ∈ Iss) :
    PTOP.SpecAttemptPivot.DomainInactiveFacts (fun _ => true) Iss Code :=
  ⟨rfl, h.pv_notin, hf, h.insert_pv⟩

section Count
variable (pivot : Fin 10 → Bool)

/-- (b) the count 809 = 810 - 1: `CountShape g` is the card of the listed set WITHOUT the pivot. -/
theorem countShape_of_family {F E Ch : Type} [Field F] [Field E]
    (g : Public F E Ch 10 64 22) {Code : Finset (Fin 10 → Bool)}
    (h : FamilyInactiveFacts pivot g.inactive Code) (hcode : Code.card = 810) : TraceReadsP.CountShape g :=
  ⟨h.card_iss hcode⟩

/-- allInactive pivot g = insert pivot g.inactive is the code's set `Code` (810 rows, pivot included). -/
theorem allInactive_eq_code {F E Ch : Type} [Field F] [Field E]
    (g : Public F E Ch 10 64 22) {Code : Finset (Fin 10 → Bool)}
    (h : FamilyInactiveFacts pivot g.inactive Code) : PTOP.LinkModelPivot.allInactive pivot g = Code := h.insert_pv

theorem card_allInactive {F E Ch : Type} [Field F] [Field E]
    (g : Public F E Ch 10 64 22) {Code : Finset (Fin 10 → Bool)}
    (h : FamilyInactiveFacts pivot g.inactive Code) (hcode : Code.card = 810) :
    (PTOP.LinkModelPivot.allInactive pivot g).card = 810 ∧ g.inactive.card = 809 :=
  ⟨by rw [allInactive_eq_code pivot g h]; exact hcode, h.card_iss hcode⟩

end Count

variable (pivot : Fin 10 → Bool)
open PTOP.ComposeFinal52P
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


set_option hygiene false in
local notation "S52" => I52 pivot g base layout words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
set_option hygiene false in
local notation "R52" => canonicalRep22 base words tower
set_option hygiene false in
local notation "L52" => layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode)
set_option hygiene false in
local notation "T52" => I52 pivot g base L52 words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation



theorem compose_final53 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (ext : E5 ≃ₑ E)
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    -- (X) public-record shape of g (linking lane): the actual L52 is built from these
    (terminalShape : TraceReadsP.TerminalShape pivot g)
    (Code : Finset (Fin 10 → Bool)) (hfacts : FamilyInactiveFacts pivot g.inactive Code) (hcode : Code.card = 810)
    (store : Store) (sigma : ↥(sourceShared35 T52 store) → State)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    -- (I) input validity of the public input
    (guard : sourcePublicCheck publicInput = true)
    -- (X) public-record transcriptions of g
    (w26 : ∀ x, g.w 26 x = 0)
    -- (X) the base-valued trace (witness) columns
    (hpre : pre ∈ typedColumns base)
    -- (X) fixed-domain statements (linking lane), stage-free
    (geometry : GeoPoint52 g base queryPoint) (chart : ChartPoint52 domain queryPoint)
    -- (X) prover-correctness statements
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52 ext queryPoint foldPoint T52 store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g R52 ext queryPoint foldPoint T52 store c))
    (valid : CausalWitness20P.valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52 ext queryPoint foldPoint T52 store)
      (W42 pivot g R52 ext pre index variant queryPoint foldPoint T52 store))
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 T52 store) (JIndex33 (guarded33 T52 store) → State)
        (TRIndex33 (guarded33 T52 store) → State) → ℚ) (fun x => CheckedCut45 T52 store sigma j.val x) ≤ epsChk)
    (observe : Observation31 Pi → Prop) :
    let baseline := mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g R52 ext queryPoint foldPoint T52 store) id (joint42 pivot g base words L52 tower T52 store)
        (publish50 g R52 ext T52 store publish0) (env42 T52 store sigma j) (gates42 T52 store) ())
        retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → Slice38 T52 store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 T52 store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 T52 store sigma t) ≤
      baseline + CallLawPivot.K*(((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsChk) ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 T52 store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 T52 store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 T52 store sigma t) +
      mass (uniform : (Fin 8 → Slice38 T52 store) → ℚ) (BadT38 T52 store sigma) +
      CallLawPivot.K*(((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsChk) :=
  compose_final52 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation data
    publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape hfacts.pv_notin
    (countShape_of_family pivot g hfacts hcode) store sigma publish0 guard w26 hpre geometry chart degree valid epsChk hChk observe



#print axioms FamilyInactiveFacts.erase_eq
#print axioms FamilyInactiveFacts.card_iss
#print axioms FamilyInactiveFacts.hz
#print axioms FamilyInactiveFacts.of_domain
#print axioms FamilyInactiveFacts.of_domain_allTrue
#print axioms FamilyInactiveFacts.of_allFalse
#print axioms FamilyInactiveFacts.to_domain
#print axioms countShape_of_family
#print axioms allInactive_eq_code
#print axioms card_allInactive
#print axioms compose_final53

end PTOP.ComposeFinal53
end
