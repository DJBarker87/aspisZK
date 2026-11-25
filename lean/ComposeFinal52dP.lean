import ComposeFinal52cP
/- Pass 36 pivot port of lean/ComposeFinal52d.lean (sha256 8c03089e11278976): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-fifth pass (ComposeFinal52dP).  NEW file; imports ComposeFinal52cP only; no existing file edited.
compose_final52: compose_final52_gen pivot (ComposeFinal52cP) with the layout argument replaced by the actual linking layout
layout25 pivot (ComposeArithmetic25P), which is built from three public statements about g (PublicShape from TerminalShape,
zero-row exclusion hz, count shape hc).  ADDED premises: hz, hc.  REMOVED: the free layout structure. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeFinal52P
variable (pivot : Fin 10 → Bool)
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
local notation "L52" => layout25 pivot g terminalShape.toSelectedShape.toPublicShape hz hc
set_option hygiene false in
local notation "T52" => I52 pivot g base L52 words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation


/-- (the layout-generic statement is `compose_final52_gen` of ComposeFinal52cP) -/
theorem compose_final52 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (ext : E5 ≃ₑ E)
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    -- (X) public-record shape of g (linking lane): the actual L52 is built from these
    (terminalShape : TraceReadsP.TerminalShape pivot g) (hz : pivot ∉ g.inactive) (hc : TraceReadsP.CountShape g)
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
  compose_final52_gen pivot g base words ext L52 tower pre index variant terminal allocateWeights allocateEvaluation data
    publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 store sigma publish0 guard terminalShape
    w26 hpre geometry chart degree valid epsChk hChk observe


#print axioms compose_final52

/-- K and the probability slot, written out. -/
theorem slot52 : CallLawPivot.K = 8 ∧ (256^32 : ℕ) = 2^256 := ⟨rfl, by norm_num⟩

#print axioms slot52

/-- Satisfiability evidence for the g-premises at the rational fixture (NOT at a finite field: the fixture has no
Fintype F, so it does not host compose_final52 itself).  GENERIC in the pivot: the only premise is `hpi`, that the
pivot is a row of the code's 810-row inactive set (ADDED over the old statement, where the pivot was the fixed
all-false row).  Proved for both pivots below: `fixture_g52_false` (pivot = physicalRow 0 = all-false) and
`fixture_g52_last` (pivot = lastRow = physicalRow 1023 = all-true). -/
theorem fixture_g52 (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) :
    TraceReadsP.TerminalShape pivot (TracePhysFixtureP.pub pivot) ∧ (∀ x, (TracePhysFixtureP.pub pivot).w 26 x = 0) ∧
    pivot ∉ (TracePhysFixtureP.pub pivot).inactive ∧ TraceReadsP.CountShape (TracePhysFixtureP.pub pivot) :=
  ⟨TracePhysFixtureP.terminal_shape pivot hpi, fun _ => rfl, TracePhysFixtureP.zero_excluded pivot,
    TracePhysFixtureP.count_shape pivot hpi⟩

theorem fixture_g52_false :
    TraceReadsP.TerminalShape (TraceModelP.physicalRow 0) (TracePhysFixtureP.pub (TraceModelP.physicalRow 0)) ∧
    (∀ x, (TracePhysFixtureP.pub (TraceModelP.physicalRow 0)).w 26 x = 0) ∧
    TraceModelP.physicalRow 0 ∉ (TracePhysFixtureP.pub (TraceModelP.physicalRow 0)).inactive ∧
    TraceReadsP.CountShape (TracePhysFixtureP.pub (TraceModelP.physicalRow 0)) :=
  fixture_g52 _ TraceLayoutFixtureP.zero_image

theorem fixture_g52_last :
    TraceReadsP.TerminalShape TraceModelP.lastRow (TracePhysFixtureP.pub TraceModelP.lastRow) ∧
    (∀ x, (TracePhysFixtureP.pub TraceModelP.lastRow).w 26 x = 0) ∧
    TraceModelP.lastRow ∉ (TracePhysFixtureP.pub TraceModelP.lastRow).inactive ∧
    TraceReadsP.CountShape (TracePhysFixtureP.pub TraceModelP.lastRow) :=
  fixture_g52 _ TraceLayoutFixtureP.last_image

#print axioms fixture_g52
#print axioms fixture_g52_false
#print axioms fixture_g52_last

end PTOP.ComposeFinal52P
end
