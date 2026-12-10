import ComposeFinalV
import HvzkNoPole46
/- HVZK pin step 3b: `compose_final52V_gen` / `compose_final52V` / `compose_finalV` with the stop slot `K * epsChk` (no `4096 * fibre45 / 2^256` pole constant).  The pole event is empty (`poleTC45_false`, `poleV_false`) and the executed stop is a checked cut (`stop_bound_execV_nopole`).  NEW file; no existing file edited. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.HvzkNoPoleFinal46
open PTOP.ComposeFinalV
open PTOP.HvzkNoPole46
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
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
open PTOP.ComposeReadback50P PTOP.ComposeReadback50V PTOP.ComposeModelV PTOP.ComposeStopV PTOP.ComposeFinal52P PTOP.ComposeFinal53 PTOP.CallLaw31V PTOP.ComposeStaged32V PTOP.CausalWitness20V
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

section GenV

set_option hygiene false in
local notation "S52" => I52 pivot g base layout words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
set_option hygiene false in
local notation "R52" => canonicalRep22 base words tower

theorem compose_final52V_gen_nopole {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (store : Store) (sigma : ↥(sourceShared35 S52 store) → State)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    -- (I) input validity of the public input
    (guard : sourcePublicCheck publicInput = true)
    -- (X) public-record transcriptions of g
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    -- (X) the base-valued trace (witness) columns
    (hpre : pre ∈ typedColumns base)
    -- (X) fixed-domain statements (linking lane), stage-free
    (geometry : GeoPoint52 g base queryPoint) (chart : ChartPoint52 domain queryPoint)
    -- (X) prover-correctness statements
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52 ext queryPoint foldPoint S52 store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g R52 ext queryPoint foldPoint S52 store c))
    (valid : CausalWitness20V.validClear pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52 ext queryPoint foldPoint S52 store)
      (fun tc => ¬ poleV S52 store R52 pre index variant tc)
      (W42 pivot g R52 ext pre index variant queryPoint foldPoint S52 store))
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 S52 store) (JIndex33 (guarded33 S52 store) → State)
        (TRIndex33 (guarded33 S52 store) → State) → ℚ) (fun x => CheckedCut45 S52 store sigma j.val x) ≤ epsChk)
    (observe : Observation31 Pi → Prop) :
    let baseline := mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g R52 ext queryPoint foldPoint S52 store) id (joint42 pivot g base words layout tower S52 store)
        (publish50 g R52 ext S52 store publish0) (env42 S52 store sigma j) (gates42 S52 store) ())
        retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → Slice38 S52 store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 S52 store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 S52 store sigma t) ≤
      baseline + CallLawPivot.K*epsChk ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 S52 store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 S52 store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 S52 store sigma t) +
      mass (uniform : (Fin 8 → Slice38 S52 store) → ℚ) (BadT38 S52 store sigma) +
      CallLawPivot.K*epsChk := by
  have hH : (S52).helper = helper23 pivot g layout R52 pre index variant := rfl
  have precheck : publicPrecheck21 (S52) = true :=
    precheck52 pivot g base layout words tower R52 ext pre index variant terminal data publicInput history domain
      queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation guard
  have c2 := c2width52 pivot g base layout words tower R52 ext pre index variant terminal data publicInput history domain
      queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
  have hChk0 : 0 ≤ epsChk := le_trans (mass_nonneg _ (fun _ => by unfold uniform; positivity) _) (hChk 0)
  have hpole : mass (uniform : Slice38 (S52) store → ℚ) (fun x => poleV (S52) store R52 pre index variant x.1) ≤
      epsChk := by
    have h0 : mass (uniform : Slice38 (S52) store → ℚ) (fun x => poleV (S52) store R52 pre index variant x.1) = 0 := by
      have : (fun x : Slice38 (S52) store => poleV (S52) store R52 pre index variant x.1) = fun _ => False :=
        funext fun x => propext ⟨fun h => poleV_false (S52) store R52 pre index variant x.1 h, False.elim⟩
      rw [this]; simp [mass]
    rw [h0]; exact hChk0
  have bound := stop_bound_execV_nopole (S52) store sigma publish0 R52 pre index variant
    (helper_pole46 pivot (S52) g layout R52 pre index variant hH) guard precheck c2 epsChk hChk
  have geometry' : ∀ (t : Fin 8 → Slice38 (S52) store) (G : Glob38 (S52) store sigma (rhoT38 (S52) store t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 (S52) store (cut38 store) (replay38 (S52) store G.g) sigma)
        (attemptInput27 (sourceHash35 (S52) store (cut38 store) (replay38 (S52) store G.g) sigma) (S52) r.index usedStore)
        (attemptData7 (backbone21 (S52)).data r.index usedStore) pub),
      geoBase base (challengeOf22 g R52 ext queryPoint foldPoint q.received) := by
    intro t G r hr pub hp usedStore q
    exact geometry_of_point52 g base R52 ext queryPoint foldPoint geometry q.received
      (fun q0 hq0 => (queries_bound49 _ _ _ _ _ q q0 hq0).1)
  have chart' : ∀ (t : Fin 8 → Slice38 (S52) store) (G : Glob38 (S52) store sigma (rhoT38 (S52) store t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 (S52) store (cut38 store) (replay38 (S52) store G.g) sigma)
        (attemptInput27 (sourceHash35 (S52) store (cut38 store) (replay38 (S52) store G.g) sigma) (S52) r.index usedStore)
        (attemptData7 (backbone21 (S52)).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g R52 ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g R52 ext queryPoint foldPoint q.received).cy i) k := by
    intro t G r hr pub hp usedStore q
    exact chart_of_point52 g R52 ext domain queryPoint foldPoint chart q.received
      (fun q0 hq0 => (queries_bound49 _ _ _ _ _ q q0 hq0).1)
  exact approx_modelV pivot g base words R52 ext layout tower pre index variant terminal queryPoint foldPoint hpre
    (S52) store sigma publish0 (aTyped52 base) degree precheck _ valid bound hpole
    (hmatch50_inst pivot (S52) store sigma g base words R52 ext layout tower pre index variant terminal allocateWeights
      allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 rfl
      publish0 guard precheck c2 terminalShape w26 (addLaw52 base words tower) hpre geometry' chart'
      (baseLimb52 base words tower)) observe


#print axioms compose_final52V_gen_nopole
end GenV

section FinV

set_option hygiene false in
local notation "S52d" => I52 pivot g base layout words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
set_option hygiene false in
local notation "R52d" => canonicalRep22 base words tower
set_option hygiene false in
local notation "L52d" => layout25 pivot g terminalShape.toSelectedShape.toPublicShape hz hc
set_option hygiene false in
local notation "T52d" => I52 pivot g base L52d words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
/-- (the layout-generic statement is `compose_final52V_gen` of ComposeFinal52cP) -/
theorem compose_final52V_nopole {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (ext : E5 ≃ₑ E)
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    -- (X) public-record shape of g (linking lane): the actual L52d is built from these
    (terminalShape : TraceReadsP.TerminalShape pivot g) (hz : pivot ∉ g.inactive) (hc : TraceReadsP.CountShape g)
    (store : Store) (sigma : ↥(sourceShared35 T52d store) → State)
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
      (issued42 g R52d ext queryPoint foldPoint T52d store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g R52d ext queryPoint foldPoint T52d store c))
    (valid : CausalWitness20V.validClear pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52d ext queryPoint foldPoint T52d store)
      (fun tc => ¬ poleV T52d store R52d pre index variant tc)
      (W42 pivot g R52d ext pre index variant queryPoint foldPoint T52d store))
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 T52d store) (JIndex33 (guarded33 T52d store) → State)
        (TRIndex33 (guarded33 T52d store) → State) → ℚ) (fun x => CheckedCut45 T52d store sigma j.val x) ≤ epsChk)
    (observe : Observation31 Pi → Prop) :
    let baseline := mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g R52d ext queryPoint foldPoint T52d store) id (joint42 pivot g base words L52d tower T52d store)
        (publish50 g R52d ext T52d store publish0) (env42 T52d store sigma j) (gates42 T52d store) ())
        retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → Slice38 T52d store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 T52d store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 T52d store sigma t) ≤
      baseline + CallLawPivot.K*epsChk ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 T52d store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 T52d store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 T52d store sigma t) +
      mass (uniform : (Fin 8 → Slice38 T52d store) → ℚ) (BadT38 T52d store sigma) +
      CallLawPivot.K*epsChk :=
  compose_final52V_gen_nopole pivot g base words ext L52d tower pre index variant terminal allocateWeights allocateEvaluation data
    publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 store sigma publish0 guard terminalShape
    w26 hpre geometry chart degree valid epsChk hChk observe



#print axioms compose_final52V_nopole
end FinV

section Fin53V
set_option hygiene false in
local notation "S52e" => I52 pivot g base layout words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
set_option hygiene false in
local notation "R52e" => canonicalRep22 base words tower
set_option hygiene false in
local notation "L52e" => layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode)
set_option hygiene false in
local notation "T52e" => I52 pivot g base L52e words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation



theorem compose_finalV_nopole {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (ext : E5 ≃ₑ E)
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    -- (X) public-record shape of g (linking lane): the actual L52e is built from these
    (terminalShape : TraceReadsP.TerminalShape pivot g)
    (Code : Finset (Fin 10 → Bool)) (hfacts : FamilyInactiveFacts pivot g.inactive Code) (hcode : Code.card = 810)
    (store : Store) (sigma : ↥(sourceShared35 T52e store) → State)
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
      (issued42 g R52e ext queryPoint foldPoint T52e store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g R52e ext queryPoint foldPoint T52e store c))
    (valid : CausalWitness20V.validClear pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52e ext queryPoint foldPoint T52e store)
      (fun tc => ¬ poleV T52e store R52e pre index variant tc)
      (W42 pivot g R52e ext pre index variant queryPoint foldPoint T52e store))
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 T52e store) (JIndex33 (guarded33 T52e store) → State)
        (TRIndex33 (guarded33 T52e store) → State) → ℚ) (fun x => CheckedCut45 T52e store sigma j.val x) ≤ epsChk)
    (observe : Observation31 Pi → Prop) :
    let baseline := mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g R52e ext queryPoint foldPoint T52e store) id (joint42 pivot g base words L52e tower T52e store)
        (publish50 g R52e ext T52e store publish0) (env42 T52e store sigma j) (gates42 T52e store) ())
        retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → Slice38 T52e store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 T52e store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 T52e store sigma t) ≤
      baseline + CallLawPivot.K*epsChk ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 T52e store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 T52e store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 T52e store sigma t) +
      mass (uniform : (Fin 8 → Slice38 T52e store) → ℚ) (BadT38 T52e store sigma) +
      CallLawPivot.K*epsChk :=
  compose_final52V_nopole pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation data
    publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape hfacts.pv_notin
    (countShape_of_family pivot g hfacts hcode) store sigma publish0 guard w26 hpre geometry chart degree valid epsChk hChk observe




#print axioms compose_finalV_nopole
end Fin53V

end PTOP.HvzkNoPoleFinal46
end
