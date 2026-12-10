import ComposeFinalWq
import HvzkNoPole46

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


open PTOP.CallLaw31V

open PTOP.ComposeStopV PTOP.CausalWitness20V PTOP.ComposeStaged32V
attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

open PTOP.CallNearV

open PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeFinalV PTOP.ComposeFinal52P PTOP.ComposeStopV PTOP.ComposeModelV
set_option hygiene false in
local notation "S52" => I52 pivot g base layout words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
set_option hygiene false in
local notation "R52" => canonicalRep22 base words tower

theorem compose_finalW_raw_gen_np {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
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
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi) (pv : State)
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
    (valid : PTOP.ComposeFinalW.validCov pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52 ext queryPoint foldPoint S52 store)
      (CovPrefix37 S52 store) (fun tc => ¬ poleTC45 S52 store R52 pre index variant tc)
      (W42 pivot g R52 ext pre index variant queryPoint foldPoint S52 store))
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 S52 store) (JIndex33 (guarded33 S52 store) → State)
        (TRIndex33 (guarded33 S52 store) → State) → ℚ) (fun x => CheckedCut45 S52 store sigma j.val x) ≤ epsChk)
    (observe : Observation31 (Pi × List (Bytes × State)) → Prop) :
    let v := fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g R52 ext queryPoint foldPoint (S52) store) id (joint42 pivot g base words layout tower (S52) store)
        (finitePublishX g R52 ext (S52) store publish0 pv j) (env42 (S52) store sigma j) (gates42 (S52) store) ()
    let baseline := mass (callLaw31 v retry31 8 0) (fun z => observe (mapObservationX Subtype.val (modelOutput31 z)))
    mass (uniform : (Fin 8 → Slice38 (S52) store) → ℚ)
      (fun t => observe (modelOutput31 (call31 (attemptFX (S52) store sigma publish0 pv ()) retry31 8 0 t)) ∧
        ¬ BadT38 (S52) store sigma t) ≤ baseline + CallLawPivot.K*epsChk ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 (S52) store) → ℚ)
      (fun t => observe (modelOutput31 (call31 (attemptFX (S52) store sigma publish0 pv ()) retry31 8 0 t)) ∧
        ¬ BadT38 (S52) store sigma t) + mass (uniform : (Fin 8 → Slice38 (S52) store) → ℚ) (BadT38 (S52) store sigma) + CallLawPivot.K*epsChk := by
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
        funext fun x => propext ⟨fun h => PTOP.HvzkNoPole46.poleV_false (S52) store R52 pre index variant x.1 h, False.elim⟩
      rw [this]; simp [mass]
    rw [h0]; exact hChk0
  have bound := PTOP.HvzkNoPole46.stop_bound_execV_nopole (S52) store sigma publish0 R52 pre index variant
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
  have hmodel := finite_modelW pivot g base words R52 ext layout tower pre index variant terminal queryPoint foldPoint hpre
    (S52) store sigma publish0 pv (aTyped52 base) degree precheck _ valid bound hpole
    (finite_matchX pivot (S52) store sigma g base words R52 ext layout tower pre index variant terminal allocateWeights
      allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 rfl
      publish0 pv guard precheck c2 terminalShape w26 (addLaw52 base words tower) hpre geometry' chart'
      (baseLimb52 base words tower)) (fun o => observe (mapObservationX Subtype.val o))
  have hevent : (fun t : Fin 8 → Slice38 (S52) store =>
      observe (mapObservationX Subtype.val (modelOutput31 (call31
        (finiteAttemptX g R52 ext (S52) store sigma publish0 pv) retry31 8 0 t))) ∧ ¬ BadT38 (S52) store sigma t) =
    (fun t => observe (modelOutput31 (call31 (attemptFX (S52) store sigma publish0 pv ()) retry31 8 0 t)) ∧
      ¬ BadT38 (S52) store sigma t) := by
    funext t
    apply propext
    by_cases hb : BadT38 (S52) store sigma t
    · simp [hb]
    · have hv := finiteCall_valueX pivot g base words R52 ext layout tower pre index variant terminal queryPoint foldPoint hpre
        (S52) store sigma publish0 pv
        (hmatchX pivot (S52) store sigma g base words R52 ext layout tower pre index variant terminal allocateWeights
          allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 rfl
          publish0 pv guard precheck c2 terminalShape w26 (addLaw52 base words tower) hpre geometry' chart'
          (baseLimb52 base words tower)) t hb
      simp only [not_false_eq_true, and_true, hb]
      rw [hv]
  rw [hevent] at hmodel
  exact hmodel

#print axioms compose_finalW_raw_gen_np
end PTOP.ComposeReplayX
end
