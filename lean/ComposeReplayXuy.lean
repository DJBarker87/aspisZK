import ComposeReplayXux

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


attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

theorem hmatchX {F E : Type} [Field F] [Field E] [Fintype F]
    (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10)) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State)
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (installed : s = instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)
    {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi) (pv : State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (hpre : pre ∈ typedColumns base)
    (geometry : ∀ (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t → ∀ i : Fin 8,
      (∀ i' : Fin 8, i'.val < i.val → retry31 (attemptFX s store sigma publish0 pv () i'.val (t i'))) →
      attemptFX s store sigma publish0 pv () i.val (t i) =
        stagedInstX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 pv i.val (t i) := by
  intro t nb i hprior
  apply outcome_boolean_extX
  intro f
  let fixed := attachAttemptX s store publish0 pv i.val (t i)
  let probe : Publication → Bool := fun pub => f (fixed pub)
  have prior : ∀ i' : Fin 8, i'.val < i.val → retry31 (attemptF38 s store sigma probe () i'.val (t i')) := by
    intro i' hi
    have h0 : retry31 (dropAttemptX (attemptFX s store sigma publish0 pv () i'.val (t i'))) := by
      have drops (o : Outcome31 (Pi × List (Bytes × State))) : dropAttemptX o = mapOutcomeX Prod.fst o := by
        cases o with
        | inl e => rfl
        | inr o => cases o <;> rfl
      rw [drops]
      exact (retry_mapX Prod.fst _).mpr (hprior i' hi)
    rw [attemptFX_projection] at h0
    exact (attempt_retry_independentX s store sigma publish0 probe i'.val (t i')).mp h0
  have matched := hmatch50_inst pivot s store sigma g base words rep ext layout tower pre index variant terminal
    allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
    installed probe guard precheck c2width terminalShape w26 addLaw hpre geometry chart baseLimb t nb i prior
  have left : mapOutcomeX f (attemptFX s store sigma publish0 pv () i.val (t i)) =
      attemptF38 s store sigma probe () i.val (t i) := by
    unfold attemptFX attemptF38
    exact att_mapX f fixed _
  have right : mapOutcomeX f (stagedInstX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 pv i.val (t i)) =
    stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma probe i.val (t i) := by
    rw [stagedInstX_fixedX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 pv i.val (t i)]
    exact stagedInst50_mapX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma fixed f i.val (t i)
  exact left.trans (matched.trans right.symm)

#print axioms hmatchX
end PTOP.ComposeReplayX
end
