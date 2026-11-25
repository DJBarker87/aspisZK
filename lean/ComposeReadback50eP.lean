import ComposeReadback50dP
import ComposeStop46P
/- Pass 36 pivot port of lean/ComposeReadback50e.lean (sha256 085c798b65eca866): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-fourth pass (ComposeReadback50eP).  NEW file; imports ComposeReadback50dP only; no existing file edited.
(5)-(6) hmatch50_inst pivot (executed attempt, off BadT38, NO PubDet premise) and the consumer statements with publish50 in place
of publish42: approx_core50 pivot, approx_model50, stop_final50.  The proofs are those of staged_off_stop43 pivot, instCall44,
near_noEnter47 pivot, approx_tail47, approx_model46, hmatch46_inst, approx_model49 and stop_final49 with the publication map
replaced; nothing else is changed.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReadback50P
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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv




/-! DROPPED QUANTIFICATION, stated (as old_imp_new46 did for the stop bound).  PubDet42 quantified over ALL pairs of single-attempt
runs on constant tapes (PubIs42 k x pub), including slices that lie in no collision-free global run and slices whose
attempt is never executed.  It is replaced, not proved: publish50 is an explicit function of the TC slice, the TR slice and
the decoded records, and publish50_eq pivot (ComposeReadback50cP) is proved only for the receipts of a Glob38 run (collision-free,
guard, precheck, c2width).  No consumer needs more: (i) approx_core50 pivot / approx_model50 pivot take `hmatch46` only in the form
"off BadT38, at an attempt i whose predecessors all refuse", and use it only through call_congr_reach43 and the transfer
`trans` of approx_core50 pivot, both of which consume the equality at an EXECUTED attempt of a tape off BadT38; (ii)
hmatch50_inst pivot builds that equality from exists_receipt43 (the receipt of the executed attempt in the global run G built
from the tape) and staged_match50 pivot, whose publication exit is publish50_eq pivot at that receipt.  Slices of attempts that are
not executed, and slices of tapes in BadT38 (CollEv38), never occur in these statements. -/
section Consumer50
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

section Inst50
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
  {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
  (publish0 : PVSim.Causal.Publication → Pi)

theorem staged_off_stop50 (j : Nat) (x : Slice38 s store) (safe : ¬ StopCut43 s store sigma j x) :
    stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 j x =
    publicStagedAttempt32 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
      (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ()
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
      (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) x := by
  apply off_stop43 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ()
    (arith42 s store sigma j (F := F) (n := 10))
    (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
    (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
    (fun x => StopCut43 s store sigma j x) _ x safe
  intro t ht
  funext site
  by_contra hne
  exact ht ⟨site, hne⟩

/-- The staged call of the instance at fuel 8, index 0. -/
def instCall50 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi) (t : Fin 8 → Slice38 s store) :
    CallLawPivot.Publication (Outcome31 Pi) 8 :=
  stagedCall32 (fun (pc : Unit) j => stagedAttempt32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0)
        ((fun j => env42 s store sigma j) j) ((fun _ => gates42 s store) j) pc
        ((fun j => arith42 s store sigma j (F := F) (n := 10)) j)
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
        (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)) () 8 0 t

/-- The public baseline law of the instance call. -/
def baseLaw50 : CallLawPivot.Publication (Outcome31 Pi) 8 → ℚ :=
  callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ())
    retry31 8 0

theorem env0_50 : (env42 s store sigma 0).prelude () = environment31 (s.data 0).coins (s.data 0).available store := rfl

/-- If attempt 0 hits an entropy / reservation terminal, EVERY tape yields that terminal as the whole call. -/
theorem call_env_const50 (tag : Terminal21)
    (he : environment31 (s.data 0).coins (s.data 0).available store = some tag)
    (t : Fin 8 → Slice38 s store) :
    instCall50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 t = some (0, Sum.inl tag) := by
  unfold instCall50 stagedCall32
  have h0 : stagedAttempt32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0)
        (env42 s store sigma 0) (gates42 s store) ()
        (arith42 s store sigma 0 (F := F) (n := 10))
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
        (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) (t 0) = Sum.inl tag := by
    simp only [stagedAttempt32, env0_50, he, Option.elim_some]
  exact call_terminal31 (fun j x => stagedAttempt32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0)
        (env42 s store sigma j) (gates42 s store) ()
        (arith42 s store sigma j (F := F) (n := 10))
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
        (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) x) 7 0 t tag h0

/-- In the non-entering case the instance call law equals the public baseline law (both the point mass). -/
theorem near_noEnter50
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint s store c))
    (valid : CausalWitness20P.valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store))
    (tag : Terminal21)
    (he : environment31 (s.data 0).coins (s.data 0).available store = some tag) :
    push (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (instCall50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0) =
    baseLaw50 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0 := by
  have hlaw := attemptLaw_env47 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish50 g rep ext s store publish0) aTyped degree
    (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
    (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) valid
    (env42 s store sigma 0) (gates42 s store) () tag (by rw [env0_50]; exact he)
  unfold baseLaw50
  have e8 : callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ())
    retry31 8 0 =
    callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ())
    retry31 (7+1) 0 := rfl
  rw [e8, callLaw_const47 _ tag hlaw 7]
  exact push_const47 _ _ (fun t => call_env_const50 pivot g base words rep ext layout tower pre index variant terminal
    queryPoint foldPoint hpre s store sigma publish0 tag he t)

/-- The tail of approx_model44, from a Near statement for the instance call. -/
theorem approx_tail50
    (eps : ℚ)
    (h2 : Near (push (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (instCall50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0))
      (baseLaw50 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0)
      (((8:Nat):ℚ)*eps))
    (hmatch : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      call31 (attemptF38 s store sigma publish0 ()) retry31 8 0 t =
      call31 (fun j => stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint
        foldPoint hpre s store sigma publish0 j) retry31 8 0 t)
    (observe : Observation31 Pi → Prop) :
    mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) ≤
      mass (baseLaw50 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0)
        (fun z => observe (modelOutput31 z)) + CallLawPivot.K*eps ∧
    mass (baseLaw50 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0)
        (fun z => observe (modelOutput31 z)) ≤
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
          ¬ BadT38 s store sigma t) +
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) + CallLawPivot.K*eps := by
  have hh := h2 (fun z => observe (modelOutput31 z))
  rw [push_event] at hh
  have hK : (CallLawPivot.K : ℚ) = ((8:Nat):ℚ) := by norm_num [CallLawPivot.K]
  have hu : ∀ x : Fin 8 → Slice38 s store, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) x := fun _ => by
    unfold uniform; positivity
  obtain ⟨h2a, h2b⟩ := abs_le.mp hh
  have := killed_pair44 (uniform : (Fin 8 → Slice38 s store) → ℚ) hu
    (fun t => modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t))
    (fun t => modelOutput31 (instCall50 pivot g base words rep ext layout tower pre index variant terminal
      queryPoint foldPoint hpre s store sigma publish0 t))
    (BadT38 s store sigma) (fun t nb => congrArg modelOutput31 (hmatch t nb)) observe
    (mass (baseLaw50 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0)
        (fun z => observe (modelOutput31 z))) (((8:Nat):ℚ)*eps)
    (by linarith) (by linarith)
  rw [hK]
  exact this

end Inst50

/-- Same conclusion as `approx_model44` (ComposeInstance44P), with `bound : StopBound43 ... eps 0 8` replaced by the
executed form `StopBoundExec46` and the whole-call `hmatch` replaced by its per-executed-attempt form `hmatch46`
(the hypothesis of call_congr_reach43 inside call_match43 pivot).  BadT38 is NOT charged again: the stop mass is taken OFF
BadT38, and the collision mass appears only in the lower inequality exactly as in approx_model44. -/
theorem approx_core50 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi)
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint s store c))
    (balanced : ∀ p q, Nat.card {t // joint42 pivot g base words layout tower s store t = some p} =
      Nat.card {t // joint42 pivot g base words layout tower s store t = some q})
    (eps : ℚ)
    (valid : CausalWitness20P.valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store))
    (bound : StopBoundExec46 s store sigma publish0 eps)
    (hmatch46 : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t → ∀ i : Fin 8,
      (∀ i' : Fin 8, i'.val < i.val → retry31 (attemptF38 s store sigma publish0 () i'.val (t i'))) →
      attemptF38 s store sigma publish0 () i.val (t i) =
        stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 i.val (t i))
    (observe : Observation31 Pi → Prop) :
    let baseline := mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ())
        retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) ≤ baseline + CallLawPivot.K*eps ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) +
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) + CallLawPivot.K*eps := by
  intro baseline
  let f : Nat → Slice38 s store → Outcome31 Pi := fun j =>
    stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 j
  let gP : Nat → Slice38 s store → Outcome31 Pi := fun j =>
    publicStagedAttempt32 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
      (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ()
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
      (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
  let fN : Nat → Slice38 s store → Outcome31 Pi := fun j => attemptF38 s store sigma publish0 () j
  have hw : ∀ t, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) t := fun _ => by unfold uniform; positivity
  have hK : (CallLawPivot.K : ℚ) = 8 := by norm_num [CallLawPivot.K]
  -- (A) retries transfer from the staged attempts to the native ones, off BadT38
  have trans : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t → ∀ i : Nat, ∀ hi8 : i ≤ 8,
      (∀ i' (hi' : i' < i), retry31 (f i' (t ⟨i', by omega⟩))) →
      ∀ i' (hi' : i' < i), retry31 (fN i' (t ⟨i', by omega⟩)) := by
    intro t nb i
    induction i with
    | zero => intro _ _ i' hi'; omega
    | succ i ih =>
      intro hi8 hpr i' hi'
      have ih' := ih (by omega) (fun i' hi' => hpr i' (by omega))
      have heq : fN i (t ⟨i, by omega⟩) = f i (t ⟨i, by omega⟩) :=
        hmatch46 t nb ⟨i, by omega⟩ (fun i'' hi'' => ih' i''.val hi'')
      by_cases h : i' = i
      · subst h
        exact Eq.mpr (congrArg retry31 heq) (hpr i' (by omega))
      · exact ih' i' (by omega)
  -- (B) native call = staged call off BadT38
  have hnat : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      call31 fN retry31 8 0 t = call31 f retry31 8 0 t := by
    intro t nb
    apply call_congr_reach43 fN f retry31 8 0 t
    intro i hi hpr
    have := hmatch46 t nb ⟨i, hi⟩ (fun i' hi' => by
      have := hpr i'.val hi'
      simpa only [Nat.zero_add] using this)
    simpa only [Nat.zero_add] using this
  -- (C) staged call = public call off BadT38 and off the executed stop event
  have hpub : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      (¬ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t) →
      call31 f retry31 8 0 t = call31 gP retry31 8 0 t := by
    intro t nb nE
    apply call_congr_reach43 f gP retry31 8 0 t
    intro i hi hpr
    have hpr' : ∀ i' (hi' : i' < i), retry31 (f i' (t ⟨i', by omega⟩)) := fun i' hi' => by
      have := hpr i' hi'
      simpa only [Nat.zero_add] using this
    have hn := trans t nb i (by omega) hpr'
    have hnot : ¬ StopCut43 s store sigma i (t ⟨i, hi⟩) := fun hs =>
      nE ⟨⟨i, hi⟩, fun i2 hi2 => hn i2.val hi2, hs⟩
    have := staged_off_stop50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 i (t ⟨i, hi⟩) hnot
    simpa only [Nat.zero_add] using this
  -- (D) the baseline is the observation of the public call
  have hbase : baseline = mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (call31 gP retry31 8 0 t))) := by
    have laws : (fun j => push (uniform : Slice38 s store → ℚ) (gP j)) =
        (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
          (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
          (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
          (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ()) := by
      funext j
      exact attempt_public_law32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0) aTyped degree balanced
        (env42 s store sigma j) (gates42 s store) ()
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
        (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) valid
    have e1 := call_product31 gP retry31 8 0
    rw [laws] at e1
    show mass (callLaw31 _ retry31 8 0) _ = _
    rw [← e1]
    exact push_event _ _ _
  -- (E) the executed stop event off BadT38 has mass at most 8 eps
  have hE : mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => ¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t) ≤ 8 * eps := by
    calc _ ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => ∃ j : Fin 8, ¬ BadT38 s store sigma t ∧ ExecStop46 s store sigma publish0 j t) :=
          mass_mono _ hw (fun t ht => by obtain ⟨hb, j, hj⟩ := ht; exact ⟨j, hb, hj⟩)
      _ ≤ ∑ j : Fin 8, mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => ¬ BadT38 s store sigma t ∧ ExecStop46 s store sigma publish0 j t) :=
          mass_exists_le _ hw _
      _ ≤ ∑ _j : Fin 8, eps := Finset.sum_le_sum (fun j _ => bound j)
      _ = 8 * eps := by simp
  have hN : ∀ t, modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t) =
      modelOutput31 (call31 fN retry31 8 0 t) := fun t => rfl
  have hEq : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      (¬ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t) →
      call31 fN retry31 8 0 t = call31 gP retry31 8 0 t := fun t nb nE =>
    (hnat t nb).trans (hpub t nb nE)
  rw [hK]
  constructor
  · rw [hbase]
    calc _ ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => (observe (modelOutput31 (call31 gP retry31 8 0 t))) ∨
            (¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t)) := by
          refine mass_mono _ hw (fun t ht => ?_)
          by_cases hE' : ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t
          · exact Or.inr ⟨ht.2, hE'⟩
          · left
            have := hEq t ht.2 hE'
            have h1 := ht.1
            rw [hN t, this] at h1
            exact h1
      _ ≤ _ + _ := mass_union _ hw _ _
      _ ≤ _ := by linarith
  · rw [hbase]
    have h2 : mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => observe (modelOutput31 (call31 gP retry31 8 0 t))) ≤
        mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => (observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
            ¬ BadT38 s store sigma t) ∨ BadT38 s store sigma t ∨
            (¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t)) := by
      refine mass_mono _ hw (fun t ht => ?_)
      by_cases hb : BadT38 s store sigma t
      · exact Or.inr (Or.inl hb)
      · by_cases hE' : ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t
        · exact Or.inr (Or.inr ⟨hb, hE'⟩)
        · left
          refine ⟨?_, hb⟩
          rw [hN t, hEq t hb hE']
          exact ht
    have h3 := mass_union (uniform : (Fin 8 → Slice38 s store) → ℚ) hw
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t)
      (fun t => BadT38 s store sigma t ∨
        (¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t))
    have h4 := mass_union (uniform : (Fin 8 → Slice38 s store) → ℚ) hw
      (fun t => BadT38 s store sigma t)
      (fun t => ¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t)
    linarith

end Consumer50

section Match50
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P
local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

set_option maxRecDepth 16384 in
/-- `hmatch46` of approx_core50, from the premises of call_match_offBad43 (the call-level match off BadT38).  The proof
is the body of call_match43 pivot at ONE executed attempt: exists_receipt43 gives the receipt of the executed attempt i in
the collision-free global run G, and staged_match50 pivot gives the equality at that receipt. -/
theorem hmatch50_inst {F E : Type} [Field F] [Field E] [Fintype F]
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
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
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
      (∀ i' : Fin 8, i'.val < i.val → retry31 (attemptF38 s store sigma publish0 () i'.val (t i'))) →
      attemptF38 s store sigma publish0 () i.val (t i) =
        stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 i.val (t i) := by
  intro t nb i hpre'
  obtain ⟨g0, hg0⟩ := guarded_total38 s store (DR (rhoT38 s store t)) sigma
  have hc : ¬ CollEv38 (kfn38 s store) g0.evs := fun hc => nb ⟨g0, hg0, hc⟩
  let G : Glob38 s store sigma (rhoT38 s store t) := ⟨g0, hg0, guard, precheck, c2width, hc⟩
  have hprev : ∀ i', i' < i.val → ∃ why,
      (iaOut38 s store sigma (rhoT38 s store t) i' (stAt38 s store (dig38 s store sigma) i')).outcome =
        .refused why := by
    intro i' hi'
    have hi8 : i' < 8 := by have := i.isLt; omega
    have h1 := hpre' ⟨i', hi8⟩ hi'
    have e := ia_slice38 s store sigma publish0 t ⟨i', hi8⟩
    unfold iaModel38 at e
    exact retry_att31_43 publish0 _ (Eq.mp (congrArg retry31 e.symm) h1)
  obtain ⟨r, member, hri⟩ := exists_receipt43 G i.val i.isLt hprev
  obtain ⟨hk, heq⟩ := staged_match50 pivot s store sigma g base words rep ext layout tower pre index variant terminal
    allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard
    guard4 installed publish0 t G r member terminalShape w26 addLaw hpre
    (fun pub h => geometry t G r member pub h) (fun pub h => chart t G r member pub h) baseLimb
  have key : ∀ (m : Nat) (hm : m < 8), m = i.val →
      attemptF38 s store sigma publish0 () m (t ⟨m,hm⟩) =
        stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 m (t ⟨m,hm⟩) →
      attemptF38 s store sigma publish0 () i.val (t i) =
        stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 i.val (t i) := by
    intro m hm e h
    have : (⟨m, hm⟩ : Fin 8) = i := Fin.ext e
    subst this
    exact h
  exact key r.index hk hri heq

end Match50

section Plug50
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

theorem approx_model50 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi)
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint s store c))
    (hprecheck : publicPrecheck21 s = true)
    (eps : ℚ)
    (valid : CausalWitness20P.valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store))
    (bound : StopBoundExec46 s store sigma publish0 eps)
    (hmatch46 : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t → ∀ i : Fin 8,
      (∀ i' : Fin 8, i'.val < i.val → retry31 (attemptF38 s store sigma publish0 () i'.val (t i'))) →
      attemptF38 s store sigma publish0 () i.val (t i) =
        stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 i.val (t i))
    (observe : Observation31 Pi → Prop) :
    let baseline := mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ())
        retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) ≤ baseline + CallLawPivot.K*eps ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) +
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) + CallLawPivot.K*eps := by
  intro baseline
  by_cases hent : EntersMaterial44 s store
  · exact approx_core50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 aTyped degree
      (joint42_balanced44 pivot s store g base words layout tower hprecheck hent) eps valid bound hmatch46 observe
  · have hmatch : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
        call31 (attemptF38 s store sigma publish0 ()) retry31 8 0 t =
        call31 (fun j => stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint
          foldPoint hpre s store sigma publish0 j) retry31 8 0 t := by
      intro t nb
      apply call_congr_reach43 _ _ retry31 8 0 t
      intro i hi hpr
      have := hmatch46 t nb ⟨i, hi⟩ (fun i' hi' => by
        have := hpr i'.val hi'
        simpa only [Nat.zero_add] using this)
      simpa only [Nat.zero_add] using this
    refine approx_tail50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 eps ?_ hmatch observe
    cases hv : environment31 (s.data 0).coins (s.data 0).available store with
    | none => exact absurd hv hent
    | some tag =>
      have heps : 0 ≤ eps := by
        have h0 := bound 0
        have hz : 0 ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
            (fun t => ¬ BadT38 s store sigma t ∧ ExecStop46 s store sigma publish0 0 t) :=
          mass_nonneg _ (fun _ => by unfold uniform; positivity) _
        linarith
      rw [near_noEnter50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint
        hpre s store sigma publish0 aTyped degree valid tag hv]
      exact near_refl47 _ _ (by positivity)

#print axioms approx_model50

theorem stop_final50 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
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
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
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
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x)
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint s store c))
    (valid : CausalWitness20P.valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store))
    -- L4 (named, as before)
    (h0 : (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store))
    (h1 : (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store))
    -- L3 (named, as before): per-slice mass of the checked terminals
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ) (fun x => CheckedCut45 s store sigma j.val x) ≤ epsChk)
    (observe : Observation31 Pi → Prop) :
    let baseline := mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ())
        retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) ≤
      baseline + CallLawPivot.K*(((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsChk) ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) +
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) +
      CallLawPivot.K*(((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsChk) := by
  have hH : s.helper = helper23 pivot g layout rep pre index variant := by rw [installed]; rfl
  have bound := stop_bound_exec46 s store sigma publish0 rep pre index variant
    (helper_pole46 pivot s g layout rep pre index variant hH) guard precheck c2width h0 h1 epsChk hChk
  exact approx_model50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
    s store sigma publish0 aTyped degree precheck _ valid bound
    (hmatch50_inst pivot s store sigma g base words rep ext layout tower pre index variant terminal allocateWeights
      allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 installed
      publish0 guard precheck c2width terminalShape w26 addLaw hpre geometry chart baseLimb) observe

#print axioms stop_final50

end Plug50

#print axioms staged_off_stop50
#print axioms approx_tail50
#print axioms approx_core50
#print axioms hmatch50_inst
#print axioms approx_model50
#print axioms stop_final50

end PTOP.ComposeReadback50P
end
