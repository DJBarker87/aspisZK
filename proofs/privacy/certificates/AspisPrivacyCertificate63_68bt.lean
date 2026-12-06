import AspisPrivacyCertificate63_68bj

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeObligations26P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] preludeCode treeCode semanticCode

open AspisV8R19.OracleProgramOps

/-- Successful original prefix, arithmetic and opening reach the actual
post-query continuation. ADDED local success antecedents are explicit; no
publication or successful public callback is assumed. -/
theorem body_postQuery68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (pad : Semantic.Padding) (d : AttemptData) (ready : Ready) (sem : Semantic.Success)
    (op : OpeningResult6)
    (accepted_added : (preludeRun26 H {backbone21 s with padding := pad} d).2.outcome = .Accepted ready)
    (semantic_added : (semanticRun26 H {backbone21 s with padding := pad} d ready).2.outcome = .success sem)
    (arithmetic_added : (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)).2.cut = .success)
    (opening_added : (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4
      (backbone21 s).arith5)).2.opening = some op)
    (cut_added : op.cut = .success) :
    let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5)
    ∃ c, (finishAttempt21 s d pad body.1 body.2).outcome =
      postQuery21 s c (assemble8 body.2 op c.queries) := by
  let f : CallInputs7 C D := {backbone21 s with padding := pad}
  let body := eval H (honestCode6 (fun _ : Unit => d) () f.publicInput f.history f.helper pad
    f.encodeC2 f.maskSum f.arith4 f.arith5)
  have recovered_added := prefixRun7_identification9 d f.publicInput f.history H
    f.helper f.padding f.encodeC2 f.maskSum f.arith4 f.arith5
  have prefix_added : (eval H (prefixExecution9 d f.publicInput f.helper f.padding f.encodeC2 f.maskSum)).2 =
      ((preludeRun26 H f d).2,some (semanticRun26 H f d ready).2) := by
    have ha := accepted_added
    change (eval H (preludeCode ⟨f.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
      .Accepted ready at ha
    simp only [prefixExecution9,eval_bind,ha,eval_done26]
    rfl
  rw [prefix_added] at recovered_added
  have materials_added := prefix_materials26 H f d ready sem accepted_added semantic_added
  have shape_added : ∃ sc circ,
      (eval H (honestCode4 (fun _ : Unit => d) () f.publicInput f.history f.helper f.padding
        f.encodeC2 f.maskSum f.arith4)).2.sumcheck = some sc ∧
      (eval H (honestCode4 (fun _ : Unit => d) () f.publicInput f.history f.helper f.padding
        f.encodeC2 f.maskSum f.arith4)).2.circle = some circ := by
    change (eval H (honestCode4 (fun _ : Unit => d) () f.publicInput f.history f.helper f.padding
      f.encodeC2 f.maskSum f.arith4)).2.cut = .success at arithmetic_added
    rw [honestCode4_eval] at arithmetic_added ⊢
    simp only [afterPrefix4,materials_added.1] at arithmetic_added ⊢
    exact suffix_success_shape10 _ _ _ _ _ _ arithmetic_added
  obtain ⟨sc,circ,sum_added,circle_added⟩ := shape_added
  have prior_added := six_priorResult26 H f d
  obtain ⟨c,challenges_added⟩ := complete_challenges10 sem sc circ op (by
    obtain ⟨m,ctx,seed,st,_,hop⟩ := body_opening26 H f d op opening_added
    rw [openingCode_eval] at hop
    rw [hop] at cut_added
    rw [hop]
    exact opening_success_complete10 _ _ _ _ _ _ _ _ _ cut_added)
  have recovered_source_added : prefixRun7 d s.publicInput body.1 s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum =
      ((preludeRun26 H f d).2,some (semanticRun26 H f d ready).2) := recovered_added
  have prior_source_added : body.2.priorResult =
      (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
        (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)).2 := prior_added
  have body_cut_added : body.2.priorResult.cut = .success := by
    rw [prior_source_added]; exact arithmetic_added
  have body_sum_added : body.2.priorResult.sumcheck = some sc := by
    rw [prior_source_added]; exact sum_added
  have body_circle_added : body.2.priorResult.circle = some circ := by
    rw [prior_source_added]; exact circle_added
  have body_opening_added : body.2.opening = some op := opening_added
  refine ⟨c,?_⟩
  change (finishAttempt21 s d pad body.1 body.2).outcome = _
  unfold finishAttempt21
  dsimp only
  rw [recovered_source_added,accepted_added]
  dsimp only
  rw [semantic_added]
  simp only [body_cut_added,body_opening_added,cut_added,body_sum_added,body_circle_added,challenges_added]
  rfl

#print axioms body_postQuery68
end PTOP.AspisPrivacyCertificate62
