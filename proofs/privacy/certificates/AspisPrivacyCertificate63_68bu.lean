import AspisPrivacyCertificate63_68bq
import AspisPrivacyCertificate63_68bs
import AspisPrivacyCertificate63_68bt
import AspisPrivacyCertificate63_68bn
import AspisPrivacyCertificate63_68bp
import AspisPrivacyCertificate63_68br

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

open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic24P

/-- Actual first attempt publishes when enabled, and reaches the original
publicCheck refusal when disabled. Both root choices are included. -/
theorem publication_first_outcome68 {C D : Type} (s0 : CallInputs21 C D) (enabled changed : Bool)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (available_added : (s0.data 0).available 0 = true) :
    let t := publicationFixture68 s0 enabled
    let s := withCoins50 t (publicationCoins68 changed)
    let H := switchedHash68 t [] changed
    ∃ pub, (eval H (attemptCode21 s 0 [])).2.outcome =
      if enabled then .published pub else .refused .publicCheck := by
  let t := publicationFixture68 s0 enabled
  let s := withCoins50 t (publicationCoins68 changed)
  let H := switchedHash68 t [] changed
  let d := attemptData7 (backbone21 s).data 0 []
  let f := fixedPublication68 s0 enabled (publicationCoins68 changed)
  let body := eval H (honestCode6 (fun _ : Unit => d) () f.publicInput f.history f.helper f.padding
    f.encodeC2 f.maskSum f.arith4 f.arith5)
  obtain ⟨op,qr,positions,selected,opening_added,queries_added,accepted_query_added⟩ :=
    publication_scanner68 s0 enabled guard_added available_added changed
  change body.2.opening = some op at opening_added
  obtain ⟨m,ctx,seed,st,_,hop⟩ := body_opening26 H f d op opening_added
  have cut_added : op.cut = .success := by
    rw [hop]
    exact opening_accepted_cut68 H f.arith5 m f.publicInput d.variant st (nonceId d.coins.1)
      ctx seed qr positions selected (by rw [← hop]; exact queries_added) accepted_query_added
  obtain ⟨ready,accepted_added⟩ := switched_native_prelude68 s0 enabled changed available_added
  obtain ⟨sem,semantic_added⟩ := publication_semantic68 s0 enabled (publicationCoins68 changed) H d ready
  have arithmetic_added := publication_arithmetic_success68 s0 enabled changed guard_added available_added
  dsimp only at arithmetic_added
  rw [publication_arithmetic_program68] at arithmetic_added
  obtain ⟨c,post_added⟩ := body_postQuery68 H s zeroPadding68 d ready sem op
    accepted_added semantic_added arithmetic_added opening_added cut_added
  have attempt_added := attempt_body26 H s 0 []
  dsimp only at attempt_added
  have padding_added := publication_padding68 s0 enabled (publicationCoins68 changed) H d
  change paddingAt14m H (backbone21 s) (padding21 s) d = zeroPadding68 at padding_added
  rw [padding_added] at attempt_added
  refine ⟨assemble8 body.2 op c.queries,?_⟩
  rw [attempt_added]
  change (finishAttempt21 s d zeroPadding68 body.1 body.2).outcome = _
  have post_body_added : (finishAttempt21 s d zeroPadding68 body.1 body.2).outcome =
      postQuery21 s c (assemble8 body.2 op c.queries) := post_added
  rw [post_body_added]
  change (if enabled then AttemptOutcome21.published (assemble8 body.2 op c.queries)
    else .refused .publicCheck) = _
  rfl

/-- Successful publication at the actual first call attempt, with scanner,
arithmetic, semantic and material success all discharged. -/
theorem publication_native68 {C D : Type} (s0 : CallInputs21 C D)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (available_added : (s0.data 0).available 0 = true) : PublicationSanityRemaining68 s0 := by
  intro changed
  obtain ⟨pub,published_added⟩ := publication_first_outcome68 s0 true changed guard_added available_added
  simp only [ite_true] at published_added
  refine ⟨pub,?_⟩
  let s := withCoins50 (publicationFixture68 s0 true) (publicationCoins68 changed)
  let H := switchedHash68 (publicationFixture68 s0 true) [] changed
  change (eval H (honestCallGuarded21 s [])).2.outcome = .published 0 pub
  have precheck_added : publicPrecheck21 s = true := publicationFixture_precheck68 s0 true guard_added
  have published_source_added : (attemptAnswers21 H s 0 []).2.outcome = .published pub := published_added
  rw [honestCallGuarded_eval21,if_pos precheck_added,callAnswers21]
  simp only [published_source_added,terminalCall21,terminalOutcome21]

#print axioms publication_first_outcome68
#print axioms publication_native68
end PTOP.AspisPrivacyCertificate62
