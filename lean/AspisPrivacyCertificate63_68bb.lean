import AspisPrivacyCertificate63_68ba
import AspisPrivacyCertificate63_68az

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.ComposeObligations26P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] preludeCode treeCode semanticCode

/-- The fixture has no semantic, helper, or sumcheck refusal after an
accepted prelude. ADDED accepted_added is supplied in the native application. -/
theorem publication_arithmetic_cases68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool)
    (coins : PC50) (H : Hash) (d : AttemptData) (ready : Ready)
    (accepted_added : (preludeRun26 H (fixedPublication68 s0 enabled coins) d).2.outcome = .Accepted ready) :
    let s := fixedPublication68 s0 enabled coins
    let r := eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)
    r.2.cut = .equalCirclePoints ∨ r.2.cut = .success := by
  let s := fixedPublication68 s0 enabled coins
  let p := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
    s.helper s.padding s.encodeC2 s.maskSum)
  obtain ⟨sem,semantic_added⟩ := publication_semantic68 s0 enabled coins H d ready
  have material_added := (prefix_materials26 H s d ready sem accepted_added semantic_added).1
  change (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)).2.cut = .equalCirclePoints ∨
    (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)).2.cut = .success
  rw [honestCode4_eval]
  simp only [afterPrefix4,material_added]
  change (eval H (suffixCode4 (liftArith421 publicationArith468) () sem s.publicInput p.2)).2.cut = .equalCirclePoints ∨
    (eval H (suffixCode4 (liftArith421 publicationArith468) () sem s.publicInput p.2)).2.cut = .success
  have sum_added := (publication_sumcheck68 sem s.publicInput H 10 0
    (initialCursor4 (liftArith421 publicationArith468) () sem)).1
  simp only [suffixCode4,eval_bind,sum_added,eval,List.append_nil,finishCircle4]
  split <;> simp

#print axioms publication_arithmetic_cases68
end PTOP.AspisPrivacyCertificate62
