import AspisPrivacyCertificate63_69fg
import AspisPrivacyCertificate63_69fh
import AspisPrivacyCertificate63_69fl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeObligations26P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode treeCode preludeCode

/-- Every actual stopped semantic prefix recovers NO material at either
arithmetic boundary. ADDED facts are its own accepted/stopped outcomes. -/
theorem stopped_prefix_material69 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (ready : Ready) (why : Semantic.Stop)
    (accepted_added : (preludeRun26 H s d).2.outcome = .Accepted ready)
    (stopped_added : (semanticRun26 H s d ready).2.outcome = .stopped why) :
    prefixMaterial4 d s.publicInput
      (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding s.encodeC2 s.maskSum)).1
      s.helper s.padding s.encodeC2 s.maskSum = none ∧
    prefixMaterial4 d s.publicInput
      (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding s.encodeC2 s.maskSum s.arith4)).1
      s.helper s.padding s.encodeC2 s.maskSum = none := by
  let c3 := honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding s.encodeC2 s.maskSum
  let c4 := honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding s.encodeC2 s.maskSum s.arith4
  have sub3_added : ∀ av ∈ (eval H (prefixExecution9 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum)).1,
      av ∈ (eval H c3).1 := by
    rw [prefixExecution9_trace d s.publicInput s.history H s.helper s.padding s.encodeC2 s.maskSum]
    exact fun _ h => h
  have sub4_added : ∀ av ∈ (eval H (prefixExecution9 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum)).1,
      av ∈ (eval H c4).1 := by
    intro av member_added
    change av ∈ (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding s.encodeC2 s.maskSum s.arith4)).1
    simp only [honestCode4,eval_bind,record_eval]
    exact List.mem_append_left _ (sub3_added av member_added)
  have p3_added := (prefix_recovery_in_trace10 d s.publicInput H c3 s.helper s.padding s.encodeC2 s.maskSum sub3_added).2
  have p4_added := (prefix_recovery_in_trace10 d s.publicInput H c4 s.helper s.padding s.encodeC2 s.maskSum sub4_added).2
  have recovery_added : (eval H (prefixExecution9 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum)).2 =
      ((preludeRun26 H s d).2,some (semanticRun26 H s d ready).2) := by
    have ha_added := accepted_added
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome = .Accepted ready at ha_added
    simp only [prefixExecution9,eval_bind,ha_added,eval_done26]
    rfl
  have material_added : materialOfPrefix10 d s.publicInput
      (eval H (prefixExecution9 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum)).2 = none := by
    rw [recovery_added]
    simp only [materialOfPrefix10,accepted_added,stopped_added]
  exact ⟨p3_added.trans material_added,p4_added.trans material_added⟩

#print axioms stopped_prefix_material69
end PTOP.AspisPrivacyCertificate62
