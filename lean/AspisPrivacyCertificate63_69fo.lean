import AspisPrivacyCertificate63_69fn
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeObligations26P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode treeCode preludeCode honestCode3

/-- A stopped native semantic prefix adds neither arithmetic nor opening
reads. ADDED facts are its own accepted/stopped outcomes. -/
theorem stopped_tail_counts69 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (ready : Ready) (why : Semantic.Stop)
    (accepted_added : (preludeRun26 H s d).2.outcome = .Accepted ready)
    (stopped_added : (semanticRun26 H s d ready).2.outcome = .stopped why) :
    let p := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding s.encodeC2 s.maskSum)
    let a := eval H (afterPrefix4 s.arith4 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum p)
    let o := eval H (afterPrefix6 s.arith5 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum (p.1 ++ a.1,a.2))
    a.1 = [] ∧ o.1 = [] := by
  have material_added := (stopped_prefix_material69 H s d ready why accepted_added stopped_added).1
  have pure_added : True ∧ True := ⟨True.intro,True.intro⟩
  simpa only [afterPrefix4,material_added,eval_done26,afterPrefix6,openingMaterial6] using pure_added

#print axioms stopped_tail_counts69
end PTOP.AspisPrivacyCertificate62
