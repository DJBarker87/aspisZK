import AspisPrivacyCertificate63_70bf

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- The original native publication carries the actual C1 root. This is a
Stage27 readback with no Glob38, output-comparison or stability premise. -/
theorem stage_c1_root_value70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    pub.roots.1 = PModel.foldRow s.publicInput H
      (input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready) 18 0 := by
  have roots_added := congrArg (fun p : Publication => p.roots.1) stage_added.publication
  change pub.roots.1 = rootData8 ((body27 H (attemptInput27 H s k target)
    (attemptData7 (backbone21 s).data k target)).2.priorResult.priorCall.privateRun.events ++ stage_added.op.tree) .C1 at roots_added
  exact roots_added.trans (c1_events47 H s k target pub stage_added).1

#print axioms stage_c1_root_value70
end PTOP.AspisPrivacyCertificate62
