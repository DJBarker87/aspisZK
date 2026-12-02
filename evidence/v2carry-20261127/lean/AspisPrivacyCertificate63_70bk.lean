import AspisPrivacyCertificate63_70bi

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Discharge the publication-root value attachment for the original source
C1 forest of a reached publishing stage. All displayed source/domain inputs
are the original reached prelude, not a new construction or library row. -/
theorem source_c1_root_value70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (k : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (pub : Publication)
    (stage_added : Stage27 (sourceHash35 s store cut u sigma)
      (attemptInput27 (sourceHash35 s store cut u sigma) s k target)
      (attemptData7 (backbone21 s).data k target) pub)
    (source_added : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput stage_added.ready) :
    let f := sourceC1Forest36s s store cut u sigma guard_added precheck_added k target reached_added
      stage_added.ready source_added stage_added.accepted
    sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma) f.forest 18 0) = pub.roots.1 := by
  dsimp only
  exact (native_c1_root35 (sourceHash35 s store cut u sigma) _ s.publicInput stage_added.ready source_added).symm.trans
    (stage_c1_root_value70 (sourceHash35 s store cut u sigma) s k target pub stage_added).symm

#print axioms source_c1_root_value70
end PTOP.AspisPrivacyCertificate62
