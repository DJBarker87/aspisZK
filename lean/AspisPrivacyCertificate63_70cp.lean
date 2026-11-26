import AspisPrivacyCertificate63_70co
import AspisPrivacyCertificate63_70bp
import AspisPrivacyCertificate63_70bq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- The publication retains the original folded root and exact ordered
folded openings, with every q/4 position and duplicate query preserved.
ADDED tree_added attaches the original folded input to its actual events. -/
theorem stage_folded_openings70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub)
    (d : PModel.Input) (tree_added : stage_added.op.tree = foldedEvents6 s.publicInput H d 18) :
    pub.roots.2.2 = PModel.foldRow s.publicInput (foldedHash6 H) d 18 0 ∧
      pub.openings.map (fun o => o.folded) = pub.queries.map (fun q =>
        TreeOpening8.mk .folded (q/4) ⟨0x72,d.payload (q/4),d.salt (q/4),PModel.leafWord s.publicInput (foldedHash6 H) d (q/4)⟩
          ((List.range 18).map fun l => PModel.foldRow s.publicInput (foldedHash6 H) d l (siblingIndex8 ((q/4)/2^l)))) := by
  let es := (body27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target)).2.priorResult.priorCall.privateRun.events ++ stage_added.op.tree
  obtain ⟨root_added,leaves_added,nodes_added⟩ := PTOP.ComposeReadback49P.folded_events49 H s k target pub stage_added d tree_added
  constructor
  · have roots_added := congrArg (fun p : Publication => p.roots.2.2) stage_added.publication
    change pub.roots.2.2 = rootData8 es .folded at roots_added
    exact roots_added.trans root_added
  · rw [pub_openings47 H s k target pub stage_added,pub_queries47 H s k target pub stage_added]
    simp only [List.map_map]
    apply List.map_congr_left
    intro q query_added
    have bound_added : q/4 < 2^18 := by
      have := (queries_bound49 H s k target pub stage_added q query_added).1
      omega
    exact openingData8_eq49 es .folded (q/4) bound_added _ _ (leaves_added (q/4) bound_added)
      (tree_nodes49 es .folded s.publicInput (foldedHash6 H) d 0x72 leaves_added nodes_added)

#print axioms stage_folded_openings70
end PTOP.AspisPrivacyCertificate62
