import AspisPrivacyCertificate63_70ca

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic27P
open PTOP.ComposeReadback47P PTOP.ComposeReadback49cP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Exact C1 opening readback in publication order, including duplicate
queries. Only the original publishing stage is retained as attachment. -/
theorem stage_c1_openings70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    let d := input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready
    pub.openings.map (fun o => o.c1) = pub.queries.map (fun q =>
      TreeOpening8.mk .C1 q ⟨0x71,d.payload q,d.salt q,PModel.leafWord s.publicInput H d q⟩
        ((List.range 18).map fun l => PModel.foldRow s.publicInput H d l (siblingIndex8 (q/2^l)))) := by
  intro d
  let es := (body27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target)).2.priorResult.priorCall.privateRun.events ++ stage_added.op.tree
  rw [pub_openings47 H s k target pub stage_added,pub_queries47 H s k target pub stage_added]
  simp only [List.map_map]
  apply List.map_congr_left
  intro q query_added
  have bound_added := (queries_bound49 H s k target pub stage_added q query_added).1
  obtain ⟨_,leaves_added,nodes_added⟩ := c1_events47 H s k target pub stage_added
  exact openingData8_eq49 es .C1 q bound_added _ _ (leaves_added q bound_added)
    (tree_nodes49 es .C1 s.publicInput H d 0x71 leaves_added nodes_added)

#print axioms stage_c1_openings70
end PTOP.AspisPrivacyCertificate62
