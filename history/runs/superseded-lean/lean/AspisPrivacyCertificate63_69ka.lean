import AspisPrivacyCertificate63_69iz
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- The designated ORIGINAL C1-root address consumed by a semantic START. -/
def semanticStartOperandAddress69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : SemanticRail36s H s store domain) : Bytes :=
  forestAddress35 H (preludeForest35 H (attemptData7 (backbone21 s).data p.attempt p.target)
    s.publicInput p.ready p.source 0x71 p.ready.payload) 18 0

/-- The original semantic START consumes exactly its C1-root answer. -/
theorem semantic_start_window69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (guard_added : sourcePublicCheck s.publicInput = true)
    (p : SemanticRail36s H s store domain) :
    windows56 s.publicInput.pubBytes.length (semanticRoot36s p) = [H (semanticStartOperandAddress69 p)] := by
  have shape_added := prefix_point_shape36s H s store domain (.start p)
  change Shape35 s.publicInput.pubBytes.length .semanticStart (semanticRoot36s p) at shape_added
  rw [windows_of_kind56 _ _ .semanticStart (public_guard35 s.publicInput guard_added).1 shape_added]
  simp only [winOff56,Option.toList_some,List.map_cons,List.map_nil]
  congr 1
  exact semantic_root_read56 s.publicInput (H (semanticStartOperandAddress69 p))

/-- The exact ORIGINAL C1-root point supplies START's operand domain and
label. No graph or inventory strengthening is assumed. -/
theorem semantic_start_operand_point69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (p : SemanticRail36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma)) :
    ∃ q : ForestPoint36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma),
      forestPointAddress36s q = semanticStartOperandAddress69 p ∧
      forestPointSite36s q = (p.attempt,treeSite33 0 (PModel.offset 18 18)) ∧
      forestPointAddress36s q ∈ sourceWhole35 s store cut tape sigma := by
  let f := sourceC1Forest36s s store cut tape sigma guard_added precheck_added
    p.attempt p.target p.reached p.ready p.source p.accepted
  have bound_added : 0 < PModel.width 18 18 := by simp only [PModel.width,Nat.sub_self,Nat.pow_zero]; omega
  let q : ForestPoint36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma) :=
    ⟨f,18,by omega,0,bound_added⟩
  exact ⟨q,rfl,by simp only [forestPointSite36s,q,f,sourceC1Forest36s,treeNumber36s,Nat.add_zero]; rfl,
    f.reads.2 18 (by omega) 0 bound_added⟩

#print axioms semantic_start_window69
#print axioms semantic_start_operand_point69
end PTOP.AspisPrivacyCertificate62
