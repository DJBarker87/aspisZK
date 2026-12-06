import AspisPrivacyCertificate63_70q

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- The exact designated predecessor of a tree read: its salt at a leaf,
or its left child at an internal node. No value-based choice is made. -/
def forestOperandAddress70 {C D : Type} {H : Hash} {s : CallInputs21 C D}
    {store : Store} {domain : Set Bytes} (p : ForestPoint36s H s store domain) : Bytes :=
  match p.level with
  | 0 => forestSaltAddress35 p.source.forest p.index
  | l+1 => forestAddress35 H p.source.forest l (2*p.index)

/-- Exact reverse-use tree graph. The original generic cover only supplied
an existential predecessor; here the named salt/left-child address is retained.
ADDED guard is the original public validity condition. -/
theorem forest_operand70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    forestOperandAddress70 p ∈ sourceWhole35 s store cut u sigma ∧
      windows56 s.publicInput.pubBytes.length (forestPointAddress36s p) =
        [sourceHash35 s store cut u sigma (forestOperandAddress70 p)] := by
  have pw := (public_guard35 s.publicInput guard_added).1
  have sh := forest_point_shape36s (sourceHash35 s store cut u sigma) s store _ p
  cases level_added : p.level with
  | zero =>
    have ib : p.index < PModel.width 18 0 := by simpa only [level_added] using p.indexBound
    have kind_added : forestPointKind36s p = treeKind36s p.source.tree := by
      simp only [forestPointKind36s,level_added,ite_true]
    have addr_added : forestPointAddress36s p = saltedLeafAddress (treeTag36s p.source.tree)
        (p.source.forest.payload p.index)
        (sourceHash35 s store cut u sigma (forestSaltAddress35 p.source.forest p.index)) := by
      unfold forestPointAddress36s
      rw [level_added]
      simp only [forestAddress35,p.source.tag]
    refine ⟨?_,?_⟩
    · simpa only [forestOperandAddress70,level_added] using p.source.reads.1 p.index ib
    · rw [windows_of_kind56 _ _ _ pw sh,kind_added,winOff_leaf56]
      simp only [Option.toList_some,List.map_cons,List.map_nil]
      rw [addr_added]
      have width_added := p.source.payloadWidth p.index ib
      have salt_added := leaf_salt_read56 (treeTag36s p.source.tree) (p.source.forest.payload p.index)
        (sourceHash35 s store cut u sigma (forestSaltAddress35 p.source.forest p.index))
      rw [← width_added,salt_added]
      simp only [forestOperandAddress70,level_added]
  | succ l =>
    have lt : l < 18 := by have := p.levelBound; omega
    have ib : 2*p.index < PModel.width 18 l :=
      (child_bounds35 18 l p.index lt (by simpa only [level_added] using p.indexBound)).1
    have kind_added : forestPointKind36s p = .parent := by
      simp only [forestPointKind36s,level_added,Nat.succ_ne_zero,ite_false]
    refine ⟨?_,?_⟩
    · simpa only [forestOperandAddress70,level_added] using p.source.reads.2 l (by omega) (2*p.index) ib
    · rw [windows_of_kind56 _ _ _ pw sh,kind_added]
      simp only [winOff56,Option.toList_some,List.map_cons,List.map_nil,
        forestPointAddress36s,level_added,forestAddress35,parent_left_read56,forestOperandAddress70]

#print axioms forest_operand70
end PTOP.AspisPrivacyCertificate62
