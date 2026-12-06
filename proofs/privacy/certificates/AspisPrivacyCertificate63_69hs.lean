import AspisPrivacyCertificate63_69hn
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Symbolic tree-site coordinate core, avoiding concrete index reduction. -/
theorem tree_cut_coordinates69 (cut tree other i j : Nat)
    (site_added : (if i < cut then Site33.leaf tree i else .internal tree (i-cut)) =
      (if j < cut then Site33.leaf other j else .internal other (j-cut))) : tree = other ∧ i = j := by
  by_cases left_added : i < cut
  · by_cases right_added : j < cut
    · simp only [if_pos left_added,if_pos right_added] at site_added
      exact Site33.leaf.inj site_added
    · simp only [if_pos left_added,if_neg right_added] at site_added
      exact Site33.noConfusion site_added
  · by_cases right_added : j < cut
    · simp only [if_neg left_added,if_pos right_added] at site_added
      exact Site33.noConfusion site_added
    · simp only [if_neg left_added,if_neg right_added] at site_added
      have parts_added := Site33.internal.inj site_added
      exact ⟨parts_added.1,by omega⟩

/-- The original tree site retains both its tree and flattened ordinal. -/
theorem tree_site_coordinates69 (tree other i j : Nat)
    (site_added : treeSite33 tree i = treeSite33 other j) : tree = other ∧ i = j :=
  tree_cut_coordinates69 (2^18) tree other i j site_added

/-- The original label of the forest designated predecessor, with the
same exact leaf-salt/left-child convention as forestOperandAddress69. -/
def forestOperandSite69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : ForestPoint36s H s store domain) : Nat × Site33 :=
  (p.source.source.attempt,
    if p.level = 0 then .salt (treeNumber36s p.source.tree) p.index
    else treeSite33 (treeNumber36s p.source.tree) (PModel.offset 18 (p.level-1)+2*p.index))

/-- Matched original forest labels force matched predecessor labels across
arbitrary hashes, source inputs and payloads. ADDED equality is only the
local consumer-label relation; the pure geometry is supplied internally. -/
theorem forest_predecessor_site_pair69 {C D C' D' : Type} {H H' : Hash}
    {s : CallInputs21 C D} {s' : CallInputs21 C' D'} {store store' : Store} {domain domain' : Set Bytes}
    (p : ForestPoint36s H s store domain) (q : ForestPoint36s H' s' store' domain')
    (site_added : forestPointSite36s p = forestPointSite36s q) :
    forestOperandSite69 p = forestOperandSite69 q := by
  have attempt_added := congrArg Prod.fst site_added
  have tree_added := tree_site_coordinates69 _ _ _ _ (congrArg Prod.snd site_added)
  have indices_added := forest_ordinal_key36s 18 p.level q.level p.index q.index
    p.indexBound q.indexBound tree_added.2
  change p.source.source.attempt = q.source.source.attempt at attempt_added
  have tree_number_added : treeNumber36s p.source.tree = treeNumber36s q.source.tree := tree_added.1
  simp only [forestOperandSite69,attempt_added,tree_number_added,indices_added.1,indices_added.2]
#print axioms tree_cut_coordinates69
#print axioms tree_site_coordinates69
#print axioms forest_predecessor_site_pair69
end PTOP.AspisPrivacyCertificate62
