import AspisPrivacyCertificate63_70lh
import AspisPrivacyCertificate63_70fr
import AspisPrivacyCertificate63_70kw
import AspisPrivacyCertificate63_70kn
import AspisPrivacyCertificate63_70f
import AspisPrivacyCertificate63_70kt
import AspisPrivacyCertificate63_70kq
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback49cP PTOP.ComposeReadback47P
open PTOP.ComposeArithmetic24P PVSim.PreludeJoin AspisRR.Fixed
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

set_option maxRecDepth 4096
def treePathSites70 (k : Nat) (tree : TreeFlavour36s) (q : Nat) : List (Nat × Site33) :=
  (k,treeSite33 (treeNumber36s tree) q) ::
    ((List.range 18).map fun l => (k,treeSite33 (treeNumber36s tree) (PModel.offset 18 (l+1)+q/2^(l+1))))

/-- One generic original-tree path census. All local reader and native-event
attachments are explicit and supplied by the original stage at native use. -/
theorem native_tree_path_site_census70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (good : Good65 s0 store publish0 Dc67 x u)
    (k : Nat) (d : PModel.Input) (tree : TreeFlavour36s) (block : Block33) (base : Nat)
    (q : Nat) (qb : q < 2^18)
    (readers_added : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      nativeReader62 (nativeHistory68 s0 store x u) k block (base+PModel.offset 18 l+idx) =
        PModel.foldRow s0.publicInput (treeBackend36s (nativeHash68 s0 store x u) tree) d l idx)
    (reads_added : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      (((k,treeCoordinate70 tree (PModel.offset 18 l+idx)),
         nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u) d tree l idx),
         PModel.foldRow s0.publicInput (treeBackend36s (nativeHash68 s0 store x u) tree) d l idx) ∈ nativeHistory68 s0 store x u)
    (e : (Occurrence33 × Bytes) × State) (he : e ∈ nativeHistory68 s0 store x u)
    (ns : (callSite36s e.1.1).2 ≠ .statement) :
    (∃ a ∈ pathReadsX s0.publicInput (nativeReader62 (nativeHistory68 s0 store x u) k) block base
      ⟨publicationTree70 tree,q,⟨treeTag36s tree,d.payload q,d.salt q,
        PModel.leafWord s0.publicInput (treeBackend36s (nativeHash68 s0 store x u) tree) d q⟩,
        (List.range 18).map fun l => PModel.foldRow s0.publicInput (treeBackend36s (nativeHash68 s0 store x u) tree) d l (siblingIndex8 (q/2^l))⟩,
      a.1 = e.1.2) ↔ callSite36s e.1.1 ∈ treePathSites70 k tree q := by
  let H := nativeHash68 s0 store x u
  let indices := 0 :: (List.range 18).map Nat.succ
  let pairs := fun l => (nativeTreeAddress36s s0.publicInput H d tree l (q/2^l),
    PModel.foldRow s0.publicInput (treeBackend36s H tree) d l (q/2^l))
  let sites := fun l => (k,treeSite33 (treeNumber36s tree) (PModel.offset 18 l+q/2^l))
  have realized (l : Nat) (lm : l ∈ indices) :
      ∃ a ∈ nativeHistory68 s0 store x u, a.1.2 = (pairs l).1 ∧ callSite36s a.1.1 = sites l := by
    have lb : l ≤ 18 := by
      simp only [indices,List.mem_cons,List.mem_map,List.mem_range] at lm
      rcases lm with rfl | ⟨r,rb,rfl⟩ <;> omega
    have ib : q/2^l < PModel.width 18 l := by
      by_cases root : l = 18
      · subst l; simpa only [PModel.width,Nat.sub_self,Nat.pow_zero] using (show q/2^18 < 1 by omega)
      · exact (query_parent_boundsX q l qb (by omega)).1
    refine ⟨_,reads_added l _ lb ib,rfl,?_⟩
    change (k,site33 (treeCoordinate70 tree (PModel.offset 18 l+q/2^l)).1 (treeCoordinate70 tree (PModel.offset 18 l+q/2^l)).2) = _
    rw [tree_coordinate_site70 tree _ (offset_lt49 l _ lb ib)]
  have result := native_address_support_map70 s0 store publish0 guard_added c2width_added x u good indices pairs sites realized e he ns
  rw [path_tree_enumeration70 s0.publicInput _ block base H d tree q qb readers_added]
  simpa only [indices,pairs,sites,List.map_cons,List.map_map,Function.comp_def,
    Nat.succ_eq_add_one,Nat.pow_zero,Nat.div_one,PModel.offset,Nat.zero_add,treePathSites70] using result

#print axioms native_tree_path_site_census70
end PTOP.AspisPrivacyCertificate62
