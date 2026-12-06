import AspisPrivacyCertificate63_70li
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
/-- Original stage realization for all three trees, with actual native
labels, ordered opening projections and native reader answers. -/
theorem native_stage_tree_realization70 {C D : Type}
    (s0 : CallInputs21 C D) (store : Store) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (pub : Publication)
    (hp : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (tree : TreeFlavour36s) :
    ∃ d : PModel.Input,
      pub.openings.map (openingProjection70 tree) = pub.queries.map (nativeOpening70 s0.publicInput (nativeHash68 s0 store x u) d tree) ∧
      ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
        let c := treeCoordinate70 tree (PModel.offset 18 l+idx)
        nativeReader62 (nativeHistory68 s0 store x u) k.val c.1 c.2 =
          PModel.foldRow s0.publicInput (treeBackend36s (nativeHash68 s0 store x u) tree) d l idx ∧
        (((k.val,c),nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u) d tree l idx),
          PModel.foldRow s0.publicInput (treeBackend36s (nativeHash68 s0 store x u) tree) d l idx) ∈ nativeHistory68 s0 store x u := by
  let H := nativeHash68 s0 store x u
  let s := withCoins50 s0 (jointCoins62 u)
  obtain ⟨precheck,target,reached,⟨stage⟩⟩ := native_published_stage63 s store H k.val pub hp
  cases tree with
  | c1 =>
    let d := input (nonceId (attemptData7 (backbone21 s).data k.val target).coins.1) stage.ready
    refine ⟨d,?_,?_⟩
    · change pub.openings.map (fun o => openingProjection70 .c1 o) = pub.queries.map (fun q => nativeOpening70 s0.publicInput H d .c1 q)
      simpa only [openingProjection70,nativeOpening70,publicationTree70,openingPosition70,treeBackend36s,treeTag36s,s,(withCoins_public50 s0 (jointCoins62 u)).1,reduceCtorEq,ite_false] using stage_c1_openings70 H s k.val target pub stage
    · intro l idx lb ib
      simpa only [treeCoordinate70,treeBackend36s,s,H,(withCoins_public50 s0 (jointCoins62 u)).1] using native_c1_tree63 H s store precheck k.val target reached pub stage l idx lb ib
  | c2 =>
    let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k.val target).coins.1) stage.ready stage.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady stage.ready))
    refine ⟨d,?_,?_⟩
    · change pub.openings.map (fun o => openingProjection70 .c2 o) = pub.queries.map (fun q => nativeOpening70 s0.publicInput H d .c2 q)
      simpa only [openingProjection70,nativeOpening70,publicationTree70,openingPosition70,treeBackend36s,treeTag36s,s,(withCoins_public50 s0 (jointCoins62 u)).1,reduceCtorEq,ite_false] using stage_c2_openings70 H s k.val target pub stage
    · intro l idx lb ib
      simpa only [treeCoordinate70,treeBackend36s,s,H,(withCoins_public50 s0 (jointCoins62 u)).1] using native_c2_tree63 H s store precheck k.val target reached pub stage l idx lb ib
  | folded =>
    obtain ⟨d,tree,coords⟩ := native_folded_tree63 H s store precheck k.val target reached pub stage
    refine ⟨d,?_,?_⟩
    · change pub.openings.map (fun o => openingProjection70 .folded o) = pub.queries.map (fun q => nativeOpening70 s0.publicInput H d .folded q)
      simpa only [openingProjection70,nativeOpening70,publicationTree70,openingPosition70,treeBackend36s,treeTag36s,s,(withCoins_public50 s0 (jointCoins62 u)).1,ite_true] using (stage_folded_openings70 H s k.val target pub stage d tree).2
    · intro l idx lb ib
      simpa only [treeCoordinate70,treeBackend36s,s,H,(withCoins_public50 s0 (jointCoins62 u)).1] using coords l idx lb ib

#print axioms native_stage_tree_realization70
end PTOP.AspisPrivacyCertificate62
