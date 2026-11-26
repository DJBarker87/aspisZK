import AspisPrivacyCertificate63_70km
import AspisPrivacyCertificate63_70kk
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeArithmetic27P
open PTOP.ComposeReadback47P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

theorem native_publishing_forest_readers70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u) (gv : Good65 s0 store publish0 Dc67 x v)
    (cl : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (k : Fin 8) (pu pv : Publication)
    (hu : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pu)
    (hv : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pv) :
    ∀ c ∈ pu.openings.flatMap queryCoordinates70,
      nativeReader62 (nativeHistory68 s0 store x u) k.val c.1 c.2 =
        nativeReader62 (nativeHistory68 s0 store x v) k.val c.1 c.2 := by
  let HU := nativeHash68 s0 store x u
  let sU := withCoins50 s0 (jointCoins62 u)
  obtain ⟨precheck,targetU,reachedU,⟨qU⟩⟩ := native_published_stage63 sU store HU k.val pu hu
  intro c member
  obtain ⟨opening,opening_member,member⟩ := List.mem_flatMap.mp member
  rw [pub_openings47 HU sU k.val targetU pu qU] at opening_member
  obtain ⟨z,zm,rfl⟩ := List.mem_map.mp opening_member
  have zmem : z ∈ pu.queries := by rw [pub_queries47 HU sU k.val targetU pu qU]; exact zm
  let events := (PTOP.ComposeArithmetic27P.body27 HU (attemptInput27 HU sU k.val targetU)
    (attemptData7 (backbone21 sU).data k.val targetU)).2.priorResult.priorCall.privateRun.events ++ qU.op.tree
  have compare (tree : TreeFlavour36s) (pos : Nat) (position : pos = openingPosition70 tree z)
      (hc : c ∈ parentCoordinates70 (treeCoordinate70 tree 0).1 (treeCoordinate70 tree 0).2 0 pos 18) :
      nativeReader62 (nativeHistory68 s0 store x u) k.val c.1 c.2 =
        nativeReader62 (nativeHistory68 s0 store x v) k.val c.1 c.2 := by
    obtain ⟨j,jb,eq⟩ := parent_coordinate_form70 _ _ 18 0 pos c hc
    have cq : c = treeCoordinate70 tree (PModel.offset 18 (j+1)+pos/2^(j+1)) := by
      rw [eq]
      cases tree <;> simp only [treeCoordinate70,treeHeightX,Nat.zero_add,Nat.add_zero,Nat.add_assoc]
    rw [cq]
    exact native_publishing_tree_path_answers70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
      tree z zmem (j+1) (pos/2^(j+1)) (by omega) (by omega) (by rw [position]; exact Or.inl rfl)
  change c ∈ queryCoordinates70 ⟨z,openingData8 events .C1 z,openingData8 events .C2 z,openingData8 events .folded (z/4)⟩ at member
  simp only [queryCoordinates70,List.mem_append] at member
  rcases member with (member | member) | member
  · apply compare .c1 z rfl
    simpa only [pathCoordinates70,openingData8,List.length_map,List.length_range,treeCoordinate70,Nat.add_zero] using member
  · apply compare .c2 z rfl
    simpa only [pathCoordinates70,openingData8,List.length_map,List.length_range,treeCoordinate70,Nat.add_zero] using member
  · apply compare .folded (z/4) rfl
    simpa only [pathCoordinates70,openingData8,List.length_map,List.length_range,treeCoordinate70,Nat.add_zero] using member

#print axioms native_publishing_forest_readers70
end PTOP.AspisPrivacyCertificate62
