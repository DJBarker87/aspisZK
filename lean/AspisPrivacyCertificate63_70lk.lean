import AspisPrivacyCertificate63_70lj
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
/-- Exposure transport through an ordered opening projection. The local
projection and path census are supplied by the original stage below. -/
theorem opening_projection_exposure70 (pub : Publication) (tree : TreeFlavour36s)
    (opening_added : Nat → TreeOpening8) (path : TreeOpening8 → List (Bytes × State))
    (projection_added : pub.openings.map (openingProjection70 tree) = pub.queries.map opening_added)
    (address : Bytes) (site : Nat × Site33) (support : Nat → List (Nat × Site33))
    (paths_added : ∀ q ∈ pub.queries, (∃ a ∈ path (opening_added q), a.1 = address) ↔ site ∈ support q) :
    (∃ o ∈ pub.openings, ∃ a ∈ path (openingProjection70 tree o), a.1 = address) ↔
      ∃ q ∈ pub.queries, site ∈ support q := by
  constructor
  · rintro ⟨o,om,a,am,aa⟩
    have mapped : openingProjection70 tree o ∈ pub.openings.map (openingProjection70 tree) := List.mem_map.mpr ⟨o,om,rfl⟩
    rw [projection_added] at mapped
    obtain ⟨q,qm,eq⟩ := List.mem_map.mp mapped
    exact ⟨q,qm,(paths_added q qm).mp ⟨a,by rwa [eq],aa⟩⟩
  · rintro ⟨q,qm,sm⟩
    obtain ⟨a,am,aa⟩ := (paths_added q qm).mpr sm
    have mapped : opening_added q ∈ pub.openings.map (openingProjection70 tree) := by
      rw [projection_added]; exact List.mem_map.mpr ⟨q,qm,rfl⟩
    obtain ⟨o,om,eq⟩ := List.mem_map.mp mapped
    exact ⟨o,om,a,by rwa [eq],aa⟩

/-- Exact native forest support, including all three path kinds and repeated
queries. Every stage, projection and native coordinate is supplied internally. -/
theorem native_forest_site_census70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (good : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (hp : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (e : (Occurrence33 × Bytes) × State) (he : e ∈ nativeHistory68 s0 store x u)
    (ns : (callSite36s e.1.1).2 ≠ .statement) :
    (∃ a ∈ forestReadsX s0.publicInput (nativeReader62 (nativeHistory68 s0 store x u) k.val) pub, a.1 = e.1.2) ↔
      ∃ q ∈ pub.queries, callSite36s e.1.1 ∈ treePathSites70 k.val .c1 q ∨
        callSite36s e.1.1 ∈ treePathSites70 k.val .c2 q ∨
        callSite36s e.1.1 ∈ treePathSites70 k.val .folded (q/4) := by
  let H := nativeHash68 s0 store x u
  let tr := nativeReader62 (nativeHistory68 s0 store x u) k.val
  let s := withCoins50 s0 (jointCoins62 u)
  obtain ⟨precheck,target,reached,⟨stage⟩⟩ := native_published_stage63 s store H k.val pub hp
  have query_bound (q : Nat) (qm : q ∈ pub.queries) : q < 2^18 := by
    rw [pub_queries47 H s k.val target pub stage] at qm
    exact (queries_bound49 H s k.val target pub stage q qm).1
  have each (tree : TreeFlavour36s) :
      (∃ o ∈ pub.openings, ∃ a ∈ pathReadsX s0.publicInput tr
        (treeCoordinate70 tree 0).1 (treeCoordinate70 tree 0).2 (openingProjection70 tree o), a.1 = e.1.2) ↔
      ∃ q ∈ pub.queries, callSite36s e.1.1 ∈ treePathSites70 k.val tree (openingPosition70 tree q) := by
    obtain ⟨d,proj,coords⟩ := native_stage_tree_realization70 s0 store x u k pub hp tree
    apply opening_projection_exposure70 pub tree (nativeOpening70 s0.publicInput H d tree)
      (pathReadsX s0.publicInput tr (treeCoordinate70 tree 0).1 (treeCoordinate70 tree 0).2) proj e.1.2 (callSite36s e.1.1)
      (fun q => treePathSites70 k.val tree (openingPosition70 tree q))
    intro q qm
    have qb : openingPosition70 tree q < 2^18 := by
      have b := query_bound q qm
      cases tree <;> simp only [openingPosition70,reduceCtorEq,ite_true,ite_false] <;> omega
    apply native_tree_path_site_census70 s0 store publish0 guard_added c2width_added x u good k.val d tree
      (treeCoordinate70 tree 0).1 (treeCoordinate70 tree 0).2 (openingPosition70 tree q) qb
    · intro l idx lb ib
      have value := (coords l idx lb ib).1
      cases tree <;> simpa only [treeCoordinate70,Nat.zero_add,Nat.add_assoc] using value
    · intro l idx lb ib
      exact (coords l idx lb ib).2
    · exact he
    · exact ns
  have c1 := each .c1
  have c2 := each .c2
  have folded := each .folded
  simp only [treeCoordinate70,openingProjection70,openingPosition70,reduceCtorEq,ite_true,ite_false,
    Nat.add_zero] at c1 c2 folded
  simp only [forestReadsX,List.mem_flatMap,queryPathsX,List.mem_append]
  constructor
  · rintro ⟨a,⟨o,om,am⟩,aa⟩
    rcases am with (am | am) | am
    · obtain ⟨q,qm,sm⟩ := c1.mp ⟨o,om,a,am,aa⟩
      exact ⟨q,qm,Or.inl sm⟩
    · obtain ⟨q,qm,sm⟩ := c2.mp ⟨o,om,a,am,aa⟩
      exact ⟨q,qm,Or.inr (Or.inl sm)⟩
    · obtain ⟨q,qm,sm⟩ := folded.mp ⟨o,om,a,am,aa⟩
      exact ⟨q,qm,Or.inr (Or.inr sm)⟩
  · rintro ⟨q,qm,sm | sm | sm⟩
    · obtain ⟨o,om,a,am,aa⟩ := c1.mpr ⟨q,qm,sm⟩
      exact ⟨a,⟨o,om,Or.inl (Or.inl am)⟩,aa⟩
    · obtain ⟨o,om,a,am,aa⟩ := c2.mpr ⟨q,qm,sm⟩
      exact ⟨a,⟨o,om,Or.inl (Or.inr am)⟩,aa⟩
    · obtain ⟨o,om,a,am,aa⟩ := folded.mpr ⟨q,qm,sm⟩
      exact ⟨a,⟨o,om,Or.inr am⟩,aa⟩

#print axioms opening_projection_exposure70
#print axioms native_forest_site_census70
end PTOP.AspisPrivacyCertificate62
