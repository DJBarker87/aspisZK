import AspisPrivacyCertificate63_70ln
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
/-- Direct supplier for the stability worker's exposure_added parameter.
The worker asks for equal original occurrence labels; the native RAW theorem
already supplies the stronger same-site criterion. All endpoints stay RAW. -/
theorem native_stability_exposure70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u) (gv : Good65 s0 store publish0 Dc67 x v)
    (cl : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    ∀ a ∈ nativeHistory68 s0 store x u, ∀ b ∈ nativeHistory68 s0 store x v,
      a.1.1 = b.1.1 → (callSite36s a.1.1).2 ≠ .statement →
      ((match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
        | none => True | some o => ∀ e ∈ outputReads62 o, e.1 ≠ a.1.2) ↔
       (match (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 with
        | none => True | some o => ∀ e ∈ outputReads62 o, e.1 ≠ b.1.2)) := by
  intro a ha b hb label
  exact native_publishing_exposure_pair70 s0 store publish0 guard_added c2width_added
    x u v gu gv cl overlap a b ha hb (congrArg callSite36s label)

#print axioms transcript_chain_enumeration70
#print axioms native_address_support_map70
#print axioms native_transcript_site_census70
#print axioms parent_range_enumeration70
#print axioms path_tree_enumeration70
#print axioms native_tree_path_site_census70
#print axioms native_stage_tree_realization70
#print axioms opening_projection_exposure70
#print axioms native_forest_site_census70
#print axioms native_head_site_census70
#print axioms publishing_sites_split70
#print axioms native_publishing_replay_site_census70
#print axioms native_publishing_exposure_pair70
#print axioms native_stability_exposure70
#print axioms native_publishing_chain70
#print axioms native_publishing_publication70
#print axioms native_publishing_replay70
#print axioms native_publishing_overlap70
#print axioms native_publishing_same_cell70
#print axioms native_cellOutputGood70
#check native_publishing_exposure_pair70
#check native_stability_exposure70
#check native_cellOutputGood70
end PTOP.AspisPrivacyCertificate62
