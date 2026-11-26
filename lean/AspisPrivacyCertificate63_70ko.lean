import AspisPrivacyCertificate63_70kn
import AspisPrivacyCertificate63_70kl
import AspisPrivacyCertificate63_70fr
import AspisPrivacyCertificate63_70ft
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback47P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- EXACT first unfinished publication field, not asserted or adopted. -/
def PublishingOpeningAssembly70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u) (gv : Good65 s0 store publish0 Dc67 x v)
    (cl : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (k : Fin 8) (pu pv : Publication)
    (hu : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pu)
    (hv : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pv), pu.openings = pv.openings

/-- EXACT original ordered replay heads still to be joined. This proposition
is not a supplier and is not silently retained by any construction-free result. -/
def PublishingHeadAssembly70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u) (gv : Good65 s0 store publish0 Dc67 x v)
    (cl : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (k : Fin 8) (pu pv : Publication)
    (hu : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pu)
    (hv : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pv),
  nativeReader62 (nativeHistory68 s0 store x u) k.val .precommit 0 =
    nativeReader62 (nativeHistory68 s0 store x v) k.val .precommit 0 ∧
  nativeReader62 (nativeHistory68 s0 store x u) k.val .sourceBinding 1 =
    nativeReader62 (nativeHistory68 s0 store x v) k.val .sourceBinding 1

#check PublishingOpeningAssembly70
#check PublishingHeadAssembly70
#print axioms arithmetic_advance_successor_join70
#print axioms native_publishing_reverse_arithmetic_step70
#print axioms native_publishing_reverse_opening_step70
#print axioms native_publishing_reverse_complete_step70
#print axioms native_publishing_chain70
#print axioms native_publishing_transcript_answers70
#print axioms game_payload_record70
#print axioms native_publishing_record_fields70
#print axioms challenges_queries70
#print axioms native_publishing_queries70
#print axioms native_publishing_folded_root70
#print axioms native_publishing_tree_path_answers70
#print axioms native_publishing_publication_iff_openings70
#print axioms parent_coordinate_form70
#print axioms native_publishing_forest_readers70
end PTOP.AspisPrivacyCertificate62
