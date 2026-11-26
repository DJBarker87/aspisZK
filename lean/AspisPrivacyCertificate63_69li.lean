import AspisPrivacyCertificate63_69hg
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
/-- Pure decoded-site exclusion, independent of native label projections. -/
theorem decoded_site_nonbinding69 (site : Site33) (decoded_added : siteWhole69 site = none) :
    site ≠ .poolBinding := by
  intro same_added
  subst site
  change (some WholeKind30.binding : Option WholeKind30) = none at decoded_added
  cases decoded_added

/-- Matched actual nonwhole, nonstatement sites have equal answers under the ORIGINAL endpoints.
Native ordinal and reader attachments are discharged internally. -/
theorem native_decoded_site_pair69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (publish0 : Publication → Pi) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : a ∈ nativeHistory68 s0 store x u)
    (right_read_added : b ∈ nativeHistory68 s0 store x v)
    (site_added : callSite36s a.1.1 = callSite36s b.1.1)
    (decoded_added : siteWhole69 (callSite36s a.1.1).2 = none)
    (nonstatement_added : (callSite36s a.1.1).2 ≠ .statement) : a.2 = b.2 := by
  have left_ordinal_added := native_ordinals68 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added a left_read_added
  have right_ordinal_added := native_ordinals68 (withCoins50 s0 (jointCoins62 v)) store (cut38 store)
    (fun t => v (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added b right_read_added
  have attempt_added := congrArg Prod.fst site_added
  rcases site_key68 _ _ _ _ left_ordinal_added right_ordinal_added (congrArg Prod.snd site_added) with
    same_added | binding_added
  · have occurrence_added : a.1.1 = b.1.1 := Prod.ext attempt_added (Prod.ext same_added.1 same_added.2)
    have left_value_added := nativeReader_mem63 (withCoins50 s0 (jointCoins62 u)) store (nativeHash68 s0 store x u) a left_read_added
    have right_value_added := nativeReader_mem63 (withCoins50 s0 (jointCoins62 v)) store (nativeHash68 s0 store x v) b right_read_added
    rw [occurrence_added] at left_value_added
    have reader_added := native_decoded_reader69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added b.1.1.1 b.1.1.2.1 b.1.1.2.2
      (by rw [← occurrence_added]; exact decoded_added)
      (by rw [← occurrence_added]; exact nonstatement_added)
    exact left_value_added.symm.trans (reader_added.trans right_value_added)
  · exact False.elim ((decoded_site_nonbinding69 _ decoded_added) binding_added)
#print axioms decoded_site_nonbinding69
#print axioms native_decoded_site_pair69
end PTOP.AspisPrivacyCertificate62
