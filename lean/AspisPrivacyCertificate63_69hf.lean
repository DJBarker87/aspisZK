import AspisPrivacyCertificate63_69he
import AspisPrivacyCertificate63_69gv
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 sourceHash35

/-- Exact final reduction of compatibility after producer eligibility,
physical consumption, coin selection and dynamic coin-origin exclusion are
DISCHARGED. The remaining actual hidden-consumer/window comparison is OPEN.
This theorem introduces no assumed compatibility or selected-producer row. -/
theorem common_compatible_native_use_iff69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) :
    GoodCompatible65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0) ↔
    ∀ x u v, Good65 s0 store publish0 Dc67 x u → Good65 s0 store publish0 Dc67 x v →
      classMap62 s0 store x u = classMap62 s0 store x v →
      (∀ j, j ∉ commonInventory69 s0 store publish0 x u →
        j ∉ commonInventory69 s0 store publish0 x v → u j = v j) →
      ∀ i : Fin 28427056,
      SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i →
      ((∃ e ∈ nativeHistory68 s0 store x u,
        hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 ∧
        u (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length e.1.2 ∧
        siteCoin69 (callSite36s e.1.1).2 = none) ↔
       (∃ e ∈ nativeHistory68 s0 store x v,
        hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) v) e.1.2 ∧
        v (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length e.1.2 ∧
        siteCoin69 (callSite36s e.1.1).2 = none)) := by
  rw [common_compatible_tape_iff69 s0 store publish0 precheck_added]
  constructor
  · intro tape_added x u v left_good_added right_good_added class_added overlap_added i producer_added
    have selected_added : Sum.inl i ∈ commonInventory69 s0 store publish0 x u ↔
        Sum.inl i ∈ commonInventory69 s0 store publish0 x v := by
      simpa only [commonInventory69,taggedClosedInventory65,coinFillClosure_tape65] using
        tape_added x u v left_good_added right_good_added class_added overlap_added i
    have producer_iff_added := native_producer_same_class69 s0 store publish0 x u v guard_added precheck_added
      c2width_added left_good_added right_good_added class_added overlap_added i
    constructor
    · intro use_added
      exact ((common_tape_native_use_iff69 s0 store publish0 x v guard_added precheck_added c2width_added i).mp
        (selected_added.mp ((common_tape_native_use_iff69 s0 store publish0 x u guard_added precheck_added c2width_added i).mpr
          ⟨producer_added,use_added⟩))).2
    · intro use_added
      exact ((common_tape_native_use_iff69 s0 store publish0 x u guard_added precheck_added c2width_added i).mp
        (selected_added.mpr ((common_tape_native_use_iff69 s0 store publish0 x v guard_added precheck_added c2width_added i).mpr
          ⟨producer_iff_added.mp producer_added,use_added⟩))).2
  · intro use_iff_added x u v left_good_added right_good_added class_added overlap_added i
    have producer_iff_added := native_producer_same_class69 s0 store publish0 x u v guard_added precheck_added
      c2width_added left_good_added right_good_added class_added overlap_added i
    have selected_added : Sum.inl i ∈ commonInventory69 s0 store publish0 x u ↔
        Sum.inl i ∈ commonInventory69 s0 store publish0 x v := by
      constructor
      · intro selected_added
        obtain ⟨producer_added,use_added⟩ :=
          (common_tape_native_use_iff69 s0 store publish0 x u guard_added precheck_added c2width_added i).mp selected_added
        exact (common_tape_native_use_iff69 s0 store publish0 x v guard_added precheck_added c2width_added i).mpr
          ⟨producer_iff_added.mp producer_added,
            (use_iff_added x u v left_good_added right_good_added class_added overlap_added i producer_added).mp use_added⟩
      · intro selected_added
        obtain ⟨producer_added,use_added⟩ :=
          (common_tape_native_use_iff69 s0 store publish0 x v guard_added precheck_added c2width_added i).mp selected_added
        have left_producer_added := producer_iff_added.mpr producer_added
        exact (common_tape_native_use_iff69 s0 store publish0 x u guard_added precheck_added c2width_added i).mpr
          ⟨left_producer_added,
            (use_iff_added x u v left_good_added right_good_added class_added overlap_added i left_producer_added).mpr use_added⟩
    simpa only [commonInventory69,taggedClosedInventory65,coinFillClosure_tape65] using selected_added
#print axioms common_compatible_native_use_iff69
end PTOP.AspisPrivacyCertificate62
