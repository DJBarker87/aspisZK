import AspisPrivacyCertificate63_69cq
import AspisPrivacyCertificate63_69cr
import AspisPrivacyCertificate63_65aq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 sourceHash35

/-- A hidden address without a coin role has a UNIQUE selected tape
producer on Good. All cover, producer and tagging suppliers are discharged.
ADDED facts are the original validity/width, Good, hiddenness and static kind. -/
theorem hidden_tape_unique69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u) (a : Bytes)
    (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a)
    (role_free_added : kindCoinRole65 (kindOf35 s0.publicInput.pubBytes.length a) = none) :
    ∃! i : Fin 28427056, Sum.inl i ∈ commonInventory69 s0 store publish0 x u ∧
      u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length a := by
  have absent_added := coin_read_absent65 (nativeHash68 s0 store x u)
    (withCoins50 s0 (jointCoins62 u)) store guard_added a role_free_added
  obtain ⟨w,window_added,coin_added | ⟨i,producer_added,unique_added⟩⟩ :=
    hidden_operand_role65 s0 store publish0 Dc67 guard_added c2width_added x u good_added a hidden_added
  · obtain ⟨cn,origin_added⟩ := coin_added
    exact False.elim (absent_added ⟨w,cn,origin_added⟩)
  · have value_added : u (.inl i) = w := producer_added.choose_spec.choose_spec.2.2
    refine ⟨i,⟨?_,?_⟩,?_⟩
    · apply (common_tape_selected_iff69 s0 store publish0 x u i).mpr
      refine ⟨?_,a,hidden_added,?_,?_⟩
      · simpa only [value_added] using producer_added
      · simpa only [value_added] using window_added
      · intro coin_added
        obtain ⟨cn,origin_added⟩ := coin_added
        exact absent_added ⟨_,cn,origin_added⟩
    · simpa only [value_added] using window_added
    · rintro j ⟨selected_added,window_j_added⟩
      have producer_j_added := ((common_tape_selected_iff69 s0 store publish0 x u j).mp selected_added).1
      have same_added : u (.inl j) = w := windows_equal69 _ _ _ _ window_j_added window_added
      rw [same_added] at producer_j_added
      exact unique_added j producer_j_added

#print axioms hidden_tape_unique69
end PTOP.AspisPrivacyCertificate62
