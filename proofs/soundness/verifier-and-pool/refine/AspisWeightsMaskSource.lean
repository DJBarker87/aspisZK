import AspisWeightsGroupRefine

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine.Relation

/-- This checks twelve 16-bit constants, without field arithmetic. -/
theorem weights_mask_source (g : Fin 12) :
    (arrayAt weights.S2_INACTIVE_MASKS g).val = AspisWeightsInactive.masks g := by
  fin_cases g <;> simp [arrayAt,weights.S2_INACTIVE_MASKS,AspisWeightsInactive.masks]

/-- The emitted mask test; the cursor remains a machine integer. -/
def weightsMaskTest (g : Fin 12) (bit : Usize) : Bool :=
  (arrayAt weights.S2_INACTIVE_MASKS g &&&
    U16.wrapping_shl 1#u16 (UScalar.cast .U32 bit)) != 0#u16

def weightsMaskTest32 (g : Fin 12) (bit : U32) : Bool :=
  (arrayAt weights.S2_INACTIVE_MASKS g &&& U16.wrapping_shl 1#u16 bit) != 0#u16

/-- All 192 small table bits, independent of all field values. -/
theorem weights_mask_test_finite (g : Fin 12) (b : Fin 16) :
    weightsMaskTest32 g (U32.ofNat b.val (by scalar_tac)) =
      (AspisWeightsInactive.masks g).testBit b.val := by
  unfold weightsMaskTest32 weights.S2_INACTIVE_MASKS AspisWeightsInactive.masks arrayAt
  fin_cases g <;> fin_cases b <;> decide +kernel

theorem weights_mask_test (g : Fin 12) (bit : Usize) (hb : bit.val < 16) :
    weightsMaskTest g bit = (AspisWeightsInactive.masks g).testBit bit.val := by
  have h := weights_mask_test_finite g ⟨bit.val,hb⟩
  have he : UScalar.cast .U32 bit = U32.ofNat bit.val (by scalar_tac) := by
    apply UScalar.val_eq_imp
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 bit (by change bit.val < 4294967296; omega)]
    scalar_tac
  simpa only [weightsMaskTest,he,weightsMaskTest32] using h

#print axioms weights_mask_source
#print axioms weights_mask_test_finite
#print axioms weights_mask_test
end AspisRefine
