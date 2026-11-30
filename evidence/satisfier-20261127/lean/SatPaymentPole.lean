import SatModelPole

noncomputable section
namespace PTOP.Satisfier.Pole
open PTOP.Satisfier PTOP.Satisfier.Payment
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local irreducible] pre

/-- Bounded prime-limb injection; no concrete field arithmetic is evaluated. -/
theorem prime_limb_nonzero (n : Nat) (h0 : 0 < n) (hp : n < 2147483647) :
    ((n : Nat) : F) ≠ 0 := by
  intro hz
  have he : FieldInstanceVb.embed (n : FieldInstance54.M31) = FieldInstanceVb.embed 0 := by
    rw [map_natCast,map_zero]
    exact hz
  have hi := FieldInstanceVb.embed_injective he
  have hv := congrArg (fun z : FieldInstance54.M31 => z.val) hi
  have hm : n % 2147483647 = 0 := by
    simpa only [ZMod.val_natCast,ZMod.val_zero] using hv
  rw [Nat.mod_eq_of_lt hp] at hm
  exact (Nat.ne_of_gt h0) hm

/-- A concrete nonzero copy residual at this payment's actual model row.
This does not yet negate the full all-material cube equation. -/
theorem payment_row_pole (helper : F) :
    R0P.copyResidual
      (PTOP.TraceReadDecomposeP.accumulated
        (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 44))
        (R0P.copySelectors (R0P.rowSel 44)) 0 0 .privateTransfer)
      helper ((1124073481 : Nat) : F) ≠ 0 := by
  rw [actual_row_residual]
  exact mul_ne_zero
    (prime_limb_nonzero 2 (by omega) (by omega))
    (pow_ne_zero 2 (prime_limb_nonzero 1124073481 (by omega) (by omega)))

#print axioms prime_limb_nonzero
#print axioms payment_row_pole
end PTOP.Satisfier.Pole
end
