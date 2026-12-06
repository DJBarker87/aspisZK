import AspisPoolSuccess

/-! Value unit (0.001 rule). A statement value is a count of units; the Pool moves
`value * unit` base units, where `unit = 10^(decimals - 3)` (1 for decimals up to 3).
These lemmas are about the emitted `vault.value_unit_from_decimals` and
`vault.value_to_base_units_v1`; they assume nothing about the token program. -/

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- The emitted unit table: decimals above 18 are rejected, otherwise the unit is
`10^(decimals - 3)` (natural subtraction, so 1 for decimals up to 3). -/
theorem value_unit_spec (d : U8) (u : U64)
    (h : vault.value_unit_from_decimals d = .ok (.Ok u)) :
    d.val ≤ 18 ∧ u.val = 10 ^ (d.val - 3) := by
  unfold vault.value_unit_from_decimals at h
  split at h
  all_goals try (have hu := core.result.Result.Ok.inj (Result.ok_injective h)
                 subst hu
                 constructor <;> decide)
  all_goals (exfalso
             cases hr : solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError.from
               error.PoolV1ProgramError.UnsupportedTokenConfiguration <;> simp [hr, bind_ok] at h)

theorem value_unit_pos (d : U8) (u : U64)
    (h : vault.value_unit_from_decimals d = .ok (.Ok u)) : 0 < u.val := by
  rw [(value_unit_spec d u h).2]
  positivity

theorem u64_from_u32_val (amount : U32) :
    (core.convert.num.FromU64U32.from amount).val = amount.val := by
  change (BitVec.setWidth 64 amount.bv).toNat = amount.val
  rw [BitVec.toNat_setWidth]
  simp only [UScalar.bv_toNat]
  apply Nat.mod_eq_of_lt
  have hb := amount.hSize
  simp only [UScalar.size, UScalarTy.numBits] at hb
  omega

/-- A successful conversion is exactly `value * unit` for the unit of the mint's decimals,
without overflow. -/
theorem value_to_base_units_spec (v : U32) (d : U8) (b : U64)
    (h : vault.value_to_base_units_v1 v d = .ok (.Ok b)) :
    ∃ unit : U64, vault.value_unit_from_decimals d = .ok (.Ok unit) ∧
      b.val = v.val * unit.val := by
  unfold vault.value_to_base_units_v1 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Ok unit =>
    refine ⟨unit, hr, ?_⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Aeneas.Std.lift] at h
    cases hm : U64.checked_mul (core.convert.num.FromU64U32.from v) unit with
    | none => simp only [hm] at h; accepted_steps h
    | some base =>
      simp only [hm] at h
      have hp := core.result.Result.Ok.inj (Result.ok_injective h)
      subst hp
      have mulSpec := U64.checked_mul_bv_spec (core.convert.num.FromU64U32.from v) unit
      rw [hm] at mulSpec
      rw [← u64_from_u32_val v]
      exact mulSpec.2.1
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

#print axioms value_unit_spec
#print axioms value_unit_pos
#print axioms value_to_base_units_spec
end AspisRefine.Pool
