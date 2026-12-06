import RegistryBankRead6
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_block_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem negative_tweak :
    aspis_core.field.M31.sub aspis_core.field.M31.ZERO
      aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK = ok 1051521018#u32 := by
  simp [aspis_core.field.M31.sub,aspis_core.field.M31.ZERO,
    aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK,aspis_core.field.P,
    lift,bind_ok,UScalar.size_def]
  apply UScalar.eq_of_val_eq
  simp [UScalar.size_def]

theorem field_add_value (a b : U32) (ha : I1.CanonM a) (hb : I1.CanonM b) :
    ∃ z, aspis_core.field.M31.add a b = ok z ∧
      z.val = if 2147483647 ≤ a.val+b.val then a.val+b.val-2147483647 else a.val+b.val := by
  have av : a.val < 2147483647 := ha
  have bv : b.val < 2147483647 := hb
  have sum := I1.add32_no_wrap a b (by omega)
  unfold aspis_core.field.M31.add
  simp only [lift,bind_ok]
  split
  · rename_i hbig
    have big : 2147483647 ≤ a.val+b.val := by
      simpa [aspis_core.field.P, UScalar.le_equiv, sum] using hbig
    refine ⟨_,rfl,?_⟩
    rw [if_pos big]
    have hs := I1.sub32_no_wrap (a.wrapping_add b) aspis_core.field.P
      (by simpa [aspis_core.field.P,sum] using big)
    simpa [aspis_core.field.P,sum] using hs
  · rename_i hsmall
    have small : ¬2147483647 ≤ a.val+b.val := by
      simpa [aspis_core.field.P, UScalar.le_equiv, sum] using hsmall
    exact ⟨_,rfl,by rw [if_neg small]; exact sum⟩

theorem canonical_tweak_cancel (a t : U32) (ha : I1.CanonM a)
    (h : m31_add a TWEAK = ok t) :
    aspis_core.field.M31.add t 1051521018#u32 = ok a := by
  have av : a.val < 2147483647 := ha
  have ht : aspis_core.field.M31.add a 1095962629#u32 = ok t := by
    simpa only [m31_add,TWEAK,P,aspis_core.field.M31.add,aspis_core.field.P,lift,bind_ok] using h
  have ct := I1.field_add_canonical a 1095962629#u32 t ha (by unfold I1.CanonM; decide) ht
  obtain ⟨z,hz,vz⟩ := field_add_value a 1095962629#u32 ha (by unfold I1.CanonM; decide)
  have et : z = t := Result.ok_injective (hz.symm.trans ht)
  have tv : t.val = if 2147483647 ≤ a.val+1095962629 then a.val+1095962629-2147483647 else a.val+1095962629 := by
    simpa [et] using vz
  obtain ⟨out,hout,vout⟩ := field_add_value t 1051521018#u32 ct (by unfold I1.CanonM; decide)
  have ov : out.val = a.val := by
    change out.val = (if 2147483647 ≤ t.val+1051521018 then t.val+1051521018-2147483647 else t.val+1051521018) at vout
    split at tv <;> split at vout <;> omega
  have eq : out = a := UScalar.eq_of_val_eq ov
  exact hout.trans (congrArg ok eq)

#print axioms negative_tweak
#print axioms field_add_value
#print axioms canonical_tweak_cancel
end I2
