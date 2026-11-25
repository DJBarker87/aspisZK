import SourcePortFieldAddSub
import SourcePortReduce
namespace PVSourcePort.M31
open Aeneas Aeneas.Std Result ProverAspis
abbrev K := ZMod P
def decode (a : F) : K := a.val
 theorem add_residue (PlatformWord64 : System.Platform.numBits = 64)
    (a b : F) (ha : Canonical a) (hb : Canonical b) :
    ∃ z, aspis_core.field.M31.add a b = ok z ∧ Canonical z ∧
      decode z = decode a + decode b := by
  obtain ⟨z, he, hv, hc⟩ := add_canonical PlatformWord64 a b ha hb
  refine ⟨z, he, hc, ?_⟩
  simp [decode, hv]
 theorem sub_residue (PlatformWord64 : System.Platform.numBits = 64)
    (a b : F) (ha : Canonical a) (hb : Canonical b) :
    ∃ z, aspis_core.field.M31.sub a b = ok z ∧ Canonical z ∧
      decode z = decode a - decode b := by
  obtain ⟨z, he, hv, hc⟩ := sub_canonical PlatformWord64 a b ha hb
  refine ⟨z, he, hc, ?_⟩
  have h : b.val ≤ a.val + P := by unfold Canonical at hb; omega
  simp [decode, hv, Nat.cast_sub h, K]
 def negWord (a : F) : F := if a = 0#u32 then 0#u32 else U32.wrapping_sub aspis_core.field.P a
 theorem neg_eq (a : F) : aspis_core.field.M31.neg a = ok (negWord a) := by
  simp only [aspis_core.field.M31.neg, negWord, lift, bind_tc_ok, bind_ok]
  split <;> rfl
 theorem neg_residue (a : F) (ha : Canonical a) :
    ∃ z, aspis_core.field.M31.neg a = ok z ∧ Canonical z ∧ decode z = -decode a := by
  refine ⟨negWord a, neg_eq a, ?_⟩
  by_cases h : a = 0#u32
  · subst a
    simp [negWord, Canonical, decode, P]
  · have hp : aspis_core.field.P.val = P := by unfold aspis_core.field.P; rfl
    have hv : (U32.wrapping_sub aspis_core.field.P a).val = P - a.val := by
      rw [wrap_sub_val _ _ (by rw [hp]; unfold Canonical at ha; omega), hp]
    have hz : a.val ≠ 0 := by
      intro e
      apply h
      apply UScalar.eq_of_val_eq
      simpa using e
    have hb : a.val ≤ P := by unfold Canonical at ha; omega
    simp only [negWord, h, if_false, Canonical, decode, hv]
    constructor
    · omega
    · rw [Nat.cast_sub hb]
      simp [K]
 theorem mul_product_val (a b : F) (ha : Canonical a) (hb : Canonical b) :
    (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val * b.val := by
  have hp : a.val * b.val < 2^64 := by
    unfold Canonical P at *
    nlinarith
  rw [U64.wrapping_mul_val_eq, U32.cast_U64_val_eq, U32.cast_U64_val_eq,
    UScalar.size_def, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hp]
 theorem mul_residue (a b : F) (ha : Canonical a) (hb : Canonical b) :
    ∃ z, aspis_core.field.M31.mul a b = ok z ∧ Canonical z ∧
      decode z = decode a * decode b := by
  let product := U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)
  obtain ⟨z, he, _, hc, hv⟩ := Reduce.extracted_reduce_u64_corresponds product
  refine ⟨z, ?_, hc, ?_⟩
  · simp only [aspis_core.field.M31.mul, lift, bind_tc_ok, bind_ok]
    rw [he, bind_ok]
  · change (z.val : K) = (a.val : K) * (b.val : K)
    change (z.val : K) = (product.val : K) at hv
    rw [hv, mul_product_val a b ha hb, Nat.cast_mul]
@[step] theorem add_spec (PlatformWord64 : System.Platform.numBits = 64)
    (a b : F) (ha : Canonical a) (hb : Canonical b) :
    aspis_core.field.M31.add a b ⦃ z => Canonical z ∧ decode z = decode a + decode b ⦄ := by
  obtain ⟨z, he, hc, hv⟩ := add_residue PlatformWord64 a b ha hb
  rw [he]; exact (WP.spec_ok z).mpr ⟨hc, hv⟩
@[step] theorem sub_spec (PlatformWord64 : System.Platform.numBits = 64)
    (a b : F) (ha : Canonical a) (hb : Canonical b) :
    aspis_core.field.M31.sub a b ⦃ z => Canonical z ∧ decode z = decode a - decode b ⦄ := by
  obtain ⟨z, he, hc, hv⟩ := sub_residue PlatformWord64 a b ha hb
  rw [he]; exact (WP.spec_ok z).mpr ⟨hc, hv⟩
@[step] theorem neg_spec (a : F) (ha : Canonical a) :
    aspis_core.field.M31.neg a ⦃ z => Canonical z ∧ decode z = -decode a ⦄ := by
  obtain ⟨z, he, hc, hv⟩ := neg_residue a ha
  rw [he]; exact (WP.spec_ok z).mpr ⟨hc, hv⟩
@[step] theorem mul_spec (a b : F) (ha : Canonical a) (hb : Canonical b) :
    aspis_core.field.M31.mul a b ⦃ z => Canonical z ∧ decode z = decode a * decode b ⦄ := by
  obtain ⟨z, he, hc, hv⟩ := mul_residue a b ha hb
  rw [he]; exact (WP.spec_ok z).mpr ⟨hc, hv⟩
#print axioms add_residue
#print axioms sub_residue
#print axioms neg_eq
#print axioms neg_residue
#print axioms mul_product_val
#print axioms mul_residue
#print axioms add_spec
#print axioms sub_spec
#print axioms neg_spec
#print axioms mul_spec
end PVSourcePort.M31
