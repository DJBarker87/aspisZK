import AspisPoolDigestRoundtrip

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.atomic_statement

theorem m31_bytes_canonical (x : U32) (hx : x < aspis_core.field.P) :
    aspis_core.field.M31.from_le_bytes (core.num.U32.to_le_bytes x) = .ok (some x) := by
  have hg : ¬ x ≥ aspis_core.field.P := by
    simp only [ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv] at hx ⊢
    omega
  simp [aspis_core.field.M31.from_le_bytes, Aeneas.Std.lift, u32_bytes_roundtrip, hg]
  simpa only [UScalar.lt_equiv] using hx

/-- Fixed eight-word parser inverse, with symbolic canonical coordinates. -/
theorem digest_decode_eight (a0 a1 a2 a3 a4 a5 a6 a7 : U32)
    (h0 : a0 < aspis_core.field.P)
    (h1 : a1 < aspis_core.field.P)
    (h2 : a2 < aspis_core.field.P)
    (h3 : a3 < aspis_core.field.P)
    (h4 : a4 < aspis_core.field.P)
    (h5 : a5 < aspis_core.field.P)
    (h6 : a6 < aspis_core.field.P)
    (h7 : a7 < aspis_core.field.P)
    : decode_digest_canonical (digestBytes8 a0 a1 a2 a3 a4 a5 a6 a7) =
      .ok (.Ok (Array.make 8#usize [a0,a1,a2,a3,a4,a5,a6,a7])) := by
  obtain ⟨b0,b1,b2,b3, hs0⟩ := List.length_eq_four.mp (word_bytes_length a0)
  have hw0 : aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b0,b1,b2,b3]) = .ok (some a0) := by
    have he : Array.make 4#usize [b0,b1,b2,b3] = core.num.U32.to_le_bytes a0 := by
      apply Aeneas.Std.Array.ext
      simpa using hs0.symm
    rw [he]
    exact m31_bytes_canonical a0 h0
  obtain ⟨b4,b5,b6,b7, hs1⟩ := List.length_eq_four.mp (word_bytes_length a1)
  have hw1 : aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b4,b5,b6,b7]) = .ok (some a1) := by
    have he : Array.make 4#usize [b4,b5,b6,b7] = core.num.U32.to_le_bytes a1 := by
      apply Aeneas.Std.Array.ext
      simpa using hs1.symm
    rw [he]
    exact m31_bytes_canonical a1 h1
  obtain ⟨b8,b9,b10,b11, hs2⟩ := List.length_eq_four.mp (word_bytes_length a2)
  have hw2 : aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b8,b9,b10,b11]) = .ok (some a2) := by
    have he : Array.make 4#usize [b8,b9,b10,b11] = core.num.U32.to_le_bytes a2 := by
      apply Aeneas.Std.Array.ext
      simpa using hs2.symm
    rw [he]
    exact m31_bytes_canonical a2 h2
  obtain ⟨b12,b13,b14,b15, hs3⟩ := List.length_eq_four.mp (word_bytes_length a3)
  have hw3 : aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b12,b13,b14,b15]) = .ok (some a3) := by
    have he : Array.make 4#usize [b12,b13,b14,b15] = core.num.U32.to_le_bytes a3 := by
      apply Aeneas.Std.Array.ext
      simpa using hs3.symm
    rw [he]
    exact m31_bytes_canonical a3 h3
  obtain ⟨b16,b17,b18,b19, hs4⟩ := List.length_eq_four.mp (word_bytes_length a4)
  have hw4 : aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b16,b17,b18,b19]) = .ok (some a4) := by
    have he : Array.make 4#usize [b16,b17,b18,b19] = core.num.U32.to_le_bytes a4 := by
      apply Aeneas.Std.Array.ext
      simpa using hs4.symm
    rw [he]
    exact m31_bytes_canonical a4 h4
  obtain ⟨b20,b21,b22,b23, hs5⟩ := List.length_eq_four.mp (word_bytes_length a5)
  have hw5 : aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b20,b21,b22,b23]) = .ok (some a5) := by
    have he : Array.make 4#usize [b20,b21,b22,b23] = core.num.U32.to_le_bytes a5 := by
      apply Aeneas.Std.Array.ext
      simpa using hs5.symm
    rw [he]
    exact m31_bytes_canonical a5 h5
  obtain ⟨b24,b25,b26,b27, hs6⟩ := List.length_eq_four.mp (word_bytes_length a6)
  have hw6 : aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b24,b25,b26,b27]) = .ok (some a6) := by
    have he : Array.make 4#usize [b24,b25,b26,b27] = core.num.U32.to_le_bytes a6 := by
      apply Aeneas.Std.Array.ext
      simpa using hs6.symm
    rw [he]
    exact m31_bytes_canonical a6 h6
  obtain ⟨b28,b29,b30,b31, hs7⟩ := List.length_eq_four.mp (word_bytes_length a7)
  have hw7 : aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b28,b29,b30,b31]) = .ok (some a7) := by
    have he : Array.make 4#usize [b28,b29,b30,b31] = core.num.U32.to_le_bytes a7 := by
      apply Aeneas.Std.Array.ext
      simpa using hs7.symm
    rw [he]
    exact m31_bytes_canonical a7 h7
  simp [decode_digest_canonical, digestBytes8, Array.index_usize, bind_ok,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
    hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]

theorem digest_check_eight (a0 a1 a2 a3 a4 a5 a6 a7 : U32) :
    aspis_statement.pool_v1.payment_relation.digest_is_canonical
      (Array.make 8#usize [a0,a1,a2,a3,a4,a5,a6,a7]) = .ok true ↔
    a0 < aspis_core.field.P ∧ a1 < aspis_core.field.P ∧ a2 < aspis_core.field.P ∧ a3 < aspis_core.field.P ∧ a4 < aspis_core.field.P ∧ a5 < aspis_core.field.P ∧ a6 < aspis_core.field.P ∧ a7 < aspis_core.field.P := by
  simp [aspis_statement.pool_v1.payment_relation.digest_is_canonical,
    Array.index_usize, bind_ok] <;> split_ifs <;> simp_all


/-- The emitted digest encoder/decoder round trip on its checked domain. -/
theorem digest_codec_roundtrip (a : Array U32 8#usize)
    (hc : aspis_statement.pool_v1.payment_relation.digest_is_canonical a = .ok true) :
    decode_digest_canonical (digestEncoderBytes a) = .ok (.Ok a) := by
  rw [digest_encoder_bytes]
  have he := digest_eight a
  rw [he] at hc
  have hs := (digest_check_eight _ _ _ _ _ _ _ _).mp hc
  rw [digest_decode_eight _ _ _ _ _ _ _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2]
  rw [← he]

#print axioms m31_bytes_canonical
#print axioms digest_decode_eight
#print axioms digest_check_eight
#print axioms digest_codec_roundtrip
end AspisRefine.Pool
