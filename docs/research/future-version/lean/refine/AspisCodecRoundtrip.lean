import AspisCodecEncode

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

theorem wide_from_limbs_canonical (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    aspis_core.field.wide_exact.WideExact.from_limbs
      (Array.make 8#usize [x.c0.c0.a,x.c0.c0.b,x.c0.c1.a,x.c0.c1.b,
        x.c1.c0.a,x.c1.c0.b,x.c1.c1.a,x.c1.c1.b]) = Result.ok (some x) := by
  rcases hx with ⟨⟨⟨h0,h1⟩,⟨h2,h3⟩⟩,⟨⟨h4,h5⟩,⟨h6,h7⟩⟩⟩
  rw [wide_from_limbs_words]
  simp only [CanonM31,AspisV8R15.ExactTowerBase.P] at h0 h1 h2 h3 h4 h5 h6 h7
  simp [ge_iff_le,UScalar.le_equiv,aspis_core.field.P,
    Nat.not_le_of_gt h0,Nat.not_le_of_gt h1,Nat.not_le_of_gt h2,Nat.not_le_of_gt h3,
    Nat.not_le_of_gt h4,Nat.not_le_of_gt h5,Nat.not_le_of_gt h6,Nat.not_le_of_gt h7,
    codecWideWords]

/-- Emitted writer/reader round trip on exactly the canonical source domain. -/
theorem wide_codec_roundtrip (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    aspis_core.field.wide_exact.WideExact.from_le_bytes (Array.to_slice (codecEncoderBytes x)) =
      Result.ok (some x) := by
  obtain ⟨b0,b1,b2,b3,hs0⟩ := List.length_eq_four.mp (codec_u32_bytes_length x.c0.c0.a)
  obtain ⟨b4,b5,b6,b7,hs1⟩ := List.length_eq_four.mp (codec_u32_bytes_length x.c0.c0.b)
  obtain ⟨b8,b9,b10,b11,hs2⟩ := List.length_eq_four.mp (codec_u32_bytes_length x.c0.c1.a)
  obtain ⟨b12,b13,b14,b15,hs3⟩ := List.length_eq_four.mp (codec_u32_bytes_length x.c0.c1.b)
  obtain ⟨b16,b17,b18,b19,hs4⟩ := List.length_eq_four.mp (codec_u32_bytes_length x.c1.c0.a)
  obtain ⟨b20,b21,b22,b23,hs5⟩ := List.length_eq_four.mp (codec_u32_bytes_length x.c1.c0.b)
  obtain ⟨b24,b25,b26,b27,hs6⟩ := List.length_eq_four.mp (codec_u32_bytes_length x.c1.c1.a)
  obtain ⟨b28,b29,b30,b31,hs7⟩ := List.length_eq_four.mp (codec_u32_bytes_length x.c1.c1.b)
  have hb : Array.to_slice (codecEncoderBytes x) = codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 := by
    apply Slice.ext
    simp only [Array.to_slice,Slice.from_val,codecEncoderBytes_val,codecSlice32,hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7]
    rfl
  rw [hb,wide_from_le_bytes_words]
  have hw0 : core.num.U32.from_le_bytes (Array.make 4#usize [b0,b1,b2,b3]) = x.c0.c0.a := by
    have ha : Array.make 4#usize [b0,b1,b2,b3] = core.num.U32.to_le_bytes x.c0.c0.a := by
      apply Aeneas.Std.Array.ext
      simpa using hs0.symm
    rw [ha,codec_u32_roundtrip]
  have hw1 : core.num.U32.from_le_bytes (Array.make 4#usize [b4,b5,b6,b7]) = x.c0.c0.b := by
    have ha : Array.make 4#usize [b4,b5,b6,b7] = core.num.U32.to_le_bytes x.c0.c0.b := by
      apply Aeneas.Std.Array.ext
      simpa using hs1.symm
    rw [ha,codec_u32_roundtrip]
  have hw2 : core.num.U32.from_le_bytes (Array.make 4#usize [b8,b9,b10,b11]) = x.c0.c1.a := by
    have ha : Array.make 4#usize [b8,b9,b10,b11] = core.num.U32.to_le_bytes x.c0.c1.a := by
      apply Aeneas.Std.Array.ext
      simpa using hs2.symm
    rw [ha,codec_u32_roundtrip]
  have hw3 : core.num.U32.from_le_bytes (Array.make 4#usize [b12,b13,b14,b15]) = x.c0.c1.b := by
    have ha : Array.make 4#usize [b12,b13,b14,b15] = core.num.U32.to_le_bytes x.c0.c1.b := by
      apply Aeneas.Std.Array.ext
      simpa using hs3.symm
    rw [ha,codec_u32_roundtrip]
  have hw4 : core.num.U32.from_le_bytes (Array.make 4#usize [b16,b17,b18,b19]) = x.c1.c0.a := by
    have ha : Array.make 4#usize [b16,b17,b18,b19] = core.num.U32.to_le_bytes x.c1.c0.a := by
      apply Aeneas.Std.Array.ext
      simpa using hs4.symm
    rw [ha,codec_u32_roundtrip]
  have hw5 : core.num.U32.from_le_bytes (Array.make 4#usize [b20,b21,b22,b23]) = x.c1.c0.b := by
    have ha : Array.make 4#usize [b20,b21,b22,b23] = core.num.U32.to_le_bytes x.c1.c0.b := by
      apply Aeneas.Std.Array.ext
      simpa using hs5.symm
    rw [ha,codec_u32_roundtrip]
  have hw6 : core.num.U32.from_le_bytes (Array.make 4#usize [b24,b25,b26,b27]) = x.c1.c1.a := by
    have ha : Array.make 4#usize [b24,b25,b26,b27] = core.num.U32.to_le_bytes x.c1.c1.a := by
      apply Aeneas.Std.Array.ext
      simpa using hs6.symm
    rw [ha,codec_u32_roundtrip]
  have hw7 : core.num.U32.from_le_bytes (Array.make 4#usize [b28,b29,b30,b31]) = x.c1.c1.b := by
    have ha : Array.make 4#usize [b28,b29,b30,b31] = core.num.U32.to_le_bytes x.c1.c1.b := by
      apply Aeneas.Std.Array.ext
      simpa using hs7.symm
    rw [ha,codec_u32_roundtrip]
  rw [hw0,hw1,hw2,hw3,hw4,hw5,hw6,hw7]
  exact wide_from_limbs_canonical x hx

/-- The literal emitted bytes equal the existing model encoder, not just an
arbitrary encoding of an isomorphic field value. -/
theorem wide_to_le_bytes_refines (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    ∃ bytes : Array U8 32#usize,
      aspis_core.field.wide_exact.WideExact.to_le_bytes x = Result.ok bytes ∧
      codecModelBytes (Array.to_slice bytes) = AspisR1.FoldedLeafCodec.encodeWide (absE x) := by
  refine ⟨codecEncoderBytes x,wide_encoder_returns x, ?_⟩
  obtain ⟨result,hr,he,hc⟩ := wide_from_le_bytes_refines (Array.to_slice (codecEncoderBytes x))
  rw [wide_codec_roundtrip x hx] at hr
  have hresult : result = some x := by
    symm
    simpa only [Result.ok.injEq] using hr
  rw [hresult] at he
  exact (AspisR1.FoldedLeafCodec.encodeWide_of_decode _ _ he.symm).symm

#print axioms wide_from_limbs_canonical
#print axioms wide_codec_roundtrip
#print axioms wide_to_le_bytes_refines
end AspisRefine
