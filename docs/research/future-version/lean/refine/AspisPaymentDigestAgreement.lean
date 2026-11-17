import AspisPaymentCodecTransport

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std

/-- Field reader correspondence on every four-byte image. -/
theorem field_byte_read_agreement (a : Array U8 4#usize) :
    AspisX2.aspis_core.field.M31.from_le_bytes a = AspisX1.aspis_core.field.M31.from_le_bytes a := by
  unfold AspisX2.aspis_core.field.M31.from_le_bytes AspisX1.aspis_core.field.M31.from_le_bytes
    AspisX2.aspis_core.field.P AspisX1.aspis_core.field.P
  rfl

#print axioms field_byte_read_agreement

set_option hygiene false in
macro "codec_walk" : tactic => `(tactic|
  repeat' first
  | rfl
  | ((try simp_all only [field_byte_read_agreement,mapOuter_bind,mapOuter_ok,Aeneas.Std.bind_assoc,Aeneas.Std.bind_ok,mapInner,id_eq]) <;> first
     | rfl
     | (apply bind_same; intro x)
     | split))

/-- Both canonical digest readers preserve every outer effect. Their sole
inner rejection is NonCanonicalDigest. No canonicality premise is assumed. -/
theorem digest_read_agreement (a : Array U8 32#usize) :
    AspisX2.aspis_statement.atomic_statement.decode_digest_canonical a =
      mapDecoded id (fun _ => AspisX2.aspis_statement.atomic_statement.AtomicStatementError.NonCanonicalDigest)
        (AspisX1.aspis_statement.atomic_statement.decode_digest_canonical a) := by
  rw [mapDecoded_outer]
  unfold AspisX2.aspis_statement.atomic_statement.decode_digest_canonical
    AspisX1.aspis_statement.atomic_statement.decode_digest_canonical
  codec_walk

#print axioms digest_read_agreement
end AspisRefine.Payment.Codecs
