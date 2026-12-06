import R2LCompileFieldsChain

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

/-- Recover the exact appended list from a successful checked byte append. -/
theorem append_bytes_returns (out result : alloc.vec.Vec U8) (bytes : List U8)
    (h : appendBytes out bytes = ok result) : result.val = out.val ++ bytes := by
  unfold appendBytes at h
  split at h
  · have e := Result.ok_injective h
    subst result
    exact alloc.vec.Vec.from_val _ _
  · simp at h

/-- Recover the exact appended byte from a successful selected Vec.push. -/
theorem push_byte_returns (out result : alloc.vec.Vec U8) (byte : U8)
    (h : alloc.vec.Vec.push out byte = ok result) : result.val = out.val ++ [byte] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h
    subst result
    simp only [alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at h

def encodeWords (values : List aspis_core.field.M31) : List U8 :=
  values.flatMap wordBytes

theorem encode_words_length (values : List aspis_core.field.M31) :
    (encodeWords values).length = 4 * values.length := by
  induction values with
  | nil => rfl
  | cons v vs ih =>
    simp only [encodeWords, List.flatMap_cons, List.length_append, word_bytes_length,
      List.length_cons] at *
    omega

/-- Successful fields output contains exactly the ordered source bytes.
No returningness, canonicality or allocation law is inferred here. -/
theorem fields_run_returns (values : List aspis_core.field.M31)
    (out result : alloc.vec.Vec U8)
    (h : fieldsRun values out = ok (.Ok (), result)) :
    result.val = out.val ++ encodeWords values := by
  induction values generalizing out with
  | nil =>
    have e := Result.ok_injective h
    cases e
    simp [encodeWords]
  | cons value rest ih =>
    rw [fieldsRun] at h
    split at h
    · simp at h
    · obtain ⟨out1, h1, h⟩ := I1.bind_returns _ _ _ h
      have hp := append_bytes_returns out out1 (wordBytes value) h1
      have hs := ih out1 h
      rw [hs, hp]
      simp only [encodeWords, List.flatMap_cons, List.append_assoc]

#print axioms append_bytes_returns
#print axioms push_byte_returns
#print axioms encode_words_length
#print axioms fields_run_returns
end PTOP.R2L.Compile
