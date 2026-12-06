import R2LCompileChunksReturns

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem append_bytes_success (out : alloc.vec.Vec U8) (bytes : List U8)
    (h : out.val.length + bytes.length ≤ Usize.max) :
    ∃ result, appendBytes out bytes = ok result ∧
      result.val.length = out.val.length + bytes.length := by
  unfold appendBytes
  have hb : (out.val ++ bytes).length ≤ Usize.max := by simpa only [List.length_append] using h
  rw [dif_pos hb]
  exact ⟨_, rfl, by simp only [alloc.vec.Vec.from_val, List.length_append]⟩

theorem push_byte_success (out : alloc.vec.Vec U8) (byte : U8)
    (h : out.val.length + 1 ≤ Usize.max) :
    ∃ result, alloc.vec.Vec.push out byte = ok result ∧
      result.val.length = out.val.length + 1 := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · exact ⟨_, rfl, by simp only [alloc.vec.Vec.from_val, List.length_concat]⟩
  · simp_all

/-- Returningness for the exact fields model under its necessary canonicality
and Vec-size conditions. No blanket allocation or serialization law is used. -/
theorem fields_run_success (values : List aspis_core.field.M31)
    (canonical : ∀ value ∈ values, value < aspis_core.field.P)
    (out : alloc.vec.Vec U8) (size : out.val.length + 4 * values.length ≤ Usize.max) :
    ∃ result, fieldsRun values out = ok (.Ok (), result) ∧
      result.val.length = out.val.length + 4 * values.length := by
  induction values generalizing out with
  | nil => exact ⟨out, rfl, by simp⟩
  | cons value rest ih =>
    have hv := canonical value List.mem_cons_self
    have hr : ∀ v ∈ rest, v < aspis_core.field.P :=
      fun v hm => canonical v (List.mem_cons_of_mem _ hm)
    have hsize : out.val.length + 4 ≤ Usize.max := by
      simp only [List.length_cons] at size
      omega
    obtain ⟨out1, h1, hl1⟩ := append_bytes_success out (wordBytes value)
      (by rw [word_bytes_length]; exact hsize)
    rw [word_bytes_length] at hl1
    obtain ⟨result, hresult, hlen⟩ := ih hr out1 (by
      simp only [List.length_cons] at size
      omega)
    refine ⟨result, ?_, ?_⟩
    · rw [fieldsRun, if_neg (show ¬ value ≥ aspis_core.field.P from not_le_of_gt hv), h1]
      simpa only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] using hresult
    · simp only [List.length_cons]
      omega

/-- Returningness for arbitrary ordered digest rows with an exact byte budget. -/
theorem chunks_run_success (values : List (List aspis_core.field.M31))
    (canonical : ∀ row ∈ values, ∀ v ∈ row, v < aspis_core.field.P)
    (out : alloc.vec.Vec U8)
    (size : out.val.length + (encodeChunks values).length ≤ Usize.max) :
    ∃ result, chunksRun values out = ok (.Ok (), result) ∧
      result.val.length = out.val.length + (encodeChunks values).length := by
  induction values generalizing out with
  | nil => exact ⟨out, rfl, by simp [encodeChunks]⟩
  | cons row rest ih =>
    have hsize : out.val.length + 4 * row.length ≤ Usize.max := by
      simp only [encodeChunks, List.flatMap_cons, List.length_append,
        encode_words_length] at size
      omega
    obtain ⟨out1, h1, hl1⟩ := fields_run_success row (canonical row List.mem_cons_self) out hsize
    have hr := fun r hm => canonical r (List.mem_cons_of_mem _ hm)
    obtain ⟨result, hresult, hlen⟩ := ih hr out1 (by
      simp only [encodeChunks, List.flatMap_cons, List.length_append,
        encode_words_length] at size ⊢
      omega)
    refine ⟨result, ?_, ?_⟩
    · rw [chunksRun, fieldsThen, h1]
      simpa only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] using hresult
    · simp only [encodeChunks, List.flatMap_cons, List.length_append, encode_words_length] at *
      omega

#print axioms append_bytes_success
#print axioms push_byte_success
#print axioms fields_run_success
#print axioms chunks_run_success
end PTOP.R2L.Compile
