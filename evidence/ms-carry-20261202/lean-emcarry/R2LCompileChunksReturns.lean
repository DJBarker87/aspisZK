import R2LCompileByteReturns
import R2LCompilePublicCore
import R2LCompileFrontier

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

/-- A successful public continuation has traversed the preceding fields
without a Rust error. The Aeneas computation result is not erased. -/
theorem pass_public_returns (run : Result FieldsResult)
    (next : alloc.vec.Vec U8 → Result PublicBytesResult) (result : alloc.vec.Vec U8)
    (h : passPublic run next = ok (.Ok result)) :
    ∃ out, run = ok (.Ok (), out) ∧ next out = ok (.Ok result) := by
  unfold passPublic at h
  obtain ⟨⟨r, out⟩, hr, h⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Ok u => cases u; exact ⟨out, hr, h⟩
  | Err e => simp at h

def encodeChunks (values : List (List aspis_core.field.M31)) : List U8 :=
  values.flatMap encodeWords

/-- Exact successful bytes of an ordered frontier-like sequence. -/
theorem chunks_run_returns (values : List (List aspis_core.field.M31))
    (out result : alloc.vec.Vec U8)
    (h : chunksRun values out = ok (.Ok (), result)) :
    result.val = out.val ++ encodeChunks values := by
  induction values generalizing out with
  | nil =>
    have e := Result.ok_injective h
    cases e
    simp [encodeChunks]
  | cons xs rest ih =>
    unfold chunksRun fieldsThen at h
    obtain ⟨⟨r, out1⟩, hr, h⟩ := I1.bind_returns _ _ _ h
    cases r with
    | Ok u =>
      cases u
      have hp := fields_run_returns xs out out1 hr
      have hs := ih out1 h
      rw [hs, hp]
      simp only [encodeChunks, List.flatMap_cons, List.append_assoc]
    | Err e => simp at h

/-- Each of the twenty source rows has eight four-byte words. -/
theorem frontier_bytes_length
    (values : Array (Array aspis_core.field.M31 8#usize) 20#usize) :
    (encodeChunks (frontierWords values)).length = 640 := by
  have row : ∀ i : Nat, (values[i]!).val.length = 8 := fun i => (values[i]!).property
  simp only [frontierWords, encodeChunks, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_nil, encode_words_length, row]

#print axioms pass_public_returns
#print axioms chunks_run_returns
#print axioms frontier_bytes_length
end PTOP.R2L.Compile
