import AspisSamplerCanonical
import AspisParserHeader

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_terminal

/-- Small fixed-format arithmetic, independent of platform word width. -/
theorem afterstate_bytes : POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES = .ok 688#usize := by
  rw [POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES, POOL_V1_PAIR_VERIFIED_AFTERSTATE_PAYLOAD_BYTES]
  exact Parser.usize_add_result _ _ _ (by decide)

theorem proof_bytes : aspis_r1_cost_probe.verifier.candidate.one_tx.format.PROOF_BYTES =
    .ok 55815#usize := Parser.packed_proof_bytes

theorem slice_eq_of_ne_false (a b : Slice U8)
    (h : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = .ok false) :
    a.val = b.val := by
  change (do let eq ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b
             Result.ok (!eq)) = .ok false at h
  obtain ⟨eq,he,h⟩ := bind_ok_inv _ _ _ h
  have heq : eq = true := by cases eq <;> simp_all
  subst eq
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (by intro x y; simp)
  rw [he] at hs
  have hab : a = b := by simpa using hs
  exact congrArg Slice.val hab

def afterstatePrefix (bytes : Slice U8) : Slice U8 :=
  Slice.from (bytes.val.take 688) (by simp only [List.length_take]; exact (Nat.min_le_right _ _).trans bytes.property)

/-- Accepted buffers decode and re-encode the exact candidateSlice, with an S2 tag. -/
theorem scan_proof_buffer_success (bytes : Slice U8) (s : r1_pool_adapter.ScannedAsqaProof)
    (h : r1_pool_adapter.scan_proof_buffer bytes = .ok (.Ok s)) :
    bytes.val.length = 56503 ∧ s.proof_length = 55815#usize ∧
    decode_pool_v1_pair_verified_afterstate_v1 (afterstatePrefix bytes) = .ok (.Ok s.candidate_afterstate) ∧
    (∃ encoded, encode_pool_v1_pair_verified_afterstate_v1 s.candidate_afterstate = .ok (.Ok encoded) ∧
      encoded.val = (afterstatePrefix bytes).val) ∧ bytes.val[696]? = some 2#u8 := by
  unfold r1_pool_adapter.scan_proof_buffer at h
  rw [proof_bytes] at h
  simp only [bind_ok] at h
  rw [afterstate_bytes] at h
  simp only [bind_ok] at h
  have hc : Usize.checked_add 688#usize 55815#usize = some 56503#usize := by
    unfold Usize.checked_add core.num.checked_add_UScalar
    rw [Parser.usize_add_result 688#usize 55815#usize 56503#usize (by decide)]
    rfl
  simp only [hc,lift,bind_ok] at h
  split at h
  · have he := Result.ok_injective h; cases he
  · rename_i hlen
    have hlen' : bytes.val.length = 56503 := by simpa using hlen
    have hw := Parser.usize_wrapping_add_eq 0#usize 688#usize 688#usize (by decide)
    rw [hw] at h
    obtain ⟨candidateSlice,hp,h⟩ := bind_ok_inv _ _ _ h
    have hcandidateSlice : candidateSlice = afterstatePrefix bytes := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,Slice.subslice] at hp
      split at hp
      · have he := Result.ok_injective hp
        rw [← he]
        rw [Slice.eq_iff]
        simp [afterstatePrefix,List.slice]
      · have he := congrArg Result.match hp; simp at he
    subst candidateSlice
    obtain ⟨decoded,hd,h⟩ := bind_ok_inv _ _ _ h
    cases decoded with
    | Err e =>
      simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        r1_pool_adapter.scan_proof_buffer.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairVerifierTransportErrorV1ProgramError,
        r1_pool_adapter.scan_proof_buffer.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairVerifierTransportErrorV1ProgramError.call_once] at h
    | Ok val =>
      simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨encoded,he,h⟩ := bind_ok_inv _ _ _ h
      cases encoded with
      | Err e =>
        simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          r1_pool_adapter.scan_proof_buffer.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairVerifierTransportErrorV1ProgramError,
          r1_pool_adapter.scan_proof_buffer.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairVerifierTransportErrorV1ProgramError.call_once] at h
      | Ok encoded =>
        simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        obtain ⟨slice,hsl,h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨ne,hn,h⟩ := bind_ok_inv _ _ _ h
        split at h
        · have he := Result.ok_injective h; cases he
        · rename_i hnfalse
          have hnf : ne = false := by simpa using hnfalse
          subst ne
          have hequal := slice_eq_of_ne_false slice (afterstatePrefix bytes) hn
          have hw8 := Parser.usize_wrapping_add_eq 688#usize 8#usize 696#usize (by decide)
          rw [hw8] at h
          obtain ⟨tag,ht,h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨s2,hs2,h⟩ := bind_ok_inv _ _ _ h
          split at h
          · have he := Result.ok_injective h; cases he
          · have heout := Result.ok_injective h
            cases heout
            refine ⟨hlen',rfl,hd,⟨encoded,he,?_⟩,?_⟩
            · have hslice : slice = Array.to_slice encoded := Result.ok_injective hsl.symm
              rw [hslice] at hequal
              simpa only [Array.to_slice,Slice.from_val] using hequal
            · have hs2' : s2 = 2#u8 := by simpa [aspis_r1_cost_probe.transport.Variant.tag] using hs2.symm
              have htag : tag = s2 := UScalar.val_eq_imp _ _ (by simpa using ‹¬ (tag != s2) = true›)
              rw [htag,hs2'] at ht
              cases hb : bytes.val[696]? with
              | none => simp [Slice.index_usize,hb] at ht
              | some b =>
                have he : b = 2#u8 := by simpa [Slice.index_usize,hb] using ht
                simp [he]

/-- All buffers outside the fixed format length are cleanly rejected. -/
theorem scan_proof_buffer_wrong_length (bytes : Slice U8) (h : bytes.val.length ≠ 56503) :
    r1_pool_adapter.scan_proof_buffer bytes =
      .ok (.Err solana_program_error.ProgramError.InvalidAccountData) := by
  unfold r1_pool_adapter.scan_proof_buffer
  rw [proof_bytes]
  simp only [bind_ok]
  rw [afterstate_bytes]
  simp only [bind_ok]
  have hc : Usize.checked_add 688#usize 55815#usize = some 56503#usize := by
    unfold Usize.checked_add core.num.checked_add_UScalar
    rw [Parser.usize_add_result 688#usize 55815#usize 56503#usize (by decide)]
    rfl
  simp [hc,lift,h]

#print axioms afterstate_bytes
#print axioms proof_bytes
#print axioms slice_eq_of_ne_false
#print axioms scan_proof_buffer_success
#print axioms scan_proof_buffer_wrong_length
end AspisRefine.Adapter
