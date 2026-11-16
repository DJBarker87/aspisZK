import AspisMerklePaddingZero

/-! All-input source verdict: exact errors, checked offset and full-word prefix. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
attribute [local instance] Classical.propDecidable

def suffixSlice (nodes : Slice U8) (start : Nat) : Slice U8 :=
  Slice.from (nodes.val.drop start) (by
    have bound := nodes.length_ineq
    simp only [List.length_drop]
    omega)

theorem suffix_slice_read (nodes : Slice U8) (used : Usize) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      nodes {start := used} =
      if used.val ≤ nodes.val.length then .ok (suffixSlice nodes used.val) else .fail .undef := by
  simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    UScalar.le_equiv, Slice.length, suffixSlice, Aeneas.Std.Slice.drop]

theorem merkle_verdict_refines
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (counted : aspis_r1_cost_probe.multiproof.Counted) (nodes : Slice U8) :
    aspis_r1_cost_probe.verifier.candidate.merkle_verdict counted nodes =
      match counted with
      | .Malformed => .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
      | .Short => .ok (.Err aspis_r1_cost_probe.verifier.Error.Parse)
      | .Done root_ok used =>
        if used.val ≤ nodes.val.length then
          let prefixBytes := fullWordsPrefix (nodes.val.drop used.val)
          .ok (if prefixBytes ≠ List.replicate prefixBytes.length 0#u8 then
            .Err aspis_r1_cost_probe.verifier.Error.Parse
            else if root_ok then .Ok () else .Err aspis_r1_cost_probe.verifier.Error.Merkle)
        else .fail .undef := by
  cases counted with
  | Malformed => simp [aspis_r1_cost_probe.verifier.candidate.merkle_verdict]
  | Short => simp [aspis_r1_cost_probe.verifier.candidate.merkle_verdict]
  | Done root_ok used =>
    simp only [aspis_r1_cost_probe.verifier.candidate.merkle_verdict]
    rw [suffix_slice_read]
    by_cases available : used.val ≤ nodes.val.length
    · simp only [if_pos available, bind_ok]
      let tail := suffixSlice nodes used.val
      let ops :=
        aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
      have pure : ∀ chunk ∈ (chunks8 tail).chunks,
          ops.call_mut () chunk = .ok (nonzeroChunk chunk, ()) := by
        intro chunk member
        change aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool.call_mut
          () chunk = _
        rw [verdict_closure, if_pos (chunks8_lengths tail chunk member)]
      obtain ⟨next,anyEq⟩ := ContractAny ops tail (chunks8 tail) nonzeroChunk (chunks_exact8 tail) pure
      rw [chunks_exact8]
      simp only [bind_ok]
      rw [anyEq]
      simp only [bind_ok, Aeneas.Std.uncurry]
      rw [chunks8_nonzero]
      simp only [decide_eq_true_eq, tail, suffixSlice, Slice.from_val]
      by_cases nonzero : fullWordsPrefix (nodes.val.drop used.val) ≠
          List.replicate (fullWordsPrefix (nodes.val.drop used.val)).length 0#u8
      · simp only [if_pos nonzero]
      · simp only [if_neg nonzero]
        cases root_ok <;> rfl
    · simp [available, Bind.bind, bind_fail]

theorem suffix_empty_past_end :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (Slice.new U8) {start := 1#usize} = .fail .undef := by
  rw [suffix_slice_read]
  simp only [Slice.new_val, List.length_nil, show (1#usize).val = 1 by rfl,
    show ¬ (1 : Nat) ≤ 0 by omega, ↓reduceIte]

#print axioms suffix_empty_past_end
#print axioms suffix_slice_read
#print axioms merkle_verdict_refines
end AspisRefine.Merkle
end
