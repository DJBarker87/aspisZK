import AspisGeometryNoWrap
import AspisM31Refine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

def firstBaseBytes4 (q : Array U8 480#usize) (n : Nat) : Array U8 4#usize :=
  Array.make 4#usize [q.val.getD n 0#u8,q.val.getD (n+1) 0#u8,
    q.val.getD (n+2) 0#u8,q.val.getD (n+3) 0#u8]
def firstBaseWord (q : Array U8 480#usize) (n : Nat) : U32 :=
  core.num.U32.from_le_bytes (firstBaseBytes4 q n)
def firstBaseWord64 (q : Array U8 480#usize) (n : Nat) : U64 :=
  UScalar.cast .U64 (firstBaseWord q n)

/-- Actual base_query reader, including all byte-address no-wrap proofs. -/
theorem first_base_read (q : Array U8 480#usize) (n : Usize) (hn : n.val+3 < 480) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
      q n = Result.ok (firstBaseWord64 q n.val) := by
  have ha (k : Usize) (hk : k.val ≤ 3) : (Usize.wrapping_add n k).val = n.val+k.val := by
    apply geometry_small_add
    omega
  have lr : q.val.length = 480 := by simp
  simp (disch := omega) [aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call,
    Array.index_usize,Aeneas.Std.lift,ha 1#usize (by decide),ha 2#usize (by decide),ha 3#usize (by decide),
    firstBaseWord64,firstBaseWord,firstBaseBytes4,List.getD,core.convert.num.FromU64U32.from,UScalar.cast]

theorem first_base_read_oob (q : Array U8 480#usize) (n : Usize) (hn : 480 ≤ n.val+3) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
      q n = Result.fail .arrayOutOfBounds := by
  have lr : q.val.length = 480 := by simp
  by_cases h : n.val < 480
  · have ha (k : Usize) (hk : k.val ≤ 3) : (Usize.wrapping_add n k).val = n.val+k.val := by
      apply geometry_small_add
      omega
    simp (disch := omega) [aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call,
      Array.index_usize,Aeneas.Std.lift,ha 1#usize (by decide),ha 2#usize (by decide),ha 3#usize (by decide)]
    cases q.val[n.val+1]? <;> cases q.val[n.val+2]? <;> simp only [bind_fail,bind_ok]
  · simp (disch := omega) [aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call,
      Array.index_usize]

theorem first_base_read_cases (q : Array U8 480#usize) (n : Usize) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call q n =
      if n.val+3 < 480 then Result.ok (firstBaseWord64 q n.val) else Result.fail .arrayOutOfBounds := by
  by_cases h : n.val+3 < 480
  · simp only [h,ite_true,first_base_read q n h]
  · simp only [h,ite_false,first_base_read_oob q n (by omega)]

/-- Fixed-width widening preserves every decoded word, without canonicality. -/
theorem first_base_word64_value (q : Array U8 480#usize) (n : Nat) :
    (firstBaseWord64 q n).val = (firstBaseWord q n).val := by
  exact U32.cast_U64_val_eq _

/-- Actual checked acceptance on the same four bytes derives the raw bound. -/
theorem first_base_word_canonical (q : Array U8 480#usize) (n : Nat) (x : aspis_core.field.M31)
    (scan : aspis_core.field.M31.from_le_bytes (firstBaseBytes4 q n) = Result.ok (some x)) :
    CanonM31 (firstBaseWord q n) := by
  by_cases h : firstBaseWord q n ≥ aspis_core.field.P
  · simp only [aspis_core.field.M31.from_le_bytes,bind_lift] at scan
    change (if firstBaseWord q n ≥ aspis_core.field.P then _ else _) = _ at scan
    simp only [h,ite_true,Result.ok.injEq] at scan
    cases scan
  · change ¬aspis_core.field.P.val ≤ (firstBaseWord q n).val at h
    rw [emitted_P_val] at h
    exact Nat.lt_of_not_ge h

#print axioms first_base_read
#print axioms first_base_read_oob
#print axioms first_base_read_cases
#print axioms first_base_word64_value
#print axioms first_base_word_canonical
end AspisRefine
