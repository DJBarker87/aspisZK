import AspisFinalRoundsParse
import AspisFinalRoundUpdate
import AspisFinalRoundScalar

set_option maxHeartbeats 600000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisFuture.StageD
open aspis_r1_cost_probe.verifier.candidate.one_tx

abbrev FinalRoundFlow := ControlFlow
  (core.ops.range.Range Usize × Transcript.T × aspis_core.field.wide_exact.WideExact ×
    Array aspis_core.field.QM31 6#usize)
  ((core.result.Result (aspis_core.field.wide_exact.WideExact × Array aspis_core.field.QM31 6#usize)
    aspis_r1_cost_probe.verifier.Error) × Transcript.T)

/-- Canonicality of any successful actual strict read, derived from P1-CODEC. -/
theorem final_round_read_canon (bytes : Slice U8) (z : aspis_core.field.wide_exact.WideExact)
    (hz : aspis_core.field.wide_exact.WideExact.from_le_bytes bytes = Result.ok (some z)) : CanonE z := by
  obtain ⟨o,ho,eo,co⟩ := wide_from_le_bytes_refines bytes
  rw [hz] at ho
  have he : o = some z := by simpa using ho.symm
  exact co z he

/-- Complete successful actual round body under dig H, on the successful
strict-decoder branch. The two read equalities are branch conditions;
canonicality is proved from them, not assumed separately. -/
theorem final_round_success (H : Oracle) (s : State)
    (certificate : Slice U8) (it : core.ops.range.Range Usize)
    (current c0 c2 : aspis_core.field.wide_exact.WideExact)
    (r : Array aspis_core.field.QM31 6#usize)
    (hb : it.start.val < 6) (he : it.end = 6#usize)
    (hlen : 64*it.start.val+64 ≤ certificate.val.length) (hc : CanonE current)
    (h0 : aspis_core.field.wide_exact.WideExact.from_le_bytes
      (codecTake 32 (finalRoundBytes certificate it.start.val)) = Result.ok (some c0))
    (h2 : aspis_core.field.wide_exact.WideExact.from_le_bytes
      (codecPairRight (finalRoundBytes certificate it.start.val)) = Result.ok (some c2)) :
    let row := U8.wrapping_add ROW_ROUND (UScalar.cast .U8 it.start)
    let st := finalRoundDuplex H s row (finalRoundBytes certificate it.start.val)
    ∃ q z it', final_rounds_loop.body (dig H) certificate it ⟨bytesOf s,()⟩ current r =
        Result.ok (ControlFlow.cont (it',⟨bytesOf st.2,()⟩,z,r.set it.start q)) ∧
      it'.start.val = it.start.val+1 ∧ it'.end = 6#usize ∧
      CanonQM31 q ∧ CanonE z ∧
      absQM31 q = R0P.SemSource.qm31Sample st.1 ∧
      absE z = nextClaim (algebraMap QM31Exact AspisWideTower.WideExact)
        (absE current) (R0P.SemSource.qm31Sample st.1,absE c0,absE c2) := by
  dsimp only
  obtain ⟨it',hi,hs,he'⟩ := Final.range_next_some it (by simpa [he] using hb)
  obtain ⟨hm,ha⟩ := final_round_offsets it.start hb
  have hbytes : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      certificate {start := (Usize.wrapping_mul 64#usize it.start), «end» := Usize.wrapping_add (Usize.wrapping_mul 64#usize it.start) 64#usize} =
      Result.ok (finalRoundBytes certificate it.start.val) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      finalRoundBytes,hm,ha,hlen]
  have hlenb : (finalRoundBytes certificate it.start.val).val.length = 64 := by
    simp [finalRoundBytes,List.slice_length]; omega
  have hlo : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (finalRoundBytes certificate it.start.val) {«end» := 32#usize} =
      Result.ok (codecTake 32 (finalRoundBytes certificate it.start.val)) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
      codecTake,hlenb]
  have hhi : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (finalRoundBytes certificate it.start.val) {start := 32#usize} =
      Result.ok (codecPairRight (finalRoundBytes certificate it.start.val)) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      codecPairRight,Slice.drop,hlenb]
  simp only [core.slice.index.Slice.index] at hbytes hlo hhi
  let row := U8.wrapping_add ROW_ROUND (UScalar.cast .U8 it.start)
  have hrow : row.val < 96 := by
    rw [show row.val = 34+it.start.val from (final_round_tag_no_wrap it.start hb).2]
    omega
  obtain ⟨q,hq,cq,eq⟩ := final_round_scalar_refines H s row hrow (finalRoundBytes certificate it.start.val)
  obtain ⟨z,hz,cz,ez⟩ := final_round_update_refines current c0 c2 q hc
    (final_round_read_canon _ _ h0) (final_round_read_canon _ _ h2)
  have hur : Array.update r it.start q = Result.ok (r.set it.start q) := by
    simp [Array.update,Aeneas.Std.Array.set,hb]
  have hqr : Array.index_usize (r.set it.start q) it.start = Result.ok q := by
    simp [Array.index_usize,hb]
  refine ⟨q,z,it',?_,hs,he'.trans he,cq,cz,eq,?_⟩
  · simp [final_rounds_loop.body,hi,bind_lift,hbytes,hlo,h0,hhi,h2]
    change (do
      let (q,t) ← aspis_r1_cost_probe.transcript.Transcript.scalar_k (dig H) ⟨bytesOf s,()⟩ row
        (finalRoundBytes certificate it.start.val)
      let r1 ← Array.update r it.start q
      let we ← aspis_core.field.wide_exact.WideExact.sub current c0
      let we1 ← aspis_core.field.wide_exact.WideExact.sub we c0
      let c1 ← aspis_core.field.wide_exact.WideExact.sub we1 c2
      let q1 ← Array.index_usize r1 it.start
      let we2 ← aspis_core.field.wide_exact.WideExact.mul_qm31 c2 q1
      let we3 ← aspis_core.field.wide_exact.WideExact.add c1 we2
      let we4 ← aspis_core.field.wide_exact.WideExact.mul_qm31 we3 q1
      let out ← aspis_core.field.wide_exact.WideExact.add c0 we4
      Result.ok (ControlFlow.cont (it',t,out,r1))) = _
    rw [hq]
    simp [hur,hqr]
    have hj := congrArg (fun (m : Result aspis_core.field.wide_exact.WideExact) =>
      (m >>= fun out => Result.ok (ControlFlow.cont (it',
        (⟨bytesOf (finalRoundDuplex H s row (finalRoundBytes certificate it.start.val)).2,()⟩ : Transcript.T),
        out,r.set it.start q)) : Result FinalRoundFlow)) hz
    simpa only [finalRoundUpdate,bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok] using hj
  · simpa only [eq] using ez

#print axioms final_round_read_canon
#print axioms final_round_success
end AspisRefine
