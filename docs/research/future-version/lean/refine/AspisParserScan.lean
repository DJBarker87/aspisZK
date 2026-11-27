import AspisParserOpenings
import AspisParserLayout
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

theorem opening_result (proof : Slice U8) (i : Usize)
    (hi : i.val < 22) (hp : 28359 ≤ proof.val.length) :
    verifier.candidate.opening proof i = .ok (byteSlice proof (10055+i.val*832) 832) := by
  unfold verifier.candidate.opening
  rw [opening_bytes, offset_openings]
  simp only [bind_ok, lift]
  have hm : (i.wrapping_mul 832#usize).val = i.val*832 :=
    usize_wrapping_mul_val_small _ _ (by simp; omega)
  have hsize : 65535 < Usize.size := by
    have hh : 65535 < UScalar.size UScalarTy.Usize := UScalar.hSize 65535#usize
    simpa only [UScalar.size_UScalarTyUsize] using hh
  rw [range_index]
  · congr 1 <;> simp (disch := omega) [hm, Nat.mod_eq_of_lt]
  · simp (disch := omega) [hm, Nat.mod_eq_of_lt]
  · simp (disch := omega) [hm, Nat.mod_eq_of_lt]; omega

theorem scan_openings_accepts
    (CodecFact_M31 : CodecFact_M31_accepts)
    (CodecFact_QM31 : CodecFact_QM31_accepts_prefix)
    (CodecFact_WideExact : CodecFact_WideExact_accepts_exact)
    (proof : Slice U8) (hp : 28359 ≤ proof.val.length) :
    verifier.candidate.canonical_scan_loop {start := 0#usize, «end» := 22#usize} proof = .ok (.Ok ()) ↔
      ∀ j < 22, openingCanonical (slice (modelBytes proof) (10055+j*832) 832) := by
  rw [canonical_scan_loop_accepts]
  have hi (i : Usize) (hb : i.val < 22) :
      (do let q ← verifier.candidate.opening proof i
          verifier.candidate.scan_opening q) = .ok (.Ok ()) ↔
        openingCanonical (slice (modelBytes proof) (10055+i.val*832) 832) := by
    rw [opening_result proof i hb hp]
    simp only [bind_tc_ok]
    rw [scan_opening_accepts CodecFact_M31 CodecFact_QM31 CodecFact_WideExact _ (by
      rw [byteSlice_length _ _ _ (by omega)]; omega), modelBytes_byteSlice]
  constructor
  · intro ha j hj
    let i : Usize := Usize.ofNatCore j (by scalar_tac)
    exact (hi i (by simpa [i] using hj)).mp (ha i (by simp) (by simpa [i] using hj))
  · intro ha i h0 hb
    exact (hi i (by simpa using hb)).mpr (ha i.val (by simpa using hb))

/-- Accepted-run refinement of the complete emitted scan on the summed layout.
The only target facts are the three separately named byte decoder projections. -/
theorem canonical_scan_iff
    (CodecFact_M31 : CodecFact_M31_accepts)
    (CodecFact_QM31 : CodecFact_QM31_accepts_prefix)
    (CodecFact_WideExact : CodecFact_WideExact_accepts_exact)
    (proof : Slice U8) (hp : proof.val.length = 55815) :
    verifier.candidate.canonical_scan proof = .ok (.Ok ()) ↔ scan (modelBytes proof) := by
  unfold verifier.candidate.canonical_scan
  rw [offset_y1,offset_inactive]
  simp only [bind_ok]
  rw [range_index _ _ _ (by decide) (by simp; omega)]
  simp only [show (7031#usize).val = 7031 by rfl, show (7495#usize).val = 7495 by rfl, bind_ok]
  rw [bind_rust_accepts _ _ (by
    intro e
    cases e <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      verifier.Error.Insts.CoreConvertFromCodecError,
      verifier.Error.Insts.CoreConvertFromCodecError.from])]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [check_values_accepts CodecFact_QM31 _ 29 (byteSlice_length _ _ _ (by omega))]
  rw [usize_wrapping_add_eq 7495#usize 32#usize 7527#usize (by decide)]
  simp only [lift, bind_ok]
  rw [range_index _ _ _ (by decide) (by simp; omega)]
  simp only [show (7495#usize).val = 7495 by rfl, show (7527#usize).val = 7527 by rfl, bind_ok]
  rw [bind_rust_accepts _ _ (by intro e; simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [echeck_false_accepts CodecFact_WideExact _ 1 (byteSlice_length _ _ _ (by omega))]
  rw [offset_round0, offset_folded_root]
  simp only [bind_ok]
  rw [range_index _ _ _ (by decide) (by simp; omega)]
  simp only [show (7527#usize).val = 7527 by rfl, show (7751#usize).val = 7751 by rfl, bind_ok]
  rw [bind_rust_accepts _ _ (by intro e; simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [echeck_false_accepts CodecFact_WideExact _ 7 (byteSlice_length _ _ _ (by omega))]
  rw [offset_round1, offset_openings]
  simp only [bind_ok]
  rw [range_index _ _ _ (by decide) (by simp; omega)]
  simp only [show (7783#usize).val = 7783 by rfl, show (10055#usize).val = 10055 by rfl, bind_ok]
  rw [bind_rust_accepts _ _ (by intro e; simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [echeck_false_accepts CodecFact_WideExact _ 71 (byteSlice_length _ _ _ (by omega))]
  rw [scan_openings_accepts CodecFact_M31 CodecFact_QM31 CodecFact_WideExact proof (by omega)]
  simp only [modelBytes_byteSlice]
  rw [canonical_slice_iff (modelBytes proof) 7031 116 (by simp [modelBytes,hp]),
    canonical_slice_iff (modelBytes proof) 7495 8 (by simp [modelBytes,hp]),
    canonical_slice_iff (modelBytes proof) 7527 56 (by simp [modelBytes,hp]),
    canonical_slice_iff (modelBytes proof) 7783 568 (by simp [modelBytes,hp])]
  unfold scan
  rw [canonical_slice_iff (modelBytes proof) 7031 116 (by simp [modelBytes,hp]),
    canonical_slice_iff (modelBytes proof) 7495 64 (by simp [modelBytes,hp]),
    canonical_slice_iff (modelBytes proof) 7783 568 (by simp [modelBytes,hp])]
  rw [limbRange_split (modelBytes proof) 7495 8 56]
  simp [List.mem_range, and_assoc]

#print axioms opening_result
#print axioms scan_openings_accepts
#print axioms canonical_scan_iff
end AspisRefine.Parser
