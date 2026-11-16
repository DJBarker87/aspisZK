import AspisParserSlots
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

theorem scan_opening_accepts
    (CodecFact_M31 : CodecFact_M31_accepts)
    (CodecFact_QM31 : CodecFact_QM31_accepts_prefix)
    (CodecFact_WideExact : CodecFact_WideExact_accepts_exact)
    (q : Slice U8) (hq : 800 ≤ q.val.length) :
    verifier.candidate.scan_opening q = .ok (.Ok ()) ↔ openingCanonical (modelBytes q) := by
  unfold verifier.candidate.scan_opening
  rw [bind_rust_accepts _ _ (by intro e; simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [bind_rust_accepts _ _ (by intro e; simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [bind_rust_accepts _ _ (by intro e; simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [bind_rust_accepts _ _ (by intro e; simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [range_index _ _ _ (by decide) (by simpa using hq)]
  simp only [show (672#usize).val = 672 by rfl, show (800#usize).val = 800 by rfl, bind_ok]
  rw [echeck_false_accepts CodecFact_WideExact _ 4 (byteSlice_length _ _ _ (by omega))]
  rw [modelBytes_byteSlice]
  have hh := canonical_slice_iff (modelBytes q) 672 32 (by simpa [modelBytes] using hq)
  rw [hh]
  rw [scan_slot_accepts CodecFact_M31 CodecFact_QM31 q 0#usize (by decide) (by omega),
    scan_slot_accepts CodecFact_M31 CodecFact_QM31 q 1#usize (by decide) (by omega),
    scan_slot_accepts CodecFact_M31 CodecFact_QM31 q 2#usize (by decide) (by omega),
    scan_slot_accepts CodecFact_M31 CodecFact_QM31 q 3#usize (by decide) (by omega)]
  rw [openingCanonical_slots _ (by simpa [modelBytes] using hq)]
  have hslots : (∀ s < 4, slotCanonical (modelBytes q) s) ↔
      slotCanonical (modelBytes q) 0 ∧ slotCanonical (modelBytes q) 1 ∧
      slotCanonical (modelBytes q) 2 ∧ slotCanonical (modelBytes q) 3 := by
    constructor
    · intro h; exact ⟨h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega)⟩
    · rintro ⟨h0,h1,h2,h3⟩ s hs
      have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl <;> assumption
  rw [hslots]
  simp [and_assoc]

#print axioms scan_opening_accepts
end AspisRefine.Parser
