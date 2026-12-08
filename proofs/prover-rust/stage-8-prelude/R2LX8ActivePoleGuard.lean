import Pin3ConHonest
import R2LGuards2CallSites
import R2LEffectsGmSumcheck

/-!
# Deliverable (d), part 1: Round-9 `NoActivePole` guard equivalence & `finishRoundProgram` exit

1. `noActivePole_iff_model_early_guard`: on any canonical 10-point challenge vector `point`,
   `Pin3Con.NoActivePole point` is equivalent to the model early-guard conjunction
   (`ExtraFullRank ∧ early16 ∧ earlySearch`).
2. `check_extra_mask_challenges_err_of_not_noActivePole`: whenever `¬ Pin3Con.NoActivePole point`,
   the emitted round-9 guard `prover.check_extra_mask_challenges 9#u32 point` returns
   `ok (.Err r1_wire.Error.ActivePole)`.
3. `finish_round_9_active_pole_exits`: at round 9, when `¬ Pin3Con.NoActivePole point1`,
   `finishRoundProgram` exits immediately with `.Err r1_wire.Error.ActivePole` after the 3
   duplex oracle reads of row 24 (`15 + 9`).
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PVQM31 PVSim.SourceGuard
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] Classical.propDecidable
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

/-- On any canonical 10-challenge vector `point`, `Pin3Con.NoActivePole point` holds iff the
    three model early-guard predicates (`ExtraFullRank`, `early16`, `earlySearch`) hold. -/
theorem noActivePole_iff_model_early_guard {Ch : Type}
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (payload : PTOP.GuardModel.Public Ch)
    (point : Array aspis_core.field.QM31 10#usize)
    (ca : ValuePointCanonical point) :
    Pin3Con.NoActivePole point ↔
      (AspisRefine.CompleteV2Guard.ExtraFullRank
          (iota (absQM31 point.val[8]!)) (iota (absQM31 point.val[9]!)) ∧
        PTOP.GuardModel.early16 (issuedEarlyRecord payload point) ∧
        PTOP.GuardModel.earlySearch (issuedEarlyRecord payload point)) := by
  have hextra := B_extra_result R.toPlatform point.val[8]! point.val[9]!
    (ca 8 (by decide)) (ca 9 (by decide))
  have hearly := B_early16_result hAny hPair R.toPlatform payload point ca
  have hguard3 := B_guard3_result R.toPlatform payload point ca
    (dynamicActiveMasksMatchPinned_of_rows2 R hactive_masks)
  unfold Pin3Con.NoActivePole
  rw [hextra, hearly, hguard3]
  simp only [Result.ok.injEq, decide_eq_true_eq]

/-- When the round-9 active pole occurs (`¬ Pin3Con.NoActivePole point`), the emitted check
    `prover.check_extra_mask_challenges 9#u32 point` rejects with `ok (.Err r1_wire.Error.ActivePole)`. -/
theorem check_extra_mask_challenges_err_of_not_noActivePole {Ch : Type}
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (payload : PTOP.GuardModel.Public Ch)
    (point : Array aspis_core.field.QM31 10#usize)
    (ca : ValuePointCanonical point)
    (hpole : ¬ Pin3Con.NoActivePole point) :
    prover.check_extra_mask_challenges 9#u32 point =
      ok (core.result.Result.Err r1_wire.Error.ActivePole) := by
  have hdec := check_extra_mask_challenges_decision2 R hAny hPair hactive_masks payload point ca
  have hnot : ¬ (AspisRefine.CompleteV2Guard.ExtraFullRank
      (iota (absQM31 point.val[8]!)) (iota (absQM31 point.val[9]!)) ∧
    PTOP.GuardModel.early16 (issuedEarlyRecord payload point) ∧
    PTOP.GuardModel.earlySearch (issuedEarlyRecord payload point)) := by
    intro h
    exact hpole ((noActivePole_iff_model_early_guard R hAny hPair hactive_masks payload point ca).mpr h)
  rw [hdec]
  simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- At round 9, when `¬ Pin3Con.NoActivePole point1`, `finishRoundProgram` executes the 3 duplex
    oracle reads of row 24 (`15 + 9`) and exits immediately with `.Err r1_wire.Error.ActivePole`. -/
theorem finish_round_9_active_pole_exits {A Ch : Type}
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (payload : PTOP.GuardModel.Public Ch)
    (H : Hash)
    (transcript : r1_wire.SemanticTranscript Hash) (output : alloc.vec.Vec U8)
    (point point1 : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31)
    (values : Array aspis_core.field.QM31 28#usize)
    (poly : Array aspis_core.field.QM31 28#usize)
    (q : aspis_core.field.QM31)
    (a : Array aspis_core.field.wide_exact.WideExact 28#usize)
    (v val1 : alloc.vec.Vec U8)
    (chal : aspis_core.field.QM31) (t1 : r1_wire.SemanticTranscript Hash)
    (rsem : List (Bytes × State))
    (hinterp : host_sumcheck.interpolate values = ok poly)
    (hbnd : aspis_core.state_only_sumcheck.state_only_boundary_sum poly = ok q)
    (hneq : core.cmp.PartialEq.ne.trait_default
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q running = ok false)
    (hwide : host_sumcheck.wide_values poly = ok a)
    (henc : r1_wire.encode_value_slice (Array.to_slice a) = ok v)
    (hrec : r1_wire.record (U8.wrapping_add 15#u8 (UScalar.cast .U8 9#u32)) (alloc.vec.Vec.deref v) =
      ok (.Ok val1))
    (hsem : ∀ (k : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
        r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)),
      eval H (semanticTranscriptSemanticProgram transcript
        (U8.wrapping_add 15#u8 (UScalar.cast .U8 9#u32)) (alloc.vec.Vec.deref val1) k) =
      (rsem ++ (eval H (k (.Ok chal, t1))).1, (eval H (k (.Ok chal, t1))).2))
    (hupd : Array.update point (UScalar.cast .Usize 9#u32) chal = ok point1)
    (ca : ValuePointCanonical point1)
    (hpole : ¬ Pin3Con.NoActivePole point1)
    (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 ×
      Array aspis_core.field.QM31 10#usize → Program Bytes State (Result A)) :
    eval H (finishRoundProgram transcript output point running 9#u32 values next) =
      (rsem ++ (eval H (next (.Err r1_wire.Error.ActivePole, t1, output, point1))).1,
       (eval H (next (.Err r1_wire.Error.ActivePole, t1, output, point1))).2) := by
  have herr := check_extra_mask_challenges_err_of_not_noActivePole R hAny hPair hactive_masks payload
    point1 ca hpole
  unfold finishRoundProgram
  simp only [hinterp, hbnd, hneq, hwide, henc, hrec, result_program_ok,
    Bool.false_eq_true, ↓reduceIte]
  rw [hsem]
  simp only [hupd, herr, result_program_ok]

#print axioms noActivePole_iff_model_early_guard
#print axioms check_extra_mask_challenges_err_of_not_noActivePole
#print axioms finish_round_9_active_pole_exits

end PTOP.R2L.X8
end
