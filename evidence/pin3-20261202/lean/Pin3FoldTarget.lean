import Pin3FoldBase
import Pin3FoldFullColumns
import Pin3FoldProveFull

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

/-- Target specification for `host_sumcheck.prove_sumcheck_folded` on full 1024-row columns
    (`ColumnShape columns`). Reproduces the exact postcondition of `I3SumcheckComplete.prove_sumcheck_complete`
    from the old emission's `prove_sumcheck`. -/
theorem prove_sumcheck_folded_complete
    {H F : Type}
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (hcompose : ComposeSpec inst evalCompose)
    (hpoly : PolyOpsSpec)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hpc : PointClaimsSpec columns)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31) (cclaim : CanonQM31 initial_claim)
    (compose : F)
    (eclaim : absQM31 initial_claim =
      (roundPoly (fun _ => 0) 0).eval 0 + (roundPoly (fun _ => 0) 0).eval 1)
    (hhon : FoldedSumcheckHonest digest roundPoly 10 0#u32 transcript output
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0)) :
    ∃ pointF runningF transcriptF outputF,
      host_sumcheck.prove_sumcheck_folded digest inst transcript output initial_claim columns compose =
        ok (.Ok (pointF, runningF), transcriptF, outputF) ∧
      (∀ q ∈ pointF.val, CanonQM31 q) ∧
      CanonQM31 runningF ∧
      ∃ base : Nat → QM31Exact,
        (∀ i < 10, (if i < 9 then base i else absQM31 pointF.val[9]!) = absQM31 pointF.val[i]!) ∧
        absQM31 runningF = (roundPoly base 9).eval (absQM31 pointF.val[9]!) := by
  unfold host_sumcheck.prove_sumcheck_folded
  rw [full_columns_true columns hcols, bind_ok]
  simp only [↓reduceIte]
  obtain ⟨pF, rF, tF, oF, cF, hfull, cpF, crF, hbase⟩ :=
    prove_sumcheck_folded_full_spec digest inst evalCompose hcompose hpoly columns hcols ccols
      hpc roundPoly hrp transcript output initial_claim cclaim compose eclaim hhon
  refine ⟨pF, rF, tF, oF, ?_, cpF, crF, hbase⟩
  rw [hfull, bind_ok]; rfl

/-- Error-dispatch branch of `host_sumcheck.prove_sumcheck_folded`:
    when `¬ ColumnShape columns`, returns `Err r1_wire.Error.Public` directly without modifying
    `transcript` or `output`. -/
theorem prove_sumcheck_folded_not_full
    {H F : Type}
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (compose : F)
    (hnot : ¬ ColumnShape columns) :
    host_sumcheck.prove_sumcheck_folded digest inst transcript output initial_claim columns compose =
      ok (.Err r1_wire.Error.Public, transcript, output) := by
  unfold host_sumcheck.prove_sumcheck_folded
  rw [full_columns_false columns hnot, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]

#print axioms prove_sumcheck_folded_complete
#print axioms prove_sumcheck_folded_not_full

end Pin3Fold
