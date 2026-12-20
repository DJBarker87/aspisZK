import WireFormat
import VerifierHistory
import TraceRules
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

variable (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option f5w24_verify.CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)

theorem reject_format (bad : ¬wireChecks (bytes b.val)) :
    f5w24_one_tx.verify_unobserved_with_slices sha pub slices b s = Result.ok (.Err .Parse) ∧
    ∀ H, callsOf (Observed.verify_unobserved_with_slices pub slices b s) H = [] := by
  have fail : parse_shape_f5 b = Result.ok (.Err .Parse) ∨
      (parse_shape_f5 b = Result.ok (.Ok ()) ∧ canonical_scan_f5 b = Result.ok (.Err .Parse)) := by
    rw [wire_checks] at bad
    by_cases head : wireHead (bytes b.val)
    · have size := head.1
      rw [bytes_length] at size
      have no : ¬scanned (bytes b.val) := fun h => bad ⟨head,h⟩
      exact Or.inr ⟨by rw [parse_shape,ite_eq_left head],
        by rw [canonical_scan b (by omega),ite_eq_right no]⟩
    · exact Or.inl (by rw [parse_shape,ite_eq_right head])
  constructor
  · unfold f5w24_one_tx.verify_unobserved_with_slices
    rcases fail with a | ⟨a,c⟩
    · simp only [a,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,bind_tc_ok] <;> rfl
    · simp only [a,c,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,bind_tc_ok] <;> rfl
  · intro H
    apply identify_calls _ _ _ (Result.ok (.Err .Parse)) 0
    intro m _
    unfold Observed.verify_unobserved_with_slices
    rcases fail with a | ⟨a,c⟩
    · simp only [a,local_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,bind_tc_ok] <;> rfl
    · simp only [a,c,local_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,bind_tc_ok] <;> rfl

theorem verifier_format (run :
    f5w24_one_tx.verify_unobserved_with_slices sha pub slices b s = Result.ok (.Ok ())) :
    wireChecks (bytes b.val) := by
  by_contra bad
  rw [(reject_format pub slices b s bad).1] at run
  simp at run

#print axioms reject_format
#print axioms verifier_format
end
end V2.Refine
