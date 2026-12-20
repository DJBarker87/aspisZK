import E2EPortHNightQueryFormVerifierB1
import E2EPortHNightQueryFormVerifierB4
import AspisBlitzRustConvW5Caller

/-!
# Query form of the translated verifier

The complete Stage2 observation, including the 792-byte output on success,
is computed by one adaptive query program using at most 1585 reads for
every oracle and every entry context. This is the verifier child only.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

noncomputable section
namespace AspisE2E.PortH.Night.QueryForm.X1
attribute [local instance] Classical.propDecidable
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisE2E.PortH.Night.QueryForm
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem qf_verifier_candidate_one_tx_merged_merkle (proof : Slice Std.U8) (p : aspis_r1_cost_probe.verifier.Prepared) (folded_root : Array Std.U8 32#usize) (hash : Unit) :
    QF 1446 (fun O => aspis_r1_cost_probe.verifier.candidate.one_tx.merged_merkle (dig O) proof p folded_root hash) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_merkle
  night_qf_walk [qf_merged_tree]

theorem qf_verifier_candidate_one_tx_verify_hooked («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (proof : Slice Std.U8) (hash : Unit) (hook : aspis_r1_cost_probe.verifier.candidate.one_tx.Hook) :
    QF 1585 (fun O => aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (dig O) «public» proof hash hook) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked
  night_qf_walk [qf_verifier_candidate_one_tx_prepare_packed, qf_final_sumcheck_checks, qf_verifier_candidate_one_tx_merged_merkle]

theorem qf_verifier_candidate_one_tx_verify_unobserved («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (proof : Slice Std.U8) (hash : Unit) :
    QF 1585 (fun O => aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved (dig O) «public» proof hash) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
  night_qf_walk [qf_verifier_candidate_one_tx_verify_hooked]

/-! ## The stage-2 entry -/

theorem qf_stage2_finish (s : AspisRefine.Stage2.Statement) (pub : Join.Public)
    (proof : Slice Std.U8) :
    QF 1585 (fun O => AspisRefine.Stage2.finish (dig O) s pub proof) := by
  unfold AspisRefine.Stage2.finish
  night_qf_walk [qf_verifier_candidate_one_tx_verify_unobserved]

theorem qf_captureFinish (s : AspisRefine.Stage2.Statement) (pub : Join.Public)
    (proof : Slice Std.U8) :
    QF 1585 (fun O => AspisRefine.Stage2.captureFinish (dig O) s pub proof) := by
  unfold AspisRefine.Stage2.captureFinish
  night_qf_walk [qf_stage2_finish]

theorem qf_entry_finish (program_id : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice Std.U8)
    (slot : core.result.Result Std.U64 solana_program_error.ProgramError) :
    QF 1585 (fun O => AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig O)) program_id
      accounts data slot) := by
  unfold AspisRefine.Stage2.entry
  night_qf_walk [qf_stage2_finish]

/-- The complete observed outcome of the emitted stage-2 entry on any entry context. -/
theorem qf_observed (c : AspisRefine.Stage2.EntryContext) :
    QF 1585 (fun O => AspisRefine.Stage2.observed (dig O) c) := by
  unfold AspisRefine.Stage2.observed AspisRefine.Stage2.entry
  night_qf_walk [qf_captureFinish]

/-- The Rust verdict bit used by the campaign, as a function of the observed outcome. -/
def verdictOf (r : Result (core.result.Result AspisRefine.Stage2.Observation
    solana_program_error.ProgramError)) : Bool :=
  decide (∃ input o, r = .ok (.Ok o) ∧ AspisRefine.Stage2.InputImage o.2.1 o.2.2.1 input)

theorem rustVerdict_eq_verdictOf (O : Oracle) (c : AspisRefine.Stage2.EntryContext) :
    AspisBlitzRustConvW5.rustVerdict O c = verdictOf (AspisRefine.Stage2.observed (dig O) c) := by
  unfold AspisBlitzRustConvW5.rustVerdict verdictOf AspisRefine.Stage2.RustAccepts
  rfl

/-- **Rust verdict from public data.**  For every entry context `c` there is one campaign program
that, on every oracle, returns the deployed verifier's verdict on `c` and makes at most 1585
queries. -/
theorem rustVerdict_program (c : AspisRefine.Stage2.EntryContext) :
    ∃ P : HonestCall.Program Bytes State Bool,
      (∀ O, hcEval O P = AspisBlitzRustConvW5.rustVerdict O c) ∧ ∀ O, hcQueries O P ≤ 1585 := by
  obtain ⟨P, hP, hq⟩ := qf_program (qf_observed c) verdictOf
  exact ⟨P, fun O => (hP O).trans (rustVerdict_eq_verdictOf O c).symm, hq⟩

/-- **Full observed outcome from public data** (verdict, error codes, return data). -/
theorem observed_program (c : AspisRefine.Stage2.EntryContext) :
    ∃ P : HonestCall.Program Bytes State (Result (core.result.Result AspisRefine.Stage2.Observation
        solana_program_error.ProgramError)),
      (∀ O, hcEval O P = AspisRefine.Stage2.observed (dig O) c) ∧ ∀ O, hcQueries O P ≤ 1585 :=
  qf_program (qf_observed c) id

#print axioms rustVerdict_program
#print axioms observed_program
end AspisE2E.PortH.Night.QueryForm.X1
