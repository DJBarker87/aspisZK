import E2EPortHNightCampaignStage2

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Payment AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

def canonicalReplyReads (dc : DataCells) (lc : LamportCells)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :
    ReadProgram Reply :=
  match (paymentOwnedEntry (paymentCpiEntry dc lc infos)).match with
  | .ok (owned, clock) =>
    bind (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩) fun r =>
      .done (observedReply ix.program_id r)
  | .vis (.fail err) _ => .done (.fail err)
  | .div => .done .div

/-- Preserve the complete ordered Stage2 read history while adapting the
literal result to the CPI ABI. A failed snapshot issues no Stage2 reads. -/
theorem canonicalReplyReads_exact (dc : DataCells) (lc : LamportCells)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (H : Oracle) :
    let run := eval H (canonicalReplyReads dc lc ix infos)
    run.2 = (oracleSpec dc lc H).vr.invoke_for_return_data_v1 () ix infos ∧
    run.1.length ≤ 1585 ∧
    match (paymentOwnedEntry (paymentCpiEntry dc lc infos)).match with
    | .ok (owned, clock) =>
      run.1 = (eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)).1
    | _ => run.1 = [] := by
  dsimp only
  rcases AspisE2E.PoolCostF.result_trichotomy (paymentOwnedEntry (paymentCpiEntry dc lc infos)) with
    ⟨⟨owned, clock⟩, snapshot⟩ | ⟨err, snapshot⟩ | snapshot
  · rw [canonicalReplyReads, snapshot]
    let c : EntryContext := ⟨ix.program_id, owned, ix.data.slice, clock⟩
    change (eval H (bind (stage2Reads c) fun r => .done (observedReply ix.program_id r))).2 = _ ∧
      (eval H (bind (stage2Reads c) fun r => .done (observedReply ix.program_id r))).1.length ≤ 1585 ∧
      (eval H (bind (stage2Reads c) fun r => .done (observedReply ix.program_id r))).1 =
        (eval H (stage2Reads c)).1
    simp only [eval_bind, eval, List.append_nil]
    exact ⟨stage2Reads_invocation dc lc H ix infos _ snapshot rfl rfl,
      (stage2Reads_spec H _).2, trivial⟩
  · rw [canonicalReplyReads, verifier_reply_observed, snapshot, bind_fail]
    exact ⟨rfl, Nat.zero_le _, rfl⟩
  · rw [canonicalReplyReads, verifier_reply_observed, snapshot, bind_div]
    exact ⟨rfl, Nat.zero_le _, rfl⟩

#print axioms canonicalReplyReads_exact

end AspisE2E.PortH.Night.Sha
