import E2EPortHG1MorningProofTail
import E2EPortHG1MorningReplyCut

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ProofLayout

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Stage2 AspisRefine.Payment AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyCut AspisE2E.PortH.Night.Sha

/-- A visible direct verifier context comes from a successful source
snapshot of the same instruction and actual account list. The proof
account read at ABI slot zero exists even when later checks reject. -/
theorem directCut_proof_account
    (dc : DataCells) (lc : LamportCells) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (c : EntryContext)
    (present : (directCut dc lc ix infos).context = some c) :
    ∃ proofAccount,
      Slice.index_usize infos 0#usize = .ok proofAccount ∧
      paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (c.accounts, c.current_slot) ∧
      c.program_id = ix.program_id ∧ c.data = ix.data.slice := by
  rcases AspisE2E.PoolCostF.result_trichotomy (paymentOwnedEntry (paymentCpiEntry dc lc infos)) with
    ⟨⟨owned, slot⟩, snapshot⟩ | ⟨_, failed⟩ | diverged
  · rw [directCut_context dc lc ix infos owned slot snapshot] at present
    cases Option.some.inj present
    obtain ⟨raw, _, _, _, indexed, _, _⟩ :=
      (paymentOwnedEntry_indexed _ owned slot snapshot).2 (0 : Fin 7)
    obtain ⟨account, read, _⟩ :=
      paymentCpiEntry_index dc lc infos 0#usize raw (by decide) indexed
    exact ⟨account, read, snapshot, rfl, rfl⟩
  · simp only [directCut, failed, Result.match.fail, FeedbackCut.context, reduceCtorEq] at present
  · simp only [directCut, diverged, Result.match.div, FeedbackCut.context, reduceCtorEq] at present

/-- The direct call has the same account-tail relation as a Pool
verifier child whenever its original source preflight succeeds. -/
theorem directCut_callerInputs_tail
    (dc : DataCells) (lc : LamportCells) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (c : EntryContext)
    (cellBytes : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (present : (directCut dc lc ix infos).context = some c)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (preflight : callerInputs c = .ok (.Ok (s, pub, proof))) :
    ∃ account,
      Slice.index_usize infos 0#usize = .ok account ∧
      (cellBytes (dc account.data)).val.length = 56503 ∧
      proof.val = (cellBytes (dc account.data)).val.drop 688 := by
  obtain ⟨account, read, snapshot, _, _⟩ := directCut_proof_account dc lc ix infos c present
  exact ⟨account, read, forwardedProof_callerInputs_tail dc lc infos account c cellBytes refBytes
    borrow deref read snapshot s pub proof preflight⟩

#print axioms directCut_proof_account
#print axioms directCut_callerInputs_tail
end AspisE2E.PortH.G1.ProofLayout
