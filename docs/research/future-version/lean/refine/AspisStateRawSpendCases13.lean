import AspisStateRawSpend13

/-! Constructor coverage of the observation predicate, not the next round's
classification of arbitrary successful raw ASQ8 calls. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open RawDesign1

/-- The accepted withdrawal-only predicate embeds without changing its trace. -/
theorem withdrawal_is_spend13 (pool : solana_pubkey.Pubkey) (root : Execution21)
    (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (h : Withdrawal1 pool root key nf) : Spend1 pool root key nf := by
  cases root with
  | atom b a => cases h
  | seq a b => cases h
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases h
    | true =>
      obtain ⟨program,tag,inputs,pub,layout,a,load,request,nfeq,plan,index,keyeq⟩ := h
      refine ⟨program,tag,inputs,layout,a,load,?_,plan,index,keyeq⟩
      rw [request]
      exact congrArg Result.ok nfeq

/-- Transfers use the same source loader/planner and actual selected marker.
No equality with a withdrawal payload, output or publication is required. -/
theorem transfer_is_spend13
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (program : ix.program_id = pool)
    (tag : ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8])
    (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (a : solana_account_info.AccountInfo)
    (load : pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs))
    (request : inputs.request.public = .PrivateTransfer pub)
    (plan : pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout))
    (index : Slice.index_usize accounts layout.marker_index = .ok a) :
    Spend1 pool (.call ix accounts signers before after true body) a.key pub.nullifier := by
  refine ⟨program,tag,inputs,layout,a,load,?_,plan,index,rfl⟩
  rw [request]
  rfl

#check @withdrawal_is_spend13
#check @transfer_is_spend13
#print axioms withdrawal_is_spend13
#print axioms transfer_is_spend13
end AspisRefine.State.RawSpend13
end
