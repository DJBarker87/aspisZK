import AspisStateRawForeign10

/-! Round 3: kernel check of class H, before installing a replacement. -/
namespace AspisRefine.BorrowFix3
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.State.RawForeign10 AspisRefine.Pool.VaultCons.Hybrid15

theorem rules_top_success_stop3
    (pool current : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (infos topInfos : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (success : Bool) (body : Execution21) (program : ix.program_id = pool)
    (rules : Rules10 pool current (.call ix infos signers before after success body))
    (topSuccess : processor.process_instruction pool topInfos data = .ok (.Ok ())) : False := by
  obtain ⟨height,top,stack,constant,nested,_⟩ := rules.1 program
  exact nested_not_success15 pool topInfos data height top stack constant nested topSuccess

#print axioms rules_top_success_stop3
end AspisRefine.BorrowFix3
