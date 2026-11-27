import AspisDepositLayer1Statement26

/-! Round 27. Genesis with the ProgramOwnedZeroed preparation: the entry body
has no System call (Body26 [] = Token call, then the two writes), so the
candidate row S (SystemBodies26) is satisfied from the program ids alone and
is not used as a premise; the System-call vault frame gap of round 26 does not
arise in this mode. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix26
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable

/-- With the ProgramOwnedZeroed preparation the System-call list is empty and
the body is the Token call followed by the lane write and the page write. -/
theorem body26_zeroed (token rest : Execution21) : Body26 [] token rest = Execution21.seq token rest := rfl

theorem prefix_shape26_zeroed (system : solana_pubkey.Pubkey) (payer page : solana_account_info.AccountInfo)
    (infos : Slice solana_account_info.AccountInfo) (sys : List Execution21) :
    PrefixShape26 system payer page infos .ProgramOwnedZeroed sys ↔ sys = [] := Iff.rfl

/-- Row S holds of a genesis root whose only direct CPI is the Token call, when
the Token program id differs from the System program id. The program id of the
Token child is the plan instruction's (Statement26 proves it equals `token`). -/
theorem system_bodies26_zeroed (system token : solana_pubkey.Pubkey) (different : system ≠ token)
    (entryIx : solana_instruction.Instruction) (entryInfos : Slice solana_account_info.AccountInfo)
    (ix : solana_instruction.Instruction) (settleInfos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b b' c w1 w2 : PhysicalAccountState) (tokenBody : Execution21)
    (program : ix.program_id = token) :
    SystemBodies26 system
      (Execution21.call entryIx entryInfos [] b w2 true
        (Body26 [] (.call ix settleInfos signers b' c true tokenBody) (.seq (.atom c w1) (.atom w1 w2)))) := by
  simp [SystemBodies26,Body26,SysBodies26,program,Ne.symm different]

#print axioms body26_zeroed
#print axioms prefix_shape26_zeroed
#print axioms system_bodies26_zeroed
end AspisRefine.BorrowFix26
end
