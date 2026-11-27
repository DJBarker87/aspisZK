import AspisFrozenVault49
import AspisDepositLayer1Statement26

/-! Round 49, part 2f. The raw validity of a System-created entry body gives the success equation of its Token call:
`Body26 sys (.call ix infos signers b c true body) rest` is the right fold of `seq` over the System calls, so validity of the
whole gives validity of the Token call, whose `Invoke6` clause is `exec ix b = some c`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix49
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix26 AspisRefine.Pool.VaultCons.Trace6
attribute [local instance] Classical.propDecidable

theorem exec_of_body26_49 {writes : Writes6} {exec : Exec6} (sys : List Execution21)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b c : PhysicalAccountState) (body rest : Execution21)
    (hv : Execution21.Valid writes (Invoke6 exec) (Body26 sys (.call ix infos signers b c true body) rest)) :
    exec ix b = some c := by
  induction sys with
  | nil =>
    simp only [Body26, List.foldr_nil, Execution21.Valid] at hv
    obtain ⟨⟨hex, -⟩, -, -⟩ := hv
    simpa [Invoke6] using hex
  | cons p ps ih =>
    simp only [Body26, List.foldr_cons, Execution21.Valid] at hv
    exact ih (by simpa only [Body26] using hv.2.1)

#print axioms exec_of_body26_49
end AspisRefine.BorrowFix49
end
