import AspisSettlementPayout22

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX2

/-- Erase the child trace, retaining the instruction, accounts and source result.
This is a countermodel to the abstract relation, not an actual validator trace. -/
def erasedRoot24 (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (s : PhysicalAccountState) : Execution21 :=
  .call ix accounts signers s s true (.atom s s)

def erasedTransaction24 (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (s : PhysicalAccountState) : Transaction21 :=
  ⟨[erasedRoot24 ix accounts signers s],s,s,s,s,true⟩

/-- A successful source root in the round-21 relation need not have any CPI.
No source semantics is changed: SourceCall21 does not inspect its child tree. -/
theorem realised_without_cpi24
    (r : PaymentRun19) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b a s : PhysicalAccountState)
    (body : Execution21)
    (source : SourceCall21 r (.call ix accounts signers b a true body)) :
    TransactionRealisation21 (fun _ _ => True) (fun _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ => True) r (erasedTransaction24 ix accounts signers s) ∧
    (erasedTransaction24 ix accounts signers s).committed = true ∧
    ∀ (ri ci : Nat) (cpi : Execution21), ¬ ∃ rootIx rootAccounts rootSigners rb ra childBody,
      (erasedTransaction24 ix accounts signers s).instructions[ri]? =
        some (Execution21.call rootIx rootAccounts rootSigners rb ra true childBody) ∧
      (directCalls22 childBody)[ci]? = some cpi := by
  have hs : SourceCall21 r (erasedRoot24 ix accounts signers s) := source
  constructor
  · refine ⟨True.intro, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; trivial
    · exact Thread21.cons _ _ _ _ rfl (Thread21.nil s)
    · intro e he
      have heq : e = erasedRoot24 ix accounts signers s := by simpa [erasedTransaction24] using he
      subst e
      exact ⟨True.intro, True.intro, rfl, rfl⟩
    · constructor
      · intro _ e he
        have heq : e = erasedRoot24 ix accounts signers s := by simpa [erasedTransaction24] using he
        subst e; rfl
      · intro _; rfl
    · exact ⟨erasedRoot24 ix accounts signers s, by simp [erasedTransaction24], hs⟩
  constructor
  · rfl
  · intro ri ci cpi h
    obtain ⟨rootIx,rootAccounts,rootSigners,rb,ra,childBody,hroot,hcpi⟩ := h
    cases ri with
    | zero =>
      simp only [erasedTransaction24, erasedRoot24, List.getElem?_cons_zero,
        Option.some.injEq, Execution21.call.injEq] at hroot
      obtain ⟨_,_,_,_,_,_,hbody⟩ := hroot
      subst childBody
      simpa [directCalls22] using hcpi
    | succ n => simp [erasedTransaction24] at hroot

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @realised_without_cpi24
#print axioms realised_without_cpi24
end AspisRefine.Payment
end
