import AspisRolloverSites30
import AspisGenesisAntecedent28

/-! Round 30. The whole antecedent `Antecedent26 .rollover` for the root
`RolloverRoot30`, with `CpiFrames26` (the adopted METAS-form unpassed-account
clause at the System call and at the Token call) and `SystemBodies26` (the
candidate row S at the System call, NOT adopted). The only premise about the
System builder that is not an adopted row is `SystemMetas30`: the instruction
returned by `create_account` lists the payer and the new account among its
metas. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28
attribute [local instance] Classical.propDecidable

/-- NOT an adopted row. The instruction built by `create_account payer target ..`
(solana-system-interface 1.0.0: metas `[AccountMeta::new(payer, true),
AccountMeta::new(target, true)]`) lists the payer and the target and no other
account. -/
def SystemMetas30 (ix : solana_instruction.Instruction) (payer target : solana_pubkey.Pubkey) : Prop :=
  (∃ m ∈ ix.accounts.val, m.pubkey = payer) ∧ (∃ m ∈ ix.accounts.val, m.pubkey = target) ∧
  (∀ m ∈ ix.accounts.val, m.pubkey = payer ∨ m.pubkey = target)

/-- Keys outside the System instruction's metas keep their entry state. -/
theorem sys_frame30 (c : Ctx30) (d : Distinct30 c.a) (metas : SystemMetas30 c.ix (c.a 9).key (c.a 3).key) :
    ∀ key, (∀ m ∈ c.ix.accounts.val, m.pubkey ≠ key) → b'30 c key = b30 c key := by
  intro key unpassed
  obtain ⟨⟨m9,mem9,eq9⟩,⟨m3,mem3,eq3⟩,_⟩ := metas
  have k9 : key ≠ (c.a 9).key := fun h => unpassed m9 mem9 (by rw [eq9,h])
  have k3 : key ≠ (c.a 3).key := fun h => unpassed m3 mem3 (by rw [eq3,h])
  simp [b'30,k9,k3]

theorem token_frame30 (c : Ctx30) :
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [tokenCall30 c] 0 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .rollover) c.a) (tokenCall30 c) := by
  intro reached key unpassed
  have metas : (Plan14 c.token c.V).instruction.accounts.val =
      [⟨(c.V 4).key,false,true⟩,⟨(c.V 3).key,false,false⟩,⟨(c.V 6).key,false,true⟩,⟨(c.V 5).key,true,false⟩] := rfl
  rw [metas] at unpassed
  have sourceDifferent : key ≠ (c.V 4).key :=
    Ne.symm (unpassed ⟨(c.V 4).key,false,true⟩ (by simp))
  have vaultDifferent : key ≠ (c.V 6).key :=
    Ne.symm (unpassed ⟨(c.V 6).key,false,true⟩ (by simp))
  change c30 c key = b'30 c key
  simp [c30,CopiesPost10,sourceDifferent,vaultDifferent]

theorem system_frame_row30 (c : Ctx30) (d : Distinct30 c.a) (metas : SystemMetas30 c.ix (c.a 9).key (c.a 3).key) :
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [sysCall30 c] 0 c.ix
      (SystemInfos26 (layout26 .rollover) c.a) (sysCall30 c) := by
  intro reached key unpassed
  exact sys_frame30 c d metas key unpassed

theorem rollover_cpi_frames30 (c : Ctx30) (d : Distinct30 c.a)
    (metas : SystemMetas30 c.ix (c.a 9).key (c.a 3).key) : CpiFrames26 (RolloverRoot30 c) := by
  show ChildFrames26 _
  refine ⟨?_,?_,trivial,trivial⟩
  · exact system_frame_row30 c d metas
  · exact token_frame30 c

/-- Candidate row S (not adopted) at the one System call; the Token call and the
two writes need only the program ids. -/
theorem rollover_system_bodies30 (system : solana_pubkey.Pubkey) (c : Ctx30) (d : Distinct30 c.a)
    (different : system ≠ c.token) (metas : SystemMetas30 c.ix (c.a 9).key (c.a 3).key) :
    SystemBodies26 system (RolloverRoot30 c) := by
  show SysBodies26 system _
  refine ⟨?_,?_,trivial,trivial⟩
  · intro _ _
    exact ⟨rfl,rfl,sys_frame30 c d metas⟩
  · intro program
    exact absurd program (Ne.symm different)

theorem entry26_defeq30 (a : Nat → solana_account_info.AccountInfo) :
    Entry26 (layout26 .rollover) a = Entry30 a := rfl

#print axioms sys_frame30
#print axioms token_frame30
#print axioms rollover_cpi_frames30
#print axioms rollover_system_bodies30
#print axioms entry26_defeq30
end AspisRefine.BorrowFix30
end
