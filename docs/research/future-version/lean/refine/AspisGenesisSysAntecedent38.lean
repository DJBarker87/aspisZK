import AspisGenesisSysSites38

/-! Round 38. The whole antecedent `Antecedent26 .genesis` for the root `GenesisSysRoot38`,
with `CpiFrames26` (the adopted METAS-form unpassed-account clause at the System call and at
the Token call) and `SystemBodies26` (candidate row S at the System call, not adopted). The
premise about the System builder used here is `SystemMetas30`: the instruction returned by
`create_account` lists the payer and the new page, and no other account. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable

/-- Keys outside the System instruction's metas keep their entry state. -/
theorem sys_frame38 (c : Ctx38) (d : Distinct28 c.a) (metas : SystemMetas30 c.ix (c.a 8).key (c.a 2).key) :
    ∀ key, (∀ m ∈ c.ix.accounts.val, m.pubkey ≠ key) → b'38 c key = b38 c key := by
  intro key unpassed
  obtain ⟨⟨m9,mem9,eq9⟩,⟨m3,mem3,eq3⟩,_⟩ := metas
  have k9 : key ≠ (c.a 8).key := fun h => unpassed m9 mem9 (by rw [eq9,h])
  have k3 : key ≠ (c.a 2).key := fun h => unpassed m3 mem3 (by rw [eq3,h])
  simp [b'38,k9,k3]

theorem token_frame38 (c : Ctx38) :
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [tokenCall38 c] 0 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .genesis) c.a) (tokenCall38 c) := by
  intro reached key unpassed
  have metas : (Plan14 c.token c.V).instruction.accounts.val =
      [⟨(c.V 4).key,false,true⟩,⟨(c.V 3).key,false,false⟩,⟨(c.V 6).key,false,true⟩,⟨(c.V 5).key,true,false⟩] := rfl
  rw [metas] at unpassed
  have sourceDifferent : key ≠ (c.V 4).key :=
    Ne.symm (unpassed ⟨(c.V 4).key,false,true⟩ (by simp))
  have vaultDifferent : key ≠ (c.V 6).key :=
    Ne.symm (unpassed ⟨(c.V 6).key,false,true⟩ (by simp))
  change c38 c key = b'38 c key
  simp [c38,CopiesPost10,sourceDifferent,vaultDifferent]

theorem system_frame_row38 (c : Ctx38) (d : Distinct28 c.a) (metas : SystemMetas30 c.ix (c.a 8).key (c.a 2).key) :
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [sysCall38 c] 0 c.ix
      (SystemInfos26 (layout26 .genesis) c.a) (sysCall38 c) := by
  intro reached key unpassed
  exact sys_frame38 c d metas key unpassed

theorem genesis_sys_cpi_frames38 (c : Ctx38) (d : Distinct28 c.a)
    (metas : SystemMetas30 c.ix (c.a 8).key (c.a 2).key) : CpiFrames26 (GenesisSysRoot38 c) := by
  show ChildFrames26 _
  refine ⟨?_,?_,trivial,trivial⟩
  · exact system_frame_row38 c d metas
  · exact token_frame38 c

/-- Candidate row S (not adopted) at the one System call; the Token call and the
two writes need only the program ids. -/
theorem genesis_sys_bodies38 (system : solana_pubkey.Pubkey) (c : Ctx38) (d : Distinct28 c.a)
    (different : system ≠ c.token) (metas : SystemMetas30 c.ix (c.a 8).key (c.a 2).key) :
    SystemBodies26 system (GenesisSysRoot38 c) := by
  show SysBodies26 system _
  refine ⟨?_,?_,trivial,trivial⟩
  · intro _ _
    exact ⟨rfl,rfl,sys_frame38 c d metas⟩
  · intro program
    exact absurd program (Ne.symm different)

#print axioms sys_frame38
#print axioms token_frame38
#print axioms genesis_sys_cpi_frames38
#print axioms genesis_sys_bodies38
end AspisRefine.BorrowFix38
end
