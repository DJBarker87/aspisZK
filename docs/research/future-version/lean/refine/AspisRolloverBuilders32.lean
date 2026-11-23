import AspisRolloverPremises31
import AspisRolloverMetasGap31
import SdkInstructionBuilders_unseededWritable6
import contracts.SdkInstructionBuilders_transferWritable

/-! Round 32, item 1 and the second half of item 2.

What the existing `SdkInstructionBuilders` contract files state about the four
unseeded System builders (`poolCreateAccount`, `poolAllocate`, `poolAssign`,
`poolTransfer`: the program id; `unseededWritable6`, `transferWritable`: the
writable metas lie in {payer, target}; `poolAccountMeta`: the `AccountMeta`
constructors), and what none of them states (the account list as a whole).

* `helper_writable32`: from the two writable-set contracts and the helper's
  instruction list, every writable meta of every helper instruction is the
  payer or the new page. This is all the existing contract files give.
* `contracts_leave_existence_open32`, `contracts_leave_bound_open32`: an
  instruction with NO metas, and an instruction with one extra READ-ONLY meta,
  satisfy the consequent of every existing per-instruction contract and violate
  the account-list conjuncts of `SystemBuilderAccounts31`.
* `SystemBuilderBound32`: the part of `SystemBuilderAccounts31` that the
  Layer 1 derivation uses (no meta outside the payer and the target). The
  existence conjuncts (the payer and the target do appear) are used only by
  the witness side (`sys_frame30`), not by `sysmetas_of31`.
* `antecedent30_of32`: `antecedent30_of31` with `SystemBuilderBound32` in place
  of `SystemBuilderAccounts31`.
* `helperInstrs_unique32`: `HelperInstrs31` determines the instruction list, so
  `HelperLink31` (an equation of lists for every `is` satisfying it) cannot
  contradict itself. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix31
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- What the existing writable-set contracts give for the helper's instructions. -/
theorem helper_writable32 (w6 : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (wt : AspisContracts.SdkInstructionBuilders.transferWritable)
    (payer account sysacct : solana_account_info.AccountInfo) (exact : Usize) (owner : solana_pubkey.Pubkey)
    (is : List solana_instruction.Instruction) (h : HelperInstrs31 payer account sysacct exact owner is) :
    ∀ ix ∈ is, ∀ key, instructionWritable ix key → key = payer.key ∨ key = account.key := by
  obtain ⟨rentVal,req,accl,-,-,cases⟩ := h
  intro ix mem key hw
  rcases cases with ⟨-,i,hb,rfl⟩ | ⟨-,-,i1,i2,i3,hb1,hb2,hb3,rfl⟩ | ⟨-,-,i2,i3,hb2,hb3,rfl⟩
  · have := List.mem_singleton.mp mem
    subst this
    exact w6.1 _ _ _ _ _ _ hb key hw
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact wt _ _ _ _ hb1 key hw
    · exact Or.inr (w6.2.1 _ _ _ hb2 key hw)
    · exact Or.inr (w6.2.2 _ _ _ hb3 key hw)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact Or.inr (w6.2.1 _ _ _ hb2 key hw)
    · exact Or.inr (w6.2.2 _ _ _ hb3 key hw)

/-- An instruction with no metas at all satisfies the consequent of every existing
per-instruction contract (program id; writable set) and states no account list. -/
theorem contracts_leave_existence_open32 (system payer target : solana_pubkey.Pubkey) :
    ∃ ix : solana_instruction.Instruction, ix.program_id = system ∧
      (∀ key, instructionWritable ix key → key = payer ∨ key = target) ∧
      ¬ (∃ m ∈ ix.accounts.val, m.pubkey = payer) ∧ ¬ (∃ m ∈ ix.accounts.val, m.pubkey = target) := by
  refine ⟨{ program_id := system
            accounts := ⟨Array.to_slice (Array.make 0#usize [])⟩
            data := ⟨Array.to_slice (Array.make 0#usize [])⟩ },rfl,?_,?_,?_⟩
  · intro key ⟨am,mem,hk,hw⟩
    have mem' : am ∈ ([] : List solana_instruction.account_meta.AccountMeta) := mem
    simp at mem'
  · rintro ⟨m,mem,-⟩
    have mem' : m ∈ ([] : List solana_instruction.account_meta.AccountMeta) := mem
    simp at mem'
  · rintro ⟨m,mem,-⟩
    have mem' : m ∈ ([] : List solana_instruction.account_meta.AccountMeta) := mem
    simp at mem'

/-- Restates round 31's compiled fact with the same consequents: an extra read-only
meta is not excluded by any existing per-instruction contract. -/
theorem contracts_leave_bound_open32 (system payer target vault : solana_pubkey.Pubkey)
    (vp : vault ≠ payer) (vt : vault ≠ target) :
    ∃ ix : solana_instruction.Instruction, ix.program_id = system ∧
      (∀ key, instructionWritable ix key → key = payer ∨ key = target) ∧
      ¬ (∀ m ∈ ix.accounts.val, m.pubkey = payer ∨ m.pubkey = target) :=
  adopted_rows_leave_metas_open31 system payer target vault vp vt

/-- The part of `SystemBuilderAccounts31` used by the Layer 1 derivation: no meta of
an unseeded System builder's instruction addresses an account other than its
payer and its target. -/
def SystemBuilderBound32 : Prop :=
  (∀ payer target amount space owner ix,
    solana_system_interface.instruction.create_account payer target amount space owner = .ok ix →
    ∀ m ∈ ix.accounts.val, m.pubkey = payer ∨ m.pubkey = target) ∧
  (∀ payer target amount ix, solana_system_interface.instruction.transfer payer target amount = .ok ix →
    ∀ m ∈ ix.accounts.val, m.pubkey = payer ∨ m.pubkey = target) ∧
  (∀ target space ix, solana_system_interface.instruction.allocate target space = .ok ix →
    ∀ m ∈ ix.accounts.val, m.pubkey = target) ∧
  (∀ target owner ix, solana_system_interface.instruction.assign target owner = .ok ix →
    ∀ m ∈ ix.accounts.val, m.pubkey = target)

theorem bound_of_accounts32 (row : SystemBuilderAccounts31) : SystemBuilderBound32 :=
  ⟨fun _ _ _ _ _ _ hb m hm => (row.1 _ _ _ _ _ _ hb).2.2 m hm,
   fun _ _ _ _ hb m hm => (row.2.1 _ _ _ _ hb).2.2 m hm,
   fun _ _ _ hb m hm => by simpa using (row.2.2.1 _ _ _ hb).2.2 m hm,
   fun _ _ _ hb m hm => by simpa using (row.2.2.2 _ _ _ hb).2.2 m hm⟩

theorem instr_bound32 (row : SystemBuilderBound32)
    (payer account sysacct : solana_account_info.AccountInfo) (exact : Usize) (owner : solana_pubkey.Pubkey)
    (is : List solana_instruction.Instruction) (h : HelperInstrs31 payer account sysacct exact owner is) :
    ∀ ix ∈ is, ∀ m ∈ ix.accounts.val, m.pubkey = payer.key ∨ m.pubkey = account.key := by
  obtain ⟨rentVal,req,accl,-,-,cases⟩ := h
  intro ix mem m hm
  rcases cases with ⟨-,i,hb,rfl⟩ | ⟨-,-,i1,i2,i3,hb1,hb2,hb3,rfl⟩ | ⟨-,-,i2,i3,hb2,hb3,rfl⟩
  · have := List.mem_singleton.mp mem
    subst this
    exact row.1 _ _ _ _ _ _ hb m hm
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact row.2.1 _ _ _ _ hb1 m hm
    · exact Or.inr (row.2.2.1 _ _ _ hb2 m hm)
    · exact Or.inr (row.2.2.2 _ _ _ hb3 m hm)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact Or.inr (row.2.2.1 _ _ _ hb2 m hm)
    · exact Or.inr (row.2.2.2 _ _ _ hb3 m hm)

theorem sysmetas_of32 (row : SystemBuilderBound32)
    {pool system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {root : Execution21} (link : HelperLink31 pool system a root)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (run : ∃ (rt0 rt1 : processor.SolanaPoolCpiRuntimeV1) (seeds : Slice (Slice U8))
      (copy : account_write.AccountCopyV1),
      processor.create_or_allocate_pda_copy_v1 solana rt0 (a 9) (a 3) (a 10) 8256#usize pool seeds =
        .ok (.Ok copy,rt1)) :
    SysMetas30 system a root := by
  intro entryIx b w2 sys tok rest hroot hshape p mem ix infos signers b' c' success body hp m hm
  obtain ⟨rt0,rt1,seeds,copy,created⟩ := run
  obtain ⟨is,-,-,hinstrs,-,-⟩ := helper_shape31 solana cloneRow rt0 rt1 (a 9) (a 3) (a 10) 8256#usize pool seeds
    copy created
  have hmap := link entryIx b w2 sys tok rest hroot hshape is hinstrs
  have hmem : some ix ∈ sys.map CallIx31 := List.mem_map.mpr ⟨p,mem,by rw [hp]; rfl⟩
  rw [hmap] at hmem
  obtain ⟨ix2,mem2,eq2⟩ := List.mem_map.mp hmem
  have eq3 : ix2 = ix := Option.some.inj eq2
  subst eq3
  exact instr_bound32 row (a 9) (a 3) (a 10) 8256#usize pool is hinstrs ix2 mem2 m hm

/-- `antecedent30_of31` with the bound-only builder premise. -/
theorem antecedent30_of32 (row : SystemBuilderBound32)
    {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize}
    (h : Antecedent31 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Antecedent30 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top := by
  obtain ⟨h26,different,pageOwned,link,copyRow⟩ := h
  have cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,clones,-⟩ := h26
    exact clones
  exact ⟨h26,different,pageOwned,readback_of31 cloneRow link copyRow,
    sysmetas_of32 row link cloneRow (helper_run31 pool token system a data rent runtime runtimeOut cells lamports
      root entryIx depth top h26 different pageOwned)⟩

/-- `HelperInstrs31` determines the helper's instruction list. -/
theorem helperInstrs_unique32 (payer account sysacct : solana_account_info.AccountInfo) (exact : Usize)
    (owner : solana_pubkey.Pubkey) (is is' : List solana_instruction.Instruction)
    (h : HelperInstrs31 payer account sysacct exact owner is)
    (h' : HelperInstrs31 payer account sysacct exact owner is') : is = is' := by
  obtain ⟨r1,q1,l1,g1,f1,c1⟩ := h
  obtain ⟨r2,q2,l2,g2,f2,c2⟩ := h'
  have hr : r1 = r2 := core.result.Result.Ok.inj (Result.ok_injective (g1.symm.trans g2))
  subst hr
  have hp := core.result.Result.Ok.inj (Result.ok_injective (f1.symm.trans f2))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  rcases c1 with ⟨ha,i,hb,rfl⟩ | ⟨ha,hs,i1,i2,i3,hb1,hb2,hb3,rfl⟩ | ⟨ha,hs,i2,i3,hb2,hb3,rfl⟩ <;>
  rcases c2 with ⟨ha',j,hc,rfl⟩ | ⟨ha',hs',j1,j2,j3,hc1,hc2,hc3,rfl⟩ | ⟨ha',hs',j2,j3,hc2,hc3,rfl⟩
  · have e := Result.ok_injective (hb.symm.trans hc); subst e; rfl
  · exact absurd ha ha'
  · exact absurd ha ha'
  · exact absurd ha' ha
  · have e1 := Result.ok_injective (hb1.symm.trans hc1)
    have e2 := Result.ok_injective (hb2.symm.trans hc2)
    have e3 := Result.ok_injective (hb3.symm.trans hc3)
    subst e1 e2 e3; rfl
  · exact absurd hs' hs
  · exact absurd ha' ha
  · exact absurd hs hs'
  · have e2 := Result.ok_injective (hb2.symm.trans hc2)
    have e3 := Result.ok_injective (hb3.symm.trans hc3)
    subst e2 e3; rfl

#print axioms helper_writable32
#print axioms contracts_leave_existence_open32
#print axioms contracts_leave_bound_open32
#print axioms bound_of_accounts32
#print axioms antecedent30_of32
#print axioms helperInstrs_unique32
end AspisRefine.BorrowFix31
end
