import AspisRolloverWhole40
import AspisSysLeg40
import contracts.SdkInstructionBuilders_systemMetasExist33

/-! Round 40. The two pre-funded legs of the rollover deposit as `LegFacts40R`: the three System
calls `transfer`, `allocate`, `assign` (`legT40r`), or the two calls `allocate`, `assign`
(`legA40r`), at the rollover indices (payer 9, next page 3, the three infos of
`SystemInfos26 (layout26 .rollover) a`, signers the payer and the page). The facts come from the
emitted builders' equations at the tuple's arguments, the adopted builder rows (`poolTransfer`,
`poolAllocate`, `poolAssign`) and the builder metas projections `systemMetas33` and
`systemMetasExist33`, through `stepsGood_T40`, `stepsGood_A40` of `AspisSysLeg40`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40R
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
open AspisRefine.BorrowFix39 AspisRefine.BorrowFix40
attribute [local instance] Classical.propDecidable

def legT40r (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (ixT ixA ixG : solana_instruction.Instruction) (D lam : U64) (pre : PhysicalAccountState) : SysLeg39 :=
  ⟨stepsExec39 (SystemInfos26 (layout26 .rollover) a) [(a 9).key,(a 3).key]
    (stepsT40 pool (a 9).key (a 3).key ixT ixA ixG D lam pre),
   finT40 pool (a 9).key (a 3).key D lam pre⟩

def legA40r (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (ixA ixG : solana_instruction.Instruction) (lam : U64) (pre : PhysicalAccountState) : SysLeg39 :=
  ⟨stepsExec39 (SystemInfos26 (layout26 .rollover) a) [(a 9).key,(a 3).key]
    (stepsA40 pool (a 3).key ixA ixG lam pre),
   finA40 pool (a 3).key lam pre⟩

theorem legfT40r (system pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (ixT ixA ixG : solana_instruction.Instruction) (D lam : U64)
    (transferRow : AspisContracts.SdkInstructionBuilders.poolTransfer)
    (allocateRow : AspisContracts.SdkInstructionBuilders.poolAllocate)
    (assignRow : AspisContracts.SdkInstructionBuilders.poolAssign)
    (boundRow : AspisContracts.SdkInstructionBuilders.systemMetas33)
    (existRow : AspisContracts.SdkInstructionBuilders.systemMetasExist33)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (bT : solana_system_interface.instruction.transfer (a 9).key (a 3).key D = .ok ixT)
    (bA : solana_system_interface.instruction.allocate (a 3).key 8256#u64 = .ok ixA)
    (bG : solana_system_interface.instruction.assign (a 3).key pool = .ok ixG) (pre : PhysicalAccountState) :
    LegFacts40R system pool a lam pre (legT40r pool a ixT ixA ixG D lam pre) := by
  have prog : ∀ {ix : solana_instruction.Instruction}, (∃ s, solana_sdk_ids.system_program.id = .ok s ∧
      ix.program_id = s) → ix.program_id = system := by
    rintro ix ⟨s,hs,hp⟩
    have := Result.ok_injective (hs.symm.trans systemId)
    rw [hp,this]
  have pT := prog (transferRow _ _ _ _ bT)
  have pA := prog (allocateRow _ _ _ bA)
  have pG := prog (assignRow _ _ _ bG)
  have mT : SystemMetas30 ixT (a 9).key (a 3).key :=
    ⟨(existRow.2.1 _ _ _ _ bT).1,(existRow.2.1 _ _ _ _ bT).2,boundRow.2.1 _ _ _ _ bT⟩
  have mA : SystemMetas30 ixA (a 3).key (a 3).key :=
    ⟨existRow.2.2.1 _ _ _ bA,existRow.2.2.1 _ _ _ bA,fun m hm => Or.inl (boundRow.2.2.1 _ _ _ bA m hm)⟩
  have mG : SystemMetas30 ixG (a 3).key (a 3).key :=
    ⟨existRow.2.2.2 _ _ _ bG,existRow.2.2.2 _ _ _ bG,fun m hm => Or.inl (boundRow.2.2.2 _ _ _ bG m hm)⟩
  exact legFacts_of_steps40r system pool a lam pre
    (stepsT40 pool (a 9).key (a 3).key ixT ixA ixG D lam pre) (finT40 pool (a 9).key (a 3).key D lam pre)
    (Or.inr (Or.inr rfl))
    (stepsGood_T40 system pool (a 9).key (a 3).key ixT ixA ixG D lam pre pT pA pG ⟨D,bT⟩ ⟨8256#u64,bA⟩ bG mT mA mG)
    (finT_page40 pool (a 9).key (a 3).key D lam pre) [(a 9).key,(a 3).key]

theorem legfA40r (system pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (ixA ixG : solana_instruction.Instruction) (lam : U64)
    (allocateRow : AspisContracts.SdkInstructionBuilders.poolAllocate)
    (assignRow : AspisContracts.SdkInstructionBuilders.poolAssign)
    (boundRow : AspisContracts.SdkInstructionBuilders.systemMetas33)
    (existRow : AspisContracts.SdkInstructionBuilders.systemMetasExist33)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (bA : solana_system_interface.instruction.allocate (a 3).key 8256#u64 = .ok ixA)
    (bG : solana_system_interface.instruction.assign (a 3).key pool = .ok ixG) (pre : PhysicalAccountState) :
    LegFacts40R system pool a lam pre (legA40r pool a ixA ixG lam pre) := by
  have prog : ∀ {ix : solana_instruction.Instruction}, (∃ s, solana_sdk_ids.system_program.id = .ok s ∧
      ix.program_id = s) → ix.program_id = system := by
    rintro ix ⟨s,hs,hp⟩
    have := Result.ok_injective (hs.symm.trans systemId)
    rw [hp,this]
  have pA := prog (allocateRow _ _ _ bA)
  have pG := prog (assignRow _ _ _ bG)
  have mA : SystemMetas30 ixA (a 3).key (a 3).key :=
    ⟨existRow.2.2.1 _ _ _ bA,existRow.2.2.1 _ _ _ bA,fun m hm => Or.inl (boundRow.2.2.1 _ _ _ bA m hm)⟩
  have mG : SystemMetas30 ixG (a 3).key (a 3).key :=
    ⟨existRow.2.2.2 _ _ _ bG,existRow.2.2.2 _ _ _ bG,fun m hm => Or.inl (boundRow.2.2.2 _ _ _ bG m hm)⟩
  exact legFacts_of_steps40r system pool a lam pre
    (stepsA40 pool (a 3).key ixA ixG lam pre) (finA40 pool (a 3).key lam pre)
    (Or.inr (Or.inl rfl))
    (stepsGood_A40 system pool (a 9).key (a 3).key ixA ixG lam pre pA pG ⟨8256#u64,bA⟩ bG mA mG)
    (finA_page40 pool (a 3).key lam pre) [(a 9).key,(a 3).key]

#print axioms legfT40r
#print axioms legfA40r
end AspisRefine.BorrowFix40R
end
