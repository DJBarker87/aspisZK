import AspisGenesisSysWhole40
import AspisSysLeg40
import contracts.SdkInstructionBuilders_systemMetasExist33

/-! Round 40. The two pre-funded legs of the genesis deposit as `LegFacts39`: the three System
calls `transfer`, `allocate`, `assign` (`legT40`), or the two calls `allocate`, `assign`
(`legA40`), at the genesis indices (payer 8, page 2, the three infos of
`SystemInfos26 (layout26 .genesis) a`, signers the payer and the page, as in round 38). The
facts come from the emitted builders' equations at the tuple's arguments, the adopted
builder rows (`poolTransfer`, `poolAllocate`, `poolAssign`: the instruction goes to the System
program) and the builder metas projections `systemMetas33` (bound) and `systemMetasExist33`
(existence of the payer's and the page's metas). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40G
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
open AspisRefine.BorrowFix38 AspisRefine.BorrowFix39 AspisRefine.BorrowFix40
attribute [local instance] Classical.propDecidable

def legT40 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (ixT ixA ixG : solana_instruction.Instruction) (D lam : U64) (pre : PhysicalAccountState) : SysLeg39 :=
  ⟨stepsExec39 (SystemInfos26 (layout26 .genesis) a) [(a 8).key,(a 2).key]
    (stepsT40 pool (a 8).key (a 2).key ixT ixA ixG D lam pre),
   finT40 pool (a 8).key (a 2).key D lam pre⟩

def legA40 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (ixA ixG : solana_instruction.Instruction) (lam : U64) (pre : PhysicalAccountState) : SysLeg39 :=
  ⟨stepsExec39 (SystemInfos26 (layout26 .genesis) a) [(a 8).key,(a 2).key]
    (stepsA40 pool (a 2).key ixA ixG lam pre),
   finA40 pool (a 2).key lam pre⟩

theorem legfT40 (system pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (ixT ixA ixG : solana_instruction.Instruction) (D lam : U64)
    (transferRow : AspisContracts.SdkInstructionBuilders.poolTransfer)
    (allocateRow : AspisContracts.SdkInstructionBuilders.poolAllocate)
    (assignRow : AspisContracts.SdkInstructionBuilders.poolAssign)
    (boundRow : AspisContracts.SdkInstructionBuilders.systemMetas33)
    (existRow : AspisContracts.SdkInstructionBuilders.systemMetasExist33)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (bT : solana_system_interface.instruction.transfer (a 8).key (a 2).key D = .ok ixT)
    (bA : solana_system_interface.instruction.allocate (a 2).key 8256#u64 = .ok ixA)
    (bG : solana_system_interface.instruction.assign (a 2).key pool = .ok ixG) (pre : PhysicalAccountState) :
    LegFacts39 system pool a lam pre (legT40 pool a ixT ixA ixG D lam pre) := by
  have prog : ∀ {ix : solana_instruction.Instruction}, (∃ s, solana_sdk_ids.system_program.id = .ok s ∧
      ix.program_id = s) → ix.program_id = system := by
    rintro ix ⟨s,hs,hp⟩
    have := Result.ok_injective (hs.symm.trans systemId)
    rw [hp,this]
  have pT := prog (transferRow _ _ _ _ bT)
  have pA := prog (allocateRow _ _ _ bA)
  have pG := prog (assignRow _ _ _ bG)
  have mT : SystemMetas30 ixT (a 8).key (a 2).key :=
    ⟨(existRow.2.1 _ _ _ _ bT).1,(existRow.2.1 _ _ _ _ bT).2,boundRow.2.1 _ _ _ _ bT⟩
  have mA : SystemMetas30 ixA (a 2).key (a 2).key :=
    ⟨existRow.2.2.1 _ _ _ bA,existRow.2.2.1 _ _ _ bA,fun m hm => Or.inl (boundRow.2.2.1 _ _ _ bA m hm)⟩
  have mG : SystemMetas30 ixG (a 2).key (a 2).key :=
    ⟨existRow.2.2.2 _ _ _ bG,existRow.2.2.2 _ _ _ bG,fun m hm => Or.inl (boundRow.2.2.2 _ _ _ bG m hm)⟩
  exact legFacts_of_steps39 system pool a lam pre
    (stepsT40 pool (a 8).key (a 2).key ixT ixA ixG D lam pre) (finT40 pool (a 8).key (a 2).key D lam pre)
    (Or.inr (Or.inr rfl))
    (stepsGood_T40 system pool (a 8).key (a 2).key ixT ixA ixG D lam pre pT pA pG ⟨D,bT⟩ ⟨8256#u64,bA⟩ bG mT mA mG)
    (finT_page40 pool (a 8).key (a 2).key D lam pre) [(a 8).key,(a 2).key]

theorem legfA40 (system pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (ixA ixG : solana_instruction.Instruction) (lam : U64)
    (allocateRow : AspisContracts.SdkInstructionBuilders.poolAllocate)
    (assignRow : AspisContracts.SdkInstructionBuilders.poolAssign)
    (boundRow : AspisContracts.SdkInstructionBuilders.systemMetas33)
    (existRow : AspisContracts.SdkInstructionBuilders.systemMetasExist33)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (bA : solana_system_interface.instruction.allocate (a 2).key 8256#u64 = .ok ixA)
    (bG : solana_system_interface.instruction.assign (a 2).key pool = .ok ixG) (pre : PhysicalAccountState) :
    LegFacts39 system pool a lam pre (legA40 pool a ixA ixG lam pre) := by
  have prog : ∀ {ix : solana_instruction.Instruction}, (∃ s, solana_sdk_ids.system_program.id = .ok s ∧
      ix.program_id = s) → ix.program_id = system := by
    rintro ix ⟨s,hs,hp⟩
    have := Result.ok_injective (hs.symm.trans systemId)
    rw [hp,this]
  have pA := prog (allocateRow _ _ _ bA)
  have pG := prog (assignRow _ _ _ bG)
  have mA : SystemMetas30 ixA (a 2).key (a 2).key :=
    ⟨existRow.2.2.1 _ _ _ bA,existRow.2.2.1 _ _ _ bA,fun m hm => Or.inl (boundRow.2.2.1 _ _ _ bA m hm)⟩
  have mG : SystemMetas30 ixG (a 2).key (a 2).key :=
    ⟨existRow.2.2.2 _ _ _ bG,existRow.2.2.2 _ _ _ bG,fun m hm => Or.inl (boundRow.2.2.2 _ _ _ bG m hm)⟩
  exact legFacts_of_steps39 system pool a lam pre
    (stepsA40 pool (a 2).key ixA ixG lam pre) (finA40 pool (a 2).key lam pre)
    (Or.inr (Or.inl rfl))
    (stepsGood_A40 system pool (a 8).key (a 2).key ixA ixG lam pre pA pG ⟨8256#u64,bA⟩ bG mA mG)
    (finA_page40 pool (a 2).key lam pre) [(a 8).key,(a 2).key]

#print axioms legfT40
#print axioms legfA40
end AspisRefine.BorrowFix40G
end
