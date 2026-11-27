import AspisGenesisSysWorld39
import AspisRolloverSysTree30
import contracts.SdkInstructionBuilders_poolTransfer
import contracts.SdkInstructionBuilders_poolAllocate
import contracts.SdkInstructionBuilders_poolAssign

/-! Round 40. The two pre-funded System legs of `create_or_allocate_pda_copy_v1`, for any payer
and page keys: `transfer`, `allocate`, `assign` (the page holds lamports below the required
amount) and `allocate`, `assign` (it holds the required amount or more). The legs are functions
of the entry state; the states after each call change only the page (and, for `transfer`, the
payer): the transfer credits the page to its final lamports `lam` and debits the payer by the
deficit `D`, `allocate` replaces the page data by 8256 zero bytes, `assign` makes the page
program-owned (`CreatedPage30 pool lam`). `stepsGood_T40` and `stepsGood_A40` give
`StepsGood39` from the three (two) emitted builders, the adopted builder program-id rows, the
builder metas bounds and existence (`systemMetas33`, `systemMetasExist33`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix26 AspisRefine.BorrowFix30 AspisRefine.BorrowFix31
open AspisRefine.BorrowFix39
attribute [local instance] Classical.propDecidable

/-- State after `transfer`: the payer debited by `D`, the page credited to `lam`. -/
def tState40 (payer page : solana_pubkey.Pubkey) (D lam : U64) (pre : PhysicalAccountState) :
    PhysicalAccountState := fun key =>
  if key = page then {pre key with copied_lamports := lam}
  else if key = payer then {pre key with copied_lamports := U64.wrapping_sub (pre key).copied_lamports D}
  else pre key

/-- State after `allocate`: the page data is 8256 zero bytes. -/
def aState40 (pool page : solana_pubkey.Pubkey) (lam : U64) (s : PhysicalAccountState) :
    PhysicalAccountState := fun key =>
  if key = page then {s key with copied_data := (CreatedPage30 pool lam).copied_data} else s key

/-- State after `assign`: the page is the program-owned created page. -/
def gState40 (pool page : solana_pubkey.Pubkey) (lam : U64) (s : PhysicalAccountState) :
    PhysicalAccountState := fun key =>
  if key = page then CreatedPage30 pool lam else s key

def stepsT40 (pool payer page : solana_pubkey.Pubkey) (ixT ixA ixG : solana_instruction.Instruction)
    (D lam : U64) (pre : PhysicalAccountState) :
    List (solana_instruction.Instruction × PhysicalAccountState × PhysicalAccountState) :=
  [(ixT,pre,tState40 payer page D lam pre),
   (ixA,tState40 payer page D lam pre,aState40 pool page lam (tState40 payer page D lam pre)),
   (ixG,aState40 pool page lam (tState40 payer page D lam pre),
     gState40 pool page lam (aState40 pool page lam (tState40 payer page D lam pre)))]

def finT40 (pool payer page : solana_pubkey.Pubkey) (D lam : U64) (pre : PhysicalAccountState) :
    PhysicalAccountState :=
  gState40 pool page lam (aState40 pool page lam (tState40 payer page D lam pre))

def stepsA40 (pool page : solana_pubkey.Pubkey) (ixA ixG : solana_instruction.Instruction)
    (lam : U64) (pre : PhysicalAccountState) :
    List (solana_instruction.Instruction × PhysicalAccountState × PhysicalAccountState) :=
  [(ixA,pre,aState40 pool page lam pre),
   (ixG,aState40 pool page lam pre,gState40 pool page lam (aState40 pool page lam pre))]

def finA40 (pool page : solana_pubkey.Pubkey) (lam : U64) (pre : PhysicalAccountState) :
    PhysicalAccountState :=
  gState40 pool page lam (aState40 pool page lam pre)

theorem not_meta_keys40 {ix : solana_instruction.Instruction} {payer page : solana_pubkey.Pubkey}
    (metas : SystemMetas30 ix payer page) {key : solana_pubkey.Pubkey}
    (unpassed : ∀ m ∈ ix.accounts.val, m.pubkey ≠ key) : key ≠ payer ∧ key ≠ page := by
  obtain ⟨⟨m1,mem1,e1⟩,⟨m2,mem2,e2⟩,-⟩ := metas
  exact ⟨fun h => unpassed m1 mem1 (by rw [e1,h]),fun h => unpassed m2 mem2 (by rw [e2,h])⟩

theorem stepsGood_T40 (system pool payer page : solana_pubkey.Pubkey)
    (ixT ixA ixG : solana_instruction.Instruction) (D lam : U64) (pre : PhysicalAccountState)
    (pT : ixT.program_id = system) (pA : ixA.program_id = system) (pG : ixG.program_id = system)
    (cT : ∃ amount, solana_system_interface.instruction.transfer payer page amount = .ok ixT)
    (cA : ∃ space, solana_system_interface.instruction.allocate page space = .ok ixA)
    (cG : solana_system_interface.instruction.assign page pool = .ok ixG)
    (mT : SystemMetas30 ixT payer page) (mA : SystemMetas30 ixA page page) (mG : SystemMetas30 ixG page page) :
    StepsGood39 system payer page pre (finT40 pool payer page D lam pre) (stepsT40 pool payer page ixT ixA ixG D lam pre) := by
  obtain ⟨amount,bT⟩ := cT
  obtain ⟨space,bA⟩ := cA
  have boundOf : ∀ ix, SystemMetas30 ix page page → ∀ m ∈ ix.accounts.val, m.pubkey = payer ∨ m.pubkey = page := by
    intro ix m' m hm
    rcases m'.2.2 m hm with h | h <;> exact Or.inr h
  refine ⟨rfl,⟨pT,⟨payer,page,false,true,.transfer payer page amount bT,rfl,Or.inl rfl⟩,mT.2.2,?_⟩,
    rfl,⟨pA,⟨page,page,true,false,.allocate page space bA,rfl,Or.inr rfl⟩,boundOf _ mA,?_⟩,
    rfl,⟨pG,⟨page,page,true,false,.assign page pool cG,rfl,Or.inr rfl⟩,boundOf _ mG,?_⟩,rfl⟩
  · intro key unpassed
    obtain ⟨kp,kg⟩ := not_meta_keys40 mT unpassed
    simp [tState40,kp,kg]
  · intro key unpassed
    obtain ⟨-,kg⟩ := not_meta_keys40 mA unpassed
    simp [aState40,kg]
  · intro key unpassed
    obtain ⟨-,kg⟩ := not_meta_keys40 mG unpassed
    simp [gState40,kg]

theorem stepsGood_A40 (system pool payer page : solana_pubkey.Pubkey)
    (ixA ixG : solana_instruction.Instruction) (lam : U64) (pre : PhysicalAccountState)
    (pA : ixA.program_id = system) (pG : ixG.program_id = system)
    (cA : ∃ space, solana_system_interface.instruction.allocate page space = .ok ixA)
    (cG : solana_system_interface.instruction.assign page pool = .ok ixG)
    (mA : SystemMetas30 ixA page page) (mG : SystemMetas30 ixG page page) :
    StepsGood39 system payer page pre (finA40 pool page lam pre) (stepsA40 pool page ixA ixG lam pre) := by
  obtain ⟨space,bA⟩ := cA
  have boundOf : ∀ ix, SystemMetas30 ix page page → ∀ m ∈ ix.accounts.val, m.pubkey = payer ∨ m.pubkey = page := by
    intro ix m' m hm
    rcases m'.2.2 m hm with h | h <;> exact Or.inr h
  refine ⟨rfl,⟨pA,⟨page,page,true,false,.allocate page space bA,rfl,Or.inr rfl⟩,boundOf _ mA,?_⟩,
    rfl,⟨pG,⟨page,page,true,false,.assign page pool cG,rfl,Or.inr rfl⟩,boundOf _ mG,?_⟩,rfl⟩
  · intro key unpassed
    obtain ⟨-,kg⟩ := not_meta_keys40 mA unpassed
    simp [aState40,kg]
  · intro key unpassed
    obtain ⟨-,kg⟩ := not_meta_keys40 mG unpassed
    simp [gState40,kg]

theorem finT_page40 (pool payer page : solana_pubkey.Pubkey) (D lam : U64) (pre : PhysicalAccountState) :
    finT40 pool payer page D lam pre page = CreatedPage30 pool lam := by
  simp [finT40,gState40]

theorem finA_page40 (pool page : solana_pubkey.Pubkey) (lam : U64) (pre : PhysicalAccountState) :
    finA40 pool page lam pre page = CreatedPage30 pool lam := by
  simp [finA40,gState40]

#print axioms stepsGood_T40
#print axioms stepsGood_A40
#print axioms finT_page40
end AspisRefine.BorrowFix40
end
