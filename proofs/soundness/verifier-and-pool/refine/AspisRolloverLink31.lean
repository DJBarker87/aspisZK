import AspisRolloverHelper31
import contracts.RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt

/-! Round 31. ReadBack30 and SysMetas30 from named, smaller facts.

* `HelperLink31` (candidate, NOT adopted, source-supplied occurrence fact): the
  System calls of the entry body, in order, carry exactly the instructions that
  `create_or_allocate_pda_copy_v1` builds from its arguments. It is the System
  analogue of the Token site, whose call is identified with `plan.instruction`
  inside `AtSuccessfulSites26`; `PrefixShape26` only says each System call is built
  by some System builder at the page.
* `LastSystemCopyRow31` (an instance of the ADOPTED RuntimeCpi + S2TrustedSdkBorrow
  copy-out row `copyOneStateAt`, taken once at the last System call, with the
  execution function equal to the emitted `account_write.invoke_signed_copy_v1`).
* `SystemBuilderAccounts31` (candidate SDK row, NOT adopted): the account lists
  of the four unseeded System builders (solana-system-interface 1.0.0). The
  adopted builder rows bound the writable metas only; the builders are opaque
  external declarations of the emission, so no definition can be computed. -/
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

def CallIx31 : Execution21 → Option solana_instruction.Instruction
  | .call ix _ _ _ _ _ _ => some ix
  | _ => none

/-- CANDIDATE (not adopted). The System calls of the entry body, in order, carry
the instructions the helper builds. -/
def HelperLink31 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  ∀ (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21),
    root = .call entryIx (Entry26 (layout26 .rollover) a) [] b w2 true (Body26 sys tok rest) →
    PrefixShape26 system (a 9) (a 3) (SystemInfos26 (layout26 .rollover) a) .CreateOrAllocateSystemOwned sys →
    ∀ (is : List solana_instruction.Instruction), HelperInstrs31 (a 9) (a 3) (a 10) 8256#usize pool is →
      sys.map CallIx31 = is.map some

/-- Instance of the ADOPTED copy-out row at the last System call of the entry body. -/
def LastSystemCopyRow31 (a : Nat → solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21),
    root = .call entryIx (Entry26 (layout26 .rollover) a) [] b w2 true (Body26 sys tok rest) →
    ∀ q, sys.getLast? = some q →
    ∀ (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (seeds : Slice (Slice (Slice U8))) (index : Usize),
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt
        (fun _ => account_write.invoke_signed_copy_v1) [q] 0 ix infos seeds index q

/-- CANDIDATE SDK row (not adopted): account lists of the four unseeded System builders. -/
def SystemBuilderAccounts31 : Prop :=
  (∀ payer target amount space owner ix,
    solana_system_interface.instruction.create_account payer target amount space owner = .ok ix →
    SystemMetas30 ix payer target) ∧
  (∀ payer target amount ix, solana_system_interface.instruction.transfer payer target amount = .ok ix →
    SystemMetas30 ix payer target) ∧
  (∀ target space ix, solana_system_interface.instruction.allocate target space = .ok ix →
    SystemMetas30 ix target target) ∧
  (∀ target owner ix, solana_system_interface.instruction.assign target owner = .ok ix →
    SystemMetas30 ix target target)

theorem last_call31 (sys : List Execution21) (is : List solana_instruction.Instruction)
    (ix : solana_instruction.Instruction) (hmap : sys.map CallIx31 = is.map some)
    (hlast : is.getLast? = some ix) :
    ∃ q, sys.getLast? = some q ∧ CallIx31 q = some ix := by
  have h := congrArg List.getLast? hmap
  rw [List.getLast?_map,List.getLast?_map,hlast] at h
  cases hq : sys.getLast? with
  | none => simp [hq] at h
  | some q =>
    refine ⟨q,rfl,?_⟩
    simpa [hq] using h

theorem readback_of31
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {root : Execution21}
    (link : HelperLink31 pool system a root) (row : LastSystemCopyRow31 a root) :
    ReadBack30 pool system a data root := by
  intro entryIx b w2 sys tok rest runtime0 runtime1 hroot hshape inputs next bump s loaded selected asRef
    copy created
  obtain ⟨is,rt,ix,hinstrs,hlast,hinv⟩ := helper_shape31 solana cloneRow runtime0 runtime1 (a 9) (a 3) (a 10)
    8256#usize pool (PageSeeds30 s next bump) copy created
  have hmap := link entryIx b w2 sys tok rest hroot hshape is hinstrs
  obtain ⟨q,hq,hix⟩ := last_call31 sys is ix hmap hlast
  obtain ⟨-,hall⟩ := hshape
  obtain ⟨ix',signers',b',c',body',hqeq,hinfo,-⟩ := hall q (List.mem_of_getLast? hq)
  have hix' : ix = ix' := by
    rw [hqeq] at hix
    simpa [CallIx31] using hix.symm
  subst hix'
  have hrun : account_write.invoke_signed_copy_v1 ix (SystemInfos26 (layout26 .rollover) a)
      (SignerSeeds30 (PageSeeds30 s next bump)) 1#usize = .ok (.Ok copy) := by
    rw [← sysSlice31_eq]
    obtain ⟨r,hr,hres⟩ := bind_ok_inv _ _ _ (show (do
      let r ← account_write.invoke_signed_copy_v1 ix (SysSlice31 (a 9) (a 3) (a 10))
        (SignerSeeds30 (PageSeeds30 s next bump)) 1#usize
      Result.ok (r,rt)) = _ from hinv)
    have := Prod.mk.inj (Result.ok_injective hres)
    rw [← this.1]
    exact hr
  have index : Slice.index_usize (SystemInfos26 (layout26 .rollover) a) 1#usize = .ok (a 3) := by
    first
    | rfl
    | (simp [Slice.index_usize,SystemInfos26,layout26,Slice.from]; rfl)
  have reached : AspisRefine.BorrowFix1.ReachedCall [q] 0 ix (SystemInfos26 (layout26 .rollover) a) q :=
    ⟨rfl,signers',b',c',body',hqeq⟩
  have := row entryIx b w2 sys tok rest hroot q hq ix (SystemInfos26 (layout26 .rollover) a)
    (SignerSeeds30 (PageSeeds30 s next bump)) 1#usize reached copy (a 3) hrun index
  exact ⟨q,hq,this⟩

#print axioms readback_of31
end AspisRefine.BorrowFix31
end
