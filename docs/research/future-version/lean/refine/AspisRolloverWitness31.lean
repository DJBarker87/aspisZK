import AspisRolloverPremises31
import AspisRolloverWhole30

/-! Round 31. The new candidate premise `HelperLink31` against the round 30
witness trace: the witness trace has the single System call `c.ix`, and the
instructions the helper builds from the witness observations are exactly
`[c.ix]` (the account holds no lamports: one `create_account`). The adopted
copy-row instance `LastSystemCopyRow31` is not proved for the witness (it speaks
about the opaque `invoke_signed_copy_v1` at every seed list); what the witness
supplies is its consequent at the observed occurrence (`CreatedPage30` is the
post-state of the System call at the new page), recorded in
`copy_row_consequent31`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix31
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix26 AspisRefine.Payment AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable

theorem amounts31 (fixed : Fixed10) (system nativeLoader : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (rentS : solana_rent.Rent) (m : U64)
    (signer9 : (a 9).is_signer = true) (writable9 : (a 9).is_writable = true)
    (executable9 : (a 9).executable = false) (owner9 : (a 9).owner = system)
    (key10 : (a 10).key = system) (owner10 : (a 10).owner = nativeLoader)
    (executable10 : (a 10).executable = true) (signer10 : (a 10).is_signer = false)
    (writable10 : (a 10).is_writable = false) (owner3 : (a 3).owner = system)
    (empty : solana_account_info.AccountInfo.data_is_empty (a 3) = .ok true)
    (minimum : solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m)
    (lam : solana_account_info.AccountInfo.impl.lamports (a 3) = .ok 0#u64) :
    processor.fresh_account_creation_amounts_v1 (a 9) (a 9).owner (a 3) (a 10) 8256#usize rentS =
      .ok (.Ok (core.cmp.impls.OrdU64.max m 1#u64,0#u64)) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold processor.fresh_account_creation_amounts_v1 processor.require_payer_owner_and_system_program_v1
  simp [empty,minimum,lam,systemId,nativeId,signer9,writable9,executable9,owner9,key10,owner10,executable10,
    signer10,writable10,owner3,eqRow,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

theorem cast8256_31 : UScalar.cast .U64 (8256#usize) = 8256#u64 := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
  decide

/-- `HelperLink31` holds of the witness trace: the helper's instruction list is `[c.ix]`. -/
theorem helper_link_witness31 (fixed : Fixed10) (system nativeLoader : solana_pubkey.Pubkey) (c : Ctx30)
    (systemToken : system ≠ c.token)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (rentS : solana_rent.Rent) (m : U64) (hreq : c.required = core.cmp.impls.OrdU64.max m 1#u64)
    (signer9 : (c.a 9).is_signer = true) (writable9 : (c.a 9).is_writable = true)
    (executable9 : (c.a 9).executable = false) (owner9 : (c.a 9).owner = system)
    (key10 : (c.a 10).key = system) (owner10 : (c.a 10).owner = nativeLoader)
    (executable10 : (c.a 10).executable = true) (signer10 : (c.a 10).is_signer = false)
    (writable10 : (c.a 10).is_writable = false) (owner3 : (c.a 3).owner = system)
    (rentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rentS))
    (empty : solana_account_info.AccountInfo.data_is_empty (c.a 3) = .ok true)
    (minimum : solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m)
    (lam : solana_account_info.AccountInfo.impl.lamports (c.a 3) = .ok 0#u64)
    (builder : solana_system_interface.instruction.create_account (c.a 9).key (c.a 3).key c.required 8256#u64
      c.pool = .ok c.ix) :
    HelperLink31 c.pool system c.a (RolloverRoot30 c) := by
  intro entryIx b w2 sys tok rest hroot hshape is hinstrs
  have sysEq := sys_eq30 system c systemToken entryIx b w2 sys tok rest hroot hshape
  subst sysEq
  obtain ⟨rentVal,req,accl,hget,hamt,cases⟩ := hinstrs
  have rentEq : rentVal = rentS :=
    core.result.Result.Ok.inj (Result.ok_injective (hget.symm.trans rentGet))
  subst rentEq
  have amounts := amounts31 fixed system nativeLoader c.a systemId nativeId rentVal m signer9 writable9 executable9
    owner9 key10 owner10 executable10 signer10 writable10 owner3 empty minimum lam
  have pair := core.result.Result.Ok.inj (Result.ok_injective (hamt.symm.trans amounts))
  obtain ⟨hreq',haccl⟩ := Prod.mk.inj pair
  subst hreq' haccl
  rcases cases with ⟨-,i,hb,rfl⟩ | ⟨hne,-⟩ | ⟨hne,-⟩
  · rw [cast8256_31,← hreq] at hb
    have : i = c.ix := Result.ok_injective (hb.symm.trans builder)
    subst this
    rfl
  · exact absurd rfl hne
  · exact absurd rfl hne

/-- The consequent of the copy-row instance at the observed occurrence: the copy
the helper returned is the post-state at the new page of the System call. -/
theorem copy_row_consequent31 (c : Ctx30) : (sysCall30 c).post (c.a 3).key = CreatedPage30 c.pool c.lam := by
  change b'30 c (c.a 3).key = CreatedPage30 c.pool c.lam
  simp [b'30]

#print axioms amounts31
#print axioms helper_link_witness31
#print axioms copy_row_consequent31
end AspisRefine.BorrowFix31
end
