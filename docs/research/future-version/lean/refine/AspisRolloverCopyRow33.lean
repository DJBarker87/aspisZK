import AspisRolloverBuilders33

/-! Round 33, item 2. The copy-out row at the last System call, stated at the
arguments of the call the execution made.

`LastSystemCopyRow31` instantiates the adopted copy-out row `copyOneStateAt` with
the execution function equal to the emitted `account_write.invoke_signed_copy_v1`
and with the seeds and the index quantified over ALL values. The adopted row is
about the occurrence reached (`ReachedCall` fixes the instruction and the infos);
at an occurrence the seeds and the index are those the helper passes. Quantifying
them over every value asks the opaque constant to satisfy the row at calls the
execution never made. `allargs_row_not_from_occurrence33` compiles that the
all-arguments form does not follow from the observed call and the row at the
occurrence's own arguments (a schematic counterexample over an arbitrary function
of the same shape; the real constant is opaque).

`LastSystemCopyRow33` (guarded by the `PrefixShape26` clause, so `q` is a System call) fixes the seeds to `SignerSeeds30 (PageSeeds30 s next bump)`
and the index to `1`, where `s`, `next`, `bump` are the values the emitted
`load_deposit_inputs_v1`, `select_deposit_page_mode_v1` and `as_ref` return on the
entry (the arguments of the helper's call; they are functions of the entry, so
unique). It is an instance of the adopted row at the occurrence, with the same
shape as the Token site inside `AtSuccessfulSites26` (which fixes its seeds
`EmptySeeds10` and its indices `0`, `2`).

* `row33_of_row31`: the all-arguments row implies the new one (a weakening).
* `readback_of33`: `ReadBack30` from `HelperLink31` and the new row.
* `Antecedent33`, `antecedent30_of33'`: `Antecedent31` with the new row, and the
  derivation of `Antecedent30` from it and the builder contract. -/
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

/-- Instance of the ADOPTED copy-out row at the last System call of the entry body, at
the arguments of that call: the seeds and index the helper passes
(`SignerSeeds30 (PageSeeds30 s next bump)`, `1`), with `s`, `next`, `bump` the values the
emitted entry code computes. The instruction and the infos are those of the occurrence
(`ReachedCall`). -/
def LastSystemCopyRow33 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (root : Execution21) : Prop :=
  ∀ (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21),
    root = .call entryIx (Entry26 (layout26 .rollover) a) [] b w2 true (Body26 sys tok rest) →
    PrefixShape26 system (a 9) (a 3) (SystemInfos26 (layout26 .rollover) a) .CreateOrAllocateSystemOwned sys →
    ∀ q, sys.getLast? = some q →
    ∀ (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8) (s : Slice U8),
      pair_forest.load_deposit_inputs_v1 pool (Entry26 (layout26 .rollover) a) data = .ok (.Ok inputs) →
      pair_forest.select_deposit_page_mode_v1 pool (Entry26 (layout26 .rollover) a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshRollover .CreateOrAllocateSystemOwned next bump,4#usize,11#usize)) →
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key = .ok s →
      ∀ (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo),
        AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt
          (fun _ => account_write.invoke_signed_copy_v1) [q] 0 ix infos
          (SignerSeeds30 (PageSeeds30 s next bump)) 1#usize q

theorem row33_of_row31 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (root : Execution21) (row : LastSystemCopyRow31 a root) :
    LastSystemCopyRow33 pool system a data root := by
  intro entryIx b w2 sys tok rest hroot _ q hq inputs next bump s _ _ _ ix infos
  exact row entryIx b w2 sys tok rest hroot q hq ix infos _ 1#usize

/-- The all-arguments form is strictly stronger: it does not follow from an observed call
and the row at that call's own arguments. For any function `f` of the shape of the
copy-out external, the row at the occurrence's arguments can hold (with the call
observed) while the row at other seeds fails. -/
theorem allargs_row_not_from_occurrence33
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {seeds0 seeds1 : Slice (Slice (Slice U8))} {idx : Usize} {account : solana_account_info.AccountInfo}
    {copy0 copy1 : account_write.AccountCopyV1} {q : Execution21}
    {signers : List solana_pubkey.Pubkey} {b c : PhysicalAccountState} {body : Execution21}
    (hq : q = .call ix infos signers b c true body)
    (hacc : Slice.index_usize infos idx = .ok account) (hpost : q.post account.key = copy0)
    (hne : copy1 ≠ copy0) (hs : seeds1 ≠ seeds0) :
    ∃ f : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
        Slice (Slice (Slice U8)) → Usize →
        Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError),
      f ix infos seeds0 idx = .ok (.Ok copy0) ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt (fun _ => f) [q] 0 ix infos seeds0 idx q ∧
      ¬ AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt (fun _ => f) [q] 0 ix infos seeds1 idx q := by
  refine ⟨fun _ _ s _ => if s = seeds0 then .ok (.Ok copy0) else .ok (.Ok copy1),by simp,?_,?_⟩
  · intro _ copy account' hrun hacc'
    simp only [if_true] at hrun
    have e := Result.ok_injective hrun
    have e' := core.result.Result.Ok.inj e
    have a' := Result.ok_injective (hacc.symm.trans hacc')
    subst e' a'
    exact hpost
  · intro h
    have reached : AspisRefine.BorrowFix1.ReachedCall [q] 0 ix infos q :=
      ⟨rfl,signers,b,c,body,hq⟩
    have := h reached copy1 account (by simp [hs]) hacc
    exact hne (this.symm.trans hpost)

theorem readback_of33
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {root : Execution21}
    (link : HelperLink31 pool system a root) (row : LastSystemCopyRow33 pool system a data root) :
    ReadBack30 pool system a data root := by
  intro entryIx b w2 sys tok rest runtime0 runtime1 hroot hshape inputs next bump s loaded selected asRef
    copy created
  obtain ⟨is,rt,ix,hinstrs,hlast,hinv⟩ := helper_shape31 solana cloneRow runtime0 runtime1 (a 9) (a 3) (a 10)
    8256#usize pool (PageSeeds30 s next bump) copy created
  have hmap := link entryIx b w2 sys tok rest hroot hshape is hinstrs
  obtain ⟨q,hq,hix⟩ := last_call31 sys is ix hmap hlast
  obtain ⟨-,hall⟩ := id hshape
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
  have := row entryIx b w2 sys tok rest hroot hshape q hq inputs next bump s loaded selected asRef ix
    (SystemInfos26 (layout26 .rollover) a) reached copy (a 3) hrun index
  exact ⟨q,hq,this⟩

/-- `Antecedent31` with the occurrence-argument copy row. -/
def Antecedent33
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26 .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  pool ≠ system ∧ PageSystemOwned30 system a root ∧ HelperLink31 pool system a root ∧
  LastSystemCopyRow33 pool system a data root

theorem antecedent33_of31
    {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize}
    (h : Antecedent31 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Antecedent33 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top := by
  obtain ⟨h26,different,pageOwned,link,row⟩ := h
  exact ⟨h26,different,pageOwned,link,row33_of_row31 pool system a data root row⟩

theorem antecedent30_of33'
    (row : AspisContracts.SdkInstructionBuilders.systemMetas33)
    {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize}
    (h : Antecedent33 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Antecedent30 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top := by
  obtain ⟨h26,different,pageOwned,link,copyRow⟩ := h
  have cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,clones,-⟩ := h26
    exact clones
  exact ⟨h26,different,pageOwned,readback_of33 cloneRow link copyRow,
    sysmetas_of32 (systemBuilderBound_of_contract33 row) link cloneRow
      (helper_run31 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top h26
        different pageOwned)⟩

#print axioms row33_of_row31
#print axioms allargs_row_not_from_occurrence33
#print axioms readback_of33
#print axioms antecedent33_of31
#print axioms antecedent30_of33'
end AspisRefine.BorrowFix31
end
