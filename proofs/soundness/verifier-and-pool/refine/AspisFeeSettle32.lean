import AspisFeeToken32

/-! Round 10, step 3 (part). The two signed Token settlements of a fee withdrawal, forward direction.

`settle_core32` is `settle21` for a five-account slice at any start and any plan of the two-unit
family `Plan32`: given the clone observations of the five infos, the one combined signed-copy
observation and the two post images, `settle_terminal_withdrawal_v1` returns Ok with the runtime
unchanged. The delta check (`delta32`) compares the post images with the plan's vault_after and
destination_after (here 1 and 1 for the withdrawal, 0 and 1 for the fee), exactly as
`withdrawal_delta21` does for the one-unit vault. `settle_withdrawal32` and `settle_fee32` apply it
to `Entry19`: the withdrawal reads the token suffix [11,16); the fee reads the five clones the
fee helper builds (mint 11, vault 12, payout 16, authority 14, token 15) at relative start 0. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.Fee27 AspisRefine.Fee28 AspisRefine.FeeL1
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The exact-delta check on a five-account slice: the post images carry the plan's balances. -/
theorem delta32 (fixed : Fixed10) (token : solana_pubkey.Pubkey) (S : Slice solana_account_info.AccountInfo)
    (m v d au tk : solana_account_info.AccountInfo)
    (five : vault.exact_five_withdrawal_accounts S = .ok (.Ok (Array.make 5#usize [m,v,d,au,tk]),fun _ => ()))
    (tokenKey : tk.key = token) (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (base : account_write.AccountCopyV1) (mintB authB dstB : Array U8 32#usize)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mintB = .ok m.key)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authB = .ok au.key)
    (destinationCtor : solana_pubkey.Pubkey.new_from_array dstB = .ok d.key)
    (vb va : U64) (vn dn : U8) (bump : U8)
    (hv : core.num.U64.from_le_bytes (AmountArray10 vn) = va)
    (hd : core.num.U64.from_le_bytes (AmountArray10 dn) = 1#u64) :
    vault.validate_exact_withdrawal_delta_v1 S (Plan32 token v.key m.key d.key au.key vb va bump)
      (TokenImage10 base token (Head14 mintB authB) vn).copied_data.deref
      (TokenImage10 base token (Head14 mintB dstB) dn).copied_data.deref = .ok (.Ok ()) := by
  have vp := token_parses14 base token m.key au.key mintB authB vn mintCtor authorityCtor
  have dp := token_parses14 base token m.key d.key mintB dstB dn mintCtor destinationCtor
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [vault.validate_exact_withdrawal_delta_v1,five,
    Array.index_usize,Array.make_val,Plan32,tokenKey,tokenId,eqRow,
    core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,vp,dp,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,hv,hd]

/-- The five infos the Token CPI takes, in order vault, mint, destination, authority, program, as
cloned by the settlement helper. -/
theorem infos32 (fixed : Fixed10) (S : Slice solana_account_info.AccountInfo)
    (m v d au tk : solana_account_info.AccountInfo) (hS : S.val = [m,v,d,au,tk])
    (five : vault.exact_five_withdrawal_accounts S = .ok (.Ok (Array.make 5#usize [m,v,d,au,tk]),fun _ => ()))
    (bm bv bd bau btk : solana_account_info.AccountInfo → Unit)
    (cm : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone m = .ok (m,bm))
    (cv : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone v = .ok (v,bv))
    (cd : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone d = .ok (d,bd))
    (cau : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone au = .ok (au,bau))
    (ctk : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone tk = .ok (tk,btk)) :
    ∃ release, vault.exact_withdrawal_transfer_account_infos_v1 S =
      .ok (.Ok (Array.make 5#usize [v,m,d,au,tk]),release) := by
  unfold vault.exact_withdrawal_transfer_account_infos_v1
  rw [five]
  simp [Slice.index_usize,Array.index_usize,Array.make_val,hS,cm,cv,cd,cau,ctk,lift,bind_tc_eq]

/-- Signed settlement on a five-account token slice `T`, found in `accounts` from `start`. -/
theorem settle_core32 (fixed : Fixed10) (pool token : solana_pubkey.Pubkey)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (accounts T : Slice solana_account_info.AccountInfo)
    (masterAcc m v d au tk : solana_account_info.AccountInfo) (hS : T.val = [m,v,d,au,tk]) (start e : Usize)
    (hend : Usize.wrapping_add start 5#usize = e)
    (hslice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      accounts {start := start, «end» := e} = .ok T)
    (five : vault.exact_five_withdrawal_accounts T = .ok (.Ok (Array.make 5#usize [m,v,d,au,tk]),fun _ => ()))
    (bm bv bd bau btk : solana_account_info.AccountInfo → Unit)
    (cm : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone m = .ok (m,bm))
    (cv : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone v = .ok (v,bv))
    (cd : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone d = .ok (d,bd))
    (cau : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone au = .ok (au,bau))
    (ctk : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone tk = .ok (tk,btk))
    (tokenKey : tk.key = token) (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (base : account_write.AccountCopyV1) (masterB mintB authB dstB : Array U8 32#usize)
    (masterBytes : solana_pubkey.Pubkey.to_bytes masterAcc.key = .ok masterB)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mintB = .ok m.key)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authB = .ok au.key)
    (destinationCtor : solana_pubkey.Pubkey.new_from_array dstB = .ok d.key)
    (vb va : U64) (vn dn : U8) (bump : U8) (vpost dpost : account_write.AccountCopyV1)
    (hv : core.num.U64.from_le_bytes (AmountArray10 vn) = va)
    (hd : core.num.U64.from_le_bytes (AmountArray10 dn) = 1#u64)
    (vbytes : vpost.copied_data.deref = (TokenImage10 base token (Head14 mintB authB) vn).copied_data.deref)
    (dbytes : dpost.copied_data.deref = (TokenImage10 base token (Head14 mintB dstB) dn).copied_data.deref)
    (sdk : account_write.invoke_signed_copy_two_v1 (Plan32 token v.key m.key d.key au.key vb va bump).instruction
      (Array.to_slice (Array.make 5#usize [v,m,d,au,tk]))
      (Array.to_slice (Array.make 1#usize [Array.to_slice (Array.make 3#usize
        [vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice masterB,Array.to_slice (Array.make 1#usize [bump])])]))
      0#usize 2#usize = .ok (.Ok (vpost,dpost))) :
    pair_forest.settle_terminal_withdrawal_v1 solana runtime accounts masterAcc start
      (some (.Spl (Plan32 token v.key m.key d.key au.key vb va bump))) = .ok (.Ok (),runtime) := by
  obtain ⟨release,infos⟩ := infos32 fixed T m v d au tk hS five bm bv bd bau btk cm cv cd cau ctk
  have delta := delta32 fixed token T m v d au tk five tokenKey tokenId base mintB authB dstB
    mintCtor authorityCtor destinationCtor vb va vn dn bump hv hd
  rw [← vbytes,← dbytes] at delta
  have asref := fixed.2.2.2.2.2.2.2.2.1 _ _ masterBytes
  simp only [pair_forest.settle_terminal_withdrawal_v1,hend,lift,bind_ok,hslice,infos,asref,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1]
  simp only [Plan32] at sdk delta ⊢
  simp only [uncurry_apply_pair,sdk,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,delta]

/-- The withdrawal Token CPI's finite observations: the five clones and the one signed copy. -/
def ObsSignedW32 (token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (master : Array U8 32#usize) (bump : U8) (v d : account_write.AccountCopyV1)
    (back : Fin 19 → solana_account_info.AccountInfo → Unit) : Prop :=
  (∀ i ∈ ([12,11,13,14,15] : List (Fin 19)),
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a i) = .ok (a i,back i)) ∧
  account_write.invoke_signed_copy_two_v1 (WPlan32 token a bump).instruction (Settlement18 (V19 a))
    (SignedSeeds18 master bump) 0#usize 2#usize = .ok (.Ok (v,d))

/-- The fee Token CPI's finite observations: the five clones (mint, vault, payout, authority, program)
and the one signed copy. -/
def ObsSignedF32 (token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (master : Array U8 32#usize) (bump : U8) (v d : account_write.AccountCopyV1)
    (back : Fin 19 → solana_account_info.AccountInfo → Unit) : Prop :=
  (∀ i ∈ ([11,12,16,14,15] : List (Fin 19)),
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a i) = .ok (a i,back i)) ∧
  account_write.invoke_signed_copy_two_v1 (FPlan32 token a bump).instruction (FeeSettlement19 a)
    (SignedSeeds18 master bump) 0#usize 2#usize = .ok (.Ok (v,d))

theorem settle_withdrawal32 (fixed : Fixed10) (token : solana_pubkey.Pubkey)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (a : Fin 19 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) (tokenKey : (a 15).key = token)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (base : account_write.AccountCopyV1) (masterB mintB authB dstB : Array U8 32#usize) (bump : U8)
    (back : Fin 19 → solana_account_info.AccountInfo → Unit) (v d : account_write.AccountCopyV1)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterB)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mintB = .ok (a 11).key)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authB = .ok (a 14).key)
    (destinationCtor : solana_pubkey.Pubkey.new_from_array dstB = .ok (a 13).key)
    (vbytes : v.copied_data.deref = (TokenImage10 base token (Head14 mintB authB) 1#u8).copied_data.deref)
    (dbytes : d.copied_data.deref = (TokenImage10 base token (Head14 mintB dstB) 1#u8).copied_data.deref)
    (pool : solana_pubkey.Pubkey)
    (obs : ObsSignedW32 token a masterB bump v d back) :
    pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry19 a) (a 0) 11#usize
      (some (.Spl (WPlan32 token a bump))) = .ok (.Ok (),runtime) := by
  obtain ⟨clones,sdk⟩ := obs
  have end16 : Usize.wrapping_add 11#usize 5#usize = 16#usize := usize_add_eq _ _ _ (by decide)
  have ss : Settlement18 (V19 a) = Array.to_slice (Array.make 5#usize [a 12,a 11,a 13,a 14,a 15]) := by
    apply Slice.ext; rfl
  have signed : SignedSeeds18 masterB bump = Array.to_slice (Array.make 1#usize [Array.to_slice (Array.make 3#usize
      [vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice masterB,Array.to_slice (Array.make 1#usize [bump])])]) := by
    apply Slice.ext; rfl
  rw [ss,signed] at sdk
  exact settle_core32 fixed pool token runtime (Entry19 a) (Token18 (V19 a)) (a 0) (a 11) (a 12) (a 13) (a 14) (a 15)
    (by simp [Token18,V19]) 11#usize 16#usize end16 (token_suffix19 a)
    (exact_five21 (V19 a) (unique_v19 a unique) fixed.1)
    (back 11) (back 12) (back 13) (back 14) (back 15)
    (clones 11 (by simp)) (clones 12 (by simp)) (clones 13 (by simp)) (clones 14 (by simp)) (clones 15 (by simp))
    tokenKey tokenId base masterB mintB authB dstB masterBytes mintCtor authorityCtor destinationCtor
    2#u64 1#u64 1#u8 1#u8 bump v d (by rfl) (by rfl) vbytes dbytes sdk

#print axioms settle_withdrawal32

theorem fee_slice32 (a : Fin 19 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Fee19 a) {start := 0#usize, «end» := 5#usize} = .ok (Fee19 a) := by
  simp [Fee19,Array.to_slice,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    List.slice,Slice.drop]

theorem settle_fee32 (fixed : Fixed10) (token : solana_pubkey.Pubkey)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (a : Fin 19 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) (tokenKey : (a 15).key = token)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (base : account_write.AccountCopyV1) (masterB mintB authB payoutB : Array U8 32#usize) (bump : U8)
    (back : Fin 19 → solana_account_info.AccountInfo → Unit) (v d : account_write.AccountCopyV1)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterB)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mintB = .ok (a 11).key)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authB = .ok (a 14).key)
    (payoutCtor : solana_pubkey.Pubkey.new_from_array payoutB = .ok (a 16).key)
    (vbytes : v.copied_data.deref = (TokenImage10 base token (Head14 mintB authB) 0#u8).copied_data.deref)
    (dbytes : d.copied_data.deref = (TokenImage10 base token (Head14 mintB payoutB) 1#u8).copied_data.deref)
    (pool : solana_pubkey.Pubkey)
    (obs : ObsSignedF32 token a masterB bump v d back) :
    pair_forest.settle_terminal_fee_v1 solana runtime (Entry19 a) (a 0) 11#usize true
      (.Spl (FPlan32 token a bump)) = .ok (.Ok (),runtime) := by
  obtain ⟨clones,sdk⟩ := obs
  have ss : FeeSettlement19 a = Array.to_slice (Array.make 5#usize [a 12,a 11,a 16,a 14,a 15]) := by
    apply Slice.ext; rfl
  have signed : SignedSeeds18 masterB bump = Array.to_slice (Array.make 1#usize [Array.to_slice (Array.make 3#usize
      [vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice masterB,Array.to_slice (Array.make 1#usize [bump])])]) := by
    apply Slice.ext; rfl
  rw [ss,signed] at sdk
  have hcore := settle_core32 fixed pool token runtime (Fee19 a) (Fee19 a) (a 0) (a 11) (a 12) (a 16) (a 14) (a 15)
    (by simp [Fee19,Array.to_slice]) 0#usize 5#usize (usize_add_eq _ _ _ (by decide)) (fee_slice32 a)
    (exact_five_fee27 a unique fixed.1)
    (back 11) (back 12) (back 16) (back 14) (back 15)
    (clones 11 (by simp)) (clones 12 (by simp)) (clones 16 (by simp)) (clones 14 (by simp)) (clones 15 (by simp))
    tokenKey tokenId base masterB mintB authB payoutB masterBytes mintCtor authorityCtor payoutCtor
    1#u64 0#u64 0#u8 1#u8 bump v d (by rfl) (by rfl) vbytes dbytes sdk
  have b1 : core.convert.num.FromUsizeBool.from true = 1#usize := by rfl
  have w1 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize := usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (11#usize) (4#usize) = 15#usize := usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (11#usize) (2#usize) = 13#usize := usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (11#usize) (3#usize) = 14#usize := usize_add_eq _ _ _ (by decide)
  have v15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have v13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize := usize_add_eq _ _ _ (by decide)
  have v14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize := usize_add_eq _ _ _ (by decide)
  have e11 : Slice.index_usize (Entry19 a) 11#usize = .ok (a 11) := by simp [Entry19,Slice.index_usize]
  have e12 : Slice.index_usize (Entry19 a) 12#usize = .ok (a 12) := by simp [Entry19,Slice.index_usize]
  have e14 : Slice.index_usize (Entry19 a) 14#usize = .ok (a 14) := by simp [Entry19,Slice.index_usize]
  have e15 : Slice.index_usize (Entry19 a) 15#usize = .ok (a 15) := by simp [Entry19,Slice.index_usize]
  have e16 : Slice.index_usize (Entry19 a) 16#usize = .ok (a 16) := by simp [Entry19,Slice.index_usize]
  have c11 := clones 11 (by simp)
  have c12 := clones 12 (by simp)
  have c16 := clones 16 (by simp)
  have c14 := clones 14 (by simp)
  have c15 := clones 15 (by simp)
  unfold pair_forest.settle_terminal_fee_v1 pair_forest.terminal_fee_account_indices_v1
  simp only [Aeneas.Std.lift, bind_ok, b1, w1, w4, w2, w3, v15, v13, v14]
  obtain ⟨i0,i1,i2,i3,i4⟩ := AspisRefine.State.MarkerFold33.FeeV3.idx5 (11#usize) (12#usize) (16#usize)
    (14#usize) (15#usize)
  rw [i0,i1,i2,i3,i4]
  simp only [Fee19] at hcore
  simp [e11,e12,e14,e15,e16,c11,c12,c16,c14,c15,FPlan32,hcore]

#print axioms fee_slice32
#print axioms settle_fee32

#print axioms delta32
#print axioms infos32
#print axioms settle_core32
end AspisRefine.Fee32
end
