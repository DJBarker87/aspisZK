import AspisV2Prefix37
import AspisWithdrawObsConsistent21

/-! Round 37, item 2. The finite consistency tables for the V2 withdrawal observation set.

`ObsTailConsistentV2_37` replaces `ObsTailConsistent21`: the `create_program_address` table has ten entries (the six
pool-program derivations of the prefix, the V2 registry and V2 entry derivations on the registry program, and the two
programdata derivations on the upgradeable loader) and the `find_program_address` table has the one vault-authority
entry (the V2 branch derives the registry and entry addresses with stored bumps and observes no `find`). The two
`Option.as_ref` observations of the V2 authentication and the upgradeable-loader id are added as singleton tables.
`ObsConsistentV2_37` extends the key/byte tables with the registry key, the upgradeable loader key and the two
programdata keys.

No key-distinctness hypothesis is used. Entries 0 to 7 have pairwise distinct seed lists (distinct first seed constant
or distinct length), and the two programdata seed lists have length 2, which no other list has. The two programdata
entries can coincide only when the registry program bytes equal the verifier program bytes and the two stored bumps
agree; the table theorem then asks that the two programdata addresses agree (`hpd`), which is the determinism of the
derivation (same seeds and program, same output), not a deployment fact. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix37
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix35 AspisRefine.BorrowFix36
attribute [local instance] Classical.propDecidable

def V2CreateSeeds37 (inputs : pair_forest.TerminalInputsV1) (bytes : Fin 18 → Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release registryBytes : Array U8 32#usize)
    (rb eb rpb epb : U8) (i : Fin 10) : Slice (Slice U8) :=
  if h : i.val < 6 then PrefixCreateSeeds21 inputs bytes hints ⟨i.val,h⟩
  else if i = 6 then Array.to_slice (Array.make 3#usize [AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_V2_SEED,
    Array.to_slice (bytes 0),Array.to_slice (Array.make 1#usize [rb])])
  else if i = 7 then Array.to_slice (Array.make 5#usize [AspisX2.registry.POOL_V1_VERIFIER_ENTRY_V2_SEED,
    Array.to_slice (bytes 0),Array.to_slice profile,Array.to_slice release,Array.to_slice (Array.make 1#usize [eb])])
  else if i = 8 then Array.to_slice (Array.make 2#usize [Array.to_slice registryBytes,Array.to_slice (Array.make 1#usize [rpb])])
  else Array.to_slice (Array.make 2#usize [Array.to_slice (bytes 9),Array.to_slice (Array.make 1#usize [epb])])

def V2CreateProgram37 (pool registryKey upgradeable : solana_pubkey.Pubkey) (i : Fin 10) : solana_pubkey.Pubkey :=
  if i.val < 6 then pool else if i.val < 8 then registryKey else upgradeable

def V2CreateRole37 (i : Fin 10) : Fin 17 :=
  if h : i.val < 6 then PrefixCreateRole21 ⟨i.val,h⟩ else if i = 6 then 7 else 8

def V2CreateOut37 (a : Fin 17 → solana_account_info.AccountInfo) (kR kE : solana_pubkey.Pubkey) (i : Fin 10) :
    Result (core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError) :=
  if i.val < 8 then Result.ok (core.result.Result.Ok (a (V2CreateRole37 i)).key)
  else if i = 8 then Result.ok (core.result.Result.Ok kR) else Result.ok (core.result.Result.Ok kE)

/-- Two programdata seed lists are equal only when their programs and bumps are. -/
theorem pd_seeds_equal37 (x y : Array U8 32#usize) (b c : U8)
    (h : Array.to_slice (Array.make 2#usize [Array.to_slice x,Array.to_slice (Array.make 1#usize [b])]) =
      Array.to_slice (Array.make 2#usize [Array.to_slice y,Array.to_slice (Array.make 1#usize [c])])) :
    x = y ∧ b = c := by
  rw [Slice.eq_iff] at h
  simp only [Array.to_slice,Array.make_val,Slice.from_val,List.cons.injEq,and_true] at h
  obtain ⟨h1,h2⟩ := h
  rw [Slice.eq_iff] at h1 h2
  simp only [Slice.from_val,List.cons.injEq,and_true] at h1 h2
  exact ⟨(Array.eq_iff _ _).mpr h1,h2⟩

/-- Seed lists are pairwise distinct except possibly the two programdata lists. -/
theorem v2_create_seeds37 (inputs : pair_forest.TerminalInputsV1) (bytes : Fin 18 → Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release registryBytes : Array U8 32#usize)
    (rb eb rpb epb : U8) (i j : Fin 10)
    (equal : V2CreateSeeds37 inputs bytes hints profile release registryBytes rb eb rpb epb i =
      V2CreateSeeds37 inputs bytes hints profile release registryBytes rb eb rpb epb j) :
    i = j ∨ (i = 8 ∧ j = 9) ∨ (i = 9 ∧ j = 8) := by
  have shape := congrArg (fun s : Slice (Slice U8) => (s.val.length,s.val.head?.map (fun t => t.val))) equal
  fin_cases i <;> fin_cases j
  all_goals first | (left; rfl) | (right; left; exact ⟨rfl,rfl⟩) | (right; right; exact ⟨rfl,rfl⟩) |
    (exfalso; simp [V2CreateSeeds37,PrefixCreateSeeds21,LayoutCreateSeeds20,LoadCreateSeeds19,
      MasterSeeds12,CheckpointSeeds19,LaneSeeds13,PageSeeds20,VaultSeeds18,AuthoritySeeds18,
      pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
      pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
      vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,vault.POOL_V1_VAULT_AUTHORITY_SEED,
      AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_V2_SEED,AspisX2.registry.POOL_V1_VERIFIER_ENTRY_V2_SEED,
      Array.to_slice,Array.make_val] at shape)

def ExtendedKeyV2_37 (pool registryKey upgradeable kR kE : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (i : Fin 22) : solana_pubkey.Pubkey :=
  if h : i.val < 18 then Key19 pool a ⟨i.val,h⟩
  else if i.val = 18 then registryKey else if i.val = 19 then upgradeable else if i.val = 20 then kR else kE

def ExtendedBytesV2_37 (bytes : Fin 18 → Array U8 32#usize) (registryBytes loaderBytes pdR pdE : Array U8 32#usize)
    (i : Fin 22) : Array U8 32#usize :=
  if h : i.val < 18 then bytes ⟨i.val,h⟩
  else if i.val = 18 then registryBytes else if i.val = 19 then loaderBytes else if i.val = 20 then pdR else pdE

def ObsTailConsistentV2_37 (pool registryKey upgradeable kR kE : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release registryBytes : Array U8 32#usize)
    (rb eb rpb epb : U8)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (markerImage : Array U8 208#usize)
    (registryValue : aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2)
    (entryValue : aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2) : Prop :=
  Functional13 (Assignments14 FullReadSites21 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 FullReadSites21 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 FullReadSites21 (fun i => (a i).data) images) ∧
  (∀ i, Cells18 a images (a i).data = images i) ∧
  Functional13 (Assignments14 FullCloneSites21 a (fun i => Result.ok (a i,back i))) ∧
  (∀ i ∈ FullCloneSites21, (a i,back i).1 = a i) ∧
  Functional13 (Assignments14 (List.finRange 10)
    (fun i => (V2CreateSeeds37 inputs bytes hints profile release registryBytes rb eb rpb epb i,
      V2CreateProgram37 pool registryKey upgradeable i))
    (V2CreateOut37 a kR kE)) ∧
  Functional13 [((VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0),pool),
    Result.ok ((a 14).key,hints.vault_authority))] ∧
  (V2CreateSeeds37 inputs bytes hints profile release registryBytes rb eb rpb epb 5).val =
    (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0)).val ++
      [Array.to_slice (Array.make 1#usize [hints.vault_authority])] ∧
  V2CreateRole37 5 = 14 ∧
  Functional13 [(((Plan21 token a hints.vault_authority).instruction,Settlement18 a,
      SignedSeeds18 (bytes 0) hints.vault_authority,0#usize,2#usize),
    Result.ok (core.result.Result.Ok (v,d) : core.result.Result
      (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError))] ∧
  Functional13 [((VerifierInstruction18 a dispatch,VerifierInfos18 a),
    Result.ok (core.result.Result.Ok (some ((a 9).key,(⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8))) :
      core.result.Result (Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)) solana_program_error.ProgramError))] ∧
  Functional13 (Assignments14 (List.finRange 4)
    (fun i : Fin 4 => if i = 0 then (a 2,0#usize,768#usize,Array.to_slice verified.next_lane_image)
      else if i = 1 then (a 3,128#usize,160#usize,Array.to_slice (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root))
      else if i = 2 then (a 3,56#usize,58#usize,Array.to_slice (core.num.U16.to_le_bytes (U16.wrapping_add 2#u16 1#u16)))
      else (a 4,0#usize,208#usize,Array.to_slice markerImage))
    (fun _ => Result.ok (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (Slice.len (images i)))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (decide ((images i).val = [])))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (lamports (a i).lamports))) ∧
  Functional13 [(Array.to_slice verified.result_bytes,Result.ok ())] ∧
  Functional13 [((),Result.ok 1#usize)] ∧ Functional13 [((),Result.ok 1#usize)] ∧
  Functional13 [(((some 2#u64 : Option U64),some verified.authenticated.value.verified_afterstate.next_pair_index),Result.ok true),
    (((some 2#u64 : Option U64),some verified.authenticated.value.verified_afterstate.next_pair_index),Result.ok true)] ∧
  Functional13 [((some registryValue : Option aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2),
    (Result.ok (some registryValue) : Result (Option aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2)))] ∧
  Functional13 [((some entryValue : Option aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2),
    (Result.ok (some entryValue) : Result (Option aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2)))] ∧
  Functional13 [((),(Result.ok upgradeable : Result solana_pubkey.Pubkey))]

theorem tail_consistent_v2_37 (fixed : Fixed10) (pool registryKey upgradeable kR kE : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release registryBytes pdR pdE : Array U8 32#usize)
    (rb eb rpb epb : U8)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (markerImage : Array U8 208#usize)
    (registryValue : aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2)
    (entryValue : aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (kRBytes : solana_pubkey.Pubkey.to_bytes kR = .ok pdR) (kEBytes : solana_pubkey.Pubkey.to_bytes kE = .ok pdE)
    (hpd : registryBytes = bytes 9 → pdR = pdE) :
    ObsTailConsistentV2_37 pool registryKey upgradeable kR kE a bytes images inputs hints profile release registryBytes
      rb eb rpb epb g r back lamports dispatch verified v d token markerImage registryValue entryValue := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  refine ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,cells_at18 a images handles,
    assignments_functional14 _ _ _ infos,fun _ _ => rfl,
    assignments_of_implication14 _ _ _ ?_,functional_singleton14 _ _,?_,?_,
    functional_singleton14 _ _,functional_singleton14 _ _,
    assignments_of_implication14 _ _ _ (fun _ _ _ => rfl),
    assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,?_,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _⟩
  · intro i j equal
    have seeds := congrArg Prod.fst equal
    rcases v2_create_seeds37 inputs bytes hints profile release registryBytes rb eb rpb epb i j seeds with same | ⟨hi,hj⟩ | ⟨hi,hj⟩
    · rw [same]
    · subst hi; subst hj
      have pair := pd_seeds_equal37 registryBytes (bytes 9) rpb epb seeds
      have bytesEq := hpd pair.1
      have keys : kR = kE := key_bytes_injective14 fixed.2.1 _ _ pdR kRBytes (by rw [bytesEq]; exact kEBytes)
      simp [V2CreateOut37,keys]
    · subst hi; subst hj
      have pair := pd_seeds_equal37 registryBytes (bytes 9) rpb epb seeds.symm
      have bytesEq := hpd pair.1
      have keys : kR = kE := key_bytes_injective14 fixed.2.1 _ _ pdR kRBytes (by rw [bytesEq]; exact kEBytes)
      simp [V2CreateOut37,keys]
  · simp [V2CreateSeeds37,PrefixCreateSeeds21,AuthoritySeeds18,VaultSeeds14,Array.to_slice,Array.make_val]
  · simp [V2CreateRole37,PrefixCreateRole21]
  · intro x y hx hy _
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hx hy
    subst x; subst y; rfl

#print axioms pd_seeds_equal37
#print axioms v2_create_seeds37
#print axioms tail_consistent_v2_37
end AspisRefine.BorrowFix37
end
