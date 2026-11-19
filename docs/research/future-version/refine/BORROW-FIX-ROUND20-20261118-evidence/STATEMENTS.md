# Round 20 full statements and source locations

All definitions, binders and proof bodies are reproduced below. Each code line is identified by its source line number in the declaration index. These are local source helpers and a relative load-and-layout witness. No whole-handler satisfier or withdrawal Layer 1 refinement is claimed.

## docs/research/future-version/lean/refine/AspisWithdrawAccountMetadata20.lean

Source SHA256: `4f6fdd8495243a4835d28d1096f6e6a98d4e4c96fec60efabce4aef1fa09044a`.

- 15: `Accounts20`
- 34: `load_local20`
- 50: `corrected_load20`
- 57: `payer_native_owner20`
- 70: `native_loader_unsupported20`
- 82: `shared_loader_no_joint20`

```lean
import AspisWithdrawLoadFields20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Corrected metadata: the System executable has its native-loader owner;
the payer is System-owned. All keys, data and lamport handles are retained. -/
def Accounts20 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (i : Fin 17) : solana_account_info.AccountInfo :=
  if i = 6 then { Accounts19 pool token loader system raw i with owner := nativeLoader }
  else if i = 5 then { Accounts19 pool token loader system raw i with owner := system }
  else Accounts19 pool token loader system raw i

@[simp] theorem corrected_key20 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (i : Fin 17) :
    (Accounts20 pool token loader system nativeLoader raw i).key = (raw i).key := by
  unfold Accounts20
  split <;> first | rfl | (split <;> rfl)

@[simp] theorem corrected_data20 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (i : Fin 17) :
    (Accounts20 pool token loader system nativeLoader raw i).data = (raw i).data := by
  unfold Accounts20
  split <;> first | rfl | (split <;> rfl)

/-- The actual load observes only accounts zero, one and two. -/
theorem load_local20 (pool : solana_pubkey.Pubkey)
    (a b : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8)
    (zero : a 0 = b 0) (one : a 1 = b 1) (two : a 2 = b 2) :
    pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire =
      pair_forest.load_terminal_inputs_v1 pool (Entry18 b) wire := by
  have index (x : Fin 17 → solana_account_info.AccountInfo) :
      Slice.index_usize (Entry18 x) 0#usize = .ok (x 0) ∧
      Slice.index_usize (Entry18 x) 1#usize = .ok (x 1) ∧
      Slice.index_usize (Entry18 x) 2#usize = .ok (x 2) := by simp [Entry18,Slice.index_usize]
  have width (x : Fin 17 → solana_account_info.AccountInfo) : Slice.len (Entry18 x) = 17#usize := by
    apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  have nonempty (x : Fin 17 → solana_account_info.AccountInfo) : core.slice.Slice.is_empty (Entry18 x) = .ok false := by
    simp [core.slice.Slice.is_empty,Entry18,Slice.len]
  simp only [pair_forest.load_terminal_inputs_v1,(index a).1,(index a).2.1,(index a).2.2,
    (index b).1,(index b).2.1,(index b).2.2,width a,width b,nonempty a,nonempty b,zero,one,two]

theorem corrected_load20 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8) :
    pair_forest.load_terminal_inputs_v1 pool (Entry18 (Accounts20 pool token loader system nativeLoader raw)) wire =
      pair_forest.load_terminal_inputs_v1 pool (Entry18 (Accounts19 pool token loader system raw)) wire := by
  apply load_local20 <;> simp [Accounts20]

/-- The payer/System precheck forces the System account's native-loader owner. -/
theorem payer_native_owner20 (row : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (payer system : solana_account_info.AccountInfo) (nativeLoader : solana_pubkey.Pubkey)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (success : processor.require_payer_and_system_program payer system = .ok (.Ok ())) :
    system.owner = nativeLoader := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  unfold processor.require_payer_and_system_program at success
  simp only [nativeId,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,row,
    bind_ok,decide_eq_true_eq,decide_eq_false_iff_not] at success
  accepted_steps success
  all_goals first | assumption | simp_all [core.convert.IntoFrom.into]

/-- Native loader is not one of the three accepted BPF loaders. -/
theorem native_loader_unsupported20 (row : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (nativeLoader bpf upgradeable v4 : solana_pubkey.Pubkey)
    (bpfId : solana_sdk_ids.bpf_loader.id = .ok bpf)
    (upgradeId : solana_sdk_ids.bpf_loader_upgradeable.id = .ok upgradeable)
    (v4Id : solana_sdk_ids.loader_v4.id = .ok v4)
    (different : nativeLoader ≠ bpf ∧ nativeLoader ≠ upgradeable ∧ nativeLoader ≠ v4) :
    processor.supported_program_loader nativeLoader = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  simp [processor.supported_program_loader,bpfId,upgradeId,v4Id,row,different.1,different.2.1,different.2.2]

/-- The old tuple's one shared loader cannot pass both real loader checks.
This rejects that metadata choice; it does not reject all withdrawal tuples. -/
theorem shared_loader_no_joint20 (fixed : Fixed10)
    (pool token loader system nativeLoader bpf upgradeable v4 : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (bpfId : solana_sdk_ids.bpf_loader.id = .ok bpf)
    (upgradeId : solana_sdk_ids.bpf_loader_upgradeable.id = .ok upgradeable)
    (v4Id : solana_sdk_ids.loader_v4.id = .ok v4)
    (different : nativeLoader ≠ bpf ∧ nativeLoader ≠ upgradeable ∧ nativeLoader ≠ v4) :
    ¬(processor.require_payer_and_system_program (Accounts19 pool token loader system raw 5)
          (Accounts19 pool token loader system raw 6) = .ok (.Ok ()) ∧
      processor.require_token_program_account (Accounts19 pool token loader system raw 15) = .ok (.Ok ())) := by
  rintro ⟨payerOk,tokenOk⟩
  have owner := payer_native_owner20 fixed.1 _ _ nativeLoader nativeId payerOk
  change loader = nativeLoader at owner
  have unsupported := native_loader_unsupported20 fixed.1 _ _ _ _ bpfId upgradeId v4Id different
  unfold processor.require_token_program_account at tokenOk
  accepted_steps tokenOk
  all_goals
    have accepted : processor.supported_program_loader loader = .ok true := by assumption
    rw [owner,unsupported] at accepted
    have bad := Result.ok_injective accepted
    cases bad

#print axioms corrected_key20
#print axioms corrected_data20
#print axioms load_local20
#print axioms corrected_load20
#print axioms payer_native_owner20
#print axioms native_loader_unsupported20
#print axioms shared_loader_no_joint20
end AspisRefine.BorrowFix20
end
```

## docs/research/future-version/lean/refine/AspisWithdrawCanonical20.lean

Source SHA256: `4d04e80feaff0fff4d9bea14886800643108fa95c2d80a7502f1445da2fe7064`.

- 13: `word_decode_canonical20`
- 27: `digest_decode_canonical20`

```lean
import AspisWithdrawNextBoundary19
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

theorem word_decode_canonical20 (bytes : Array U8 4#usize) (x : U32)
    (success : aspis_core.field.M31.from_le_bytes bytes = .ok (some x)) :
    x.val < 2147483647 := by
  unfold aspis_core.field.M31.from_le_bytes at success
  simp only [lift,bind_ok] at success
  split at success
  next h => simp at success
  next h =>
    have same : core.num.U32.from_le_bytes bytes = x := by simpa using success
    subst x
    simp only [ge_iff_le,UScalar.le_equiv,aspis_core.field.P,UScalar.ofNatCore_val_eq] at h
    omega

/-- Successful plain digest parsing forces canonical output words. -/
theorem digest_decode_canonical20 (bytes : Array U8 32#usize) (digest : Digest12)
    (success : aspis_statement.atomic_statement.decode_digest_canonical bytes = .ok (.Ok digest)) :
    CanonicalWords11 digest := by
  unfold aspis_statement.atomic_statement.decode_digest_canonical at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
  all_goals
    intro x member
    simp only [Array.make_val,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply word_decode_canonical20; assumption

#print axioms word_decode_canonical20
#print axioms digest_decode_canonical20
end AspisRefine.BorrowFix20
end
```

## docs/research/future-version/lean/refine/AspisWithdrawLayout20.lean

Source SHA256: `7b306656b344044049bdb7c8b80ecf8ab288b3e2b62d08969699ee06f2fbd09e`.

- 14: `ObsThen20`
- 18: `layout_from_page20`

```lean
import AspisWithdrawUnique20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- The only additional primitive core observation reached by this layout. -/
def ObsThen20 : Prop := core.bool.Bool.then_some true (16#usize) = .ok (some (16#usize))

/-- Assemble the emitted SamePage layout from its validated current page.
The precursor page equation is discharged by page_boundary20 at the join. -/
theorem layout_from_page20 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (lane : Lane12)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (header : history.RootPageHeaderV1)
    (unique : Function.Injective (fun i => (a i).key))
    (indexOne : lane.tree.next_leaf_index = 1#u64) (nextZero : hints.next_page = 0#u8)
    (thenSome : ObsThen20)
    (page : pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some hints.current_page) =
      .ok (.Ok header)) :
    pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) lane true hints =
      .ok (.Ok (Layout18 header)) := by
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at3 : Slice.index_usize (Entry18 a) 3#usize = .ok (a 3) := by simp [Entry18,Slice.index_usize]
  have width : Slice.len (Entry18 a) = 17#usize := by apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  have oneTwo : U64.wrapping_add (1#u64) (1#u64) = 2#u64 := by decide
  have w4_1 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4_2 : Usize.wrapping_add (4#usize) (2#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4_3 : Usize.wrapping_add (4#usize) (3#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4_5 : Usize.wrapping_add (4#usize) (5#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4_6 : Usize.wrapping_add (4#usize) (6#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4_7 : Usize.wrapping_add (4#usize) (7#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16_1 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have checked : Usize.checked_add (11#usize) (5#usize) = some (16#usize) :=
    checked_add_small2 _ _ _ (by decide)
  have uniqueOk := unique_seventeen20 a unique fixed.1 fixed.2.1
  have exactCount : pair_forest.require_exact_account_count (Entry18 a) (17#usize) = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,width]
  change core.bool.Bool.then_some true (16#usize) = .ok (some (16#usize)) at thenSome
  unfold pair_forest.plan_pair_forest_spend_layout_v1
  simp only [pair_capacity_value3,indexOne,width,at2,at3,oneTwo,locations_one_two19.1,locations_one_two19.2,
    lift,bind_ok]
  norm_num only [ge_iff_le,UScalar.le_equiv,UScalar.ofNatCore_val_eq,Nat.reduceLT,ite_false,ite_true]
  simp [page,nextZero,w4_1,w4_2,w4_3,w4_5,w4_6,w4_7,w16_1,checked,thenSome,
    core.option.Option.is_some,core.convert.num.FromUsizeBool.from,
    exactCount,uniqueOk,Layout18,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms layout_from_page20
end AspisRefine.BorrowFix20
end
```

## docs/research/future-version/lean/refine/AspisWithdrawLayoutConsistency20.lean

Source SHA256: `a8e39fd152b21673b7e613425a74e601cb3a71c850a85f4d62a55838731301b0`.

- 13: `ZeroKeyBytes20`
- 15: `LayoutReadSites20`
- 17: `LayoutCreateSeeds20`
- 21: `layout_create_injective20`
- 35: `ObsLayoutConsistent20`
- 58: `layout_observations_consistent20`

```lean
import AspisWithdrawLayout20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def ZeroKeyBytes20 : Array U8 32#usize := Array.repeat 32#usize (0#u8)

def LayoutReadSites20 : List (Fin 17) := [0,1,2,2,3]

def LayoutCreateSeeds20 (inputs : pair_forest.TerminalInputsV1)
    (laneBytes : Array U8 32#usize) (bump : U8) (i : Fin 4) : Slice (Slice U8) :=
  if h : i.val < 3 then LoadCreateSeeds19 inputs ⟨i.val,h⟩ else PageSeeds20 laneBytes bump

theorem layout_create_injective20 (inputs : pair_forest.TerminalInputsV1)
    (laneBytes : Array U8 32#usize) (bump : U8) :
    Function.Injective (LayoutCreateSeeds20 inputs laneBytes bump) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [LayoutCreateSeeds20,LoadCreateSeeds19,MasterSeeds12,CheckpointSeeds19,
    LaneSeeds13,PageSeeds20,pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
    pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,Array.to_slice,Array.make_val] at heads

/-- Finite check for the load-plus-layout observation set, before Obs.
It checks inverse key constructors, zero-key construction, carried cells,
all four CREATE families and the one then_some site. -/
def ObsLayoutConsistent20 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (bytes : Fin 18 → Array U8 32#usize) (zero : solana_pubkey.Pubkey)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (bump : U8) (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  Functional13 (Assignments14 LayoutReadSites20 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 LayoutReadSites20 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 LayoutReadSites20 (fun i => (a i).data) images) ∧
  (∀ i, Cells18 a images (a i).data = images i) ∧
  Functional13 (Assignments14 [0,0,0,1,17,2] (Key19 pool a) (fun i => Result.ok (bytes i))) ∧
  Functional13 (Assignments14 [2] bytes (fun i => Result.ok (Key19 pool a i)) ++
    [(ZeroKeyBytes20,Result.ok zero)]) ∧
  Functional13 (Assignments14 [0,0,2] (Key19 pool a) (fun i => Result.ok (Array.to_slice (bytes i)))) ∧
  (∀ i j, bytes i = bytes j → Key19 pool a i = Key19 pool a j) ∧
  (∀ i, bytes i = ZeroKeyBytes20 → Key19 pool a i = zero) ∧
  Functional13 (Assignments14 [0,1,2,2,3]
    (fun i => (LayoutCreateSeeds20 inputs (bytes 2) bump i,pool))
    (fun i => Result.ok (core.result.Result.Ok ((a ⟨i.val,by omega⟩).key) :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  Functional13 [((true,16#usize),Result.ok (some (16#usize)))] ∧
  inputs.master.identity.pool = bytes 0 ∧ inputs.master.identity.asset_mint = bytes 11 ∧
  inputs.checkpoint.master = bytes 0 ∧ inputs.lane.master = bytes 0

theorem layout_observations_consistent20
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (bytes : Fin 18 → Array U8 32#usize) (zero : solana_pubkey.Pubkey)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (bump : U8) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (row : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i))
    (zeroCtor : solana_pubkey.Pubkey.new_from_array (ZeroKeyBytes20) = .ok zero)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (master : inputs.master.identity.pool = bytes 0) (mint : inputs.master.identity.asset_mint = bytes 11)
    (checkpoint : inputs.checkpoint.master = bytes 0) (lane : inputs.lane.master = bytes 0) :
    ObsLayoutConsistent20 pool a bytes zero images inputs bump g r := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  have byteSame : ∀ i j, Key19 pool a i = Key19 pool a j → bytes i = bytes j := by
    intro i j equal
    exact Result.ok_injective ((returned i).symm.trans (equal ▸ returned j))
  have keySame : ∀ i j, bytes i = bytes j → Key19 pool a i = Key19 pool a j := by
    intro i j equal
    exact key_bytes_injective14 row _ _ _ (returned i) (by rw [equal]; exact returned j)
  have zeroBytes := row.2 (ZeroKeyBytes20)
  obtain ⟨zero',zeroCtor',zeroReturned⟩ := zeroBytes
  have same := Result.ok_injective (zeroCtor'.symm.trans zeroCtor)
  subst zero'
  have zeroCompatible : ∀ i, bytes i = ZeroKeyBytes20 → Key19 pool a i = zero := by
    intro i equal
    exact key_bytes_injective14 row _ _ _ (returned i) (by rw [equal]; exact zeroReturned)
  refine ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,cells_at18 a images handles,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h)),?_,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h)),
    keySame,zeroCompatible,assignments_functional14 _ _ _ ?_,?_,master,mint,checkpoint,lane⟩
  · change Functional13 [(bytes 2,Result.ok (Key19 pool a 2)),
      (ZeroKeyBytes20,Result.ok zero)]
    rw [functional_pair13]
    exact fun equal => congrArg Result.ok (zeroCompatible 2 equal)
  · intro i j equal
    exact layout_create_injective20 inputs (bytes 2) bump (congrArg Prod.fst equal)
  · intro x y hx hy _
    simp only [List.mem_singleton] at hx hy
    subst x; subst y; rfl

#print axioms layout_create_injective20
#print axioms layout_observations_consistent20
end AspisRefine.BorrowFix20
end
```

## docs/research/future-version/lean/refine/AspisWithdrawLoadFields20.lean

Source SHA256: `03aaebc4b12c6b9e4c17bd762cf71aa7c8a5b32fece3415bf82c8f927cf5a6da`.

- 14: `load_fields20`
- 32: `split_wire20`

```lean
import AspisWithdrawLoadRoot20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Keep the request split and branch flags of the unchanged load result. -/
theorem load_fields20 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire request : Slice U8)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (inputs : pair_forest.TerminalInputsV1)
    (split : pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (request,hints)))
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs)) :
    inputs.hints = hints ∧
    (match inputs.request.public with
     | .Withdrawal _ => inputs.withdrawal = true
     | .PrivateTransfer _ => inputs.withdrawal = false) := by
  unfold pair_forest.load_terminal_inputs_v1 at success
  simp only [split,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    exact ⟨rfl,rfl⟩

/-- A wire built from this request image has this exact hint split. -/
theorem split_wire20 (target : HintSplitGoal18) (requestImage : Array U8 320#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (wire : Slice U8)
    (bytes : wire.val = requestImage.val ++
      [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account]) :
    pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (Array.to_slice requestImage,hints)) := by
  obtain ⟨wire',bytes',split⟩ := target requestImage hints
  have equal : wire = wire' := by apply Slice.ext; exact bytes.trans bytes'.symm
  exact equal ▸ split

#print axioms load_fields20
#print axioms split_wire20
end AspisRefine.BorrowFix20
end
```

## docs/research/future-version/lean/refine/AspisWithdrawLoadRoot20.lean

Source SHA256: `5ac16203cd495c79ca7f8d6c09d4f1b17f4e46bc374762cd4f1aee15c75ee38b`.

- 14: `invariant_root_canonical20`
- 27: `terminal_root_canonical20`
- 43: `load_root_canonical20`

```lean
import AspisWithdrawCanonical20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Every successful invariant lane decoder returns a canonical root. -/
theorem invariant_root_canonical20 (data : Slice U8) (master : solana_pubkey.Pubkey)
    (id bump : U8) (lane : Lane12)
    (success : pair_forest.decode_lane_bytes_from_program_invariant_v1 data master id bump = .ok (.Ok lane)) :
    CanonicalWords11 lane.tree.root := by
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    apply digest_decode_canonical20
    assumption

/-- The account decoder's success retains the canonical root check. -/
theorem terminal_root_canonical20 (pool master : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo) (id : U8) (lane : Lane12)
    (success : pair_forest.decode_terminal_lane_box_v1 pool master id info = .ok (.Ok lane)) :
    CanonicalWords11 lane.tree.root := by
  unfold pair_forest.decode_terminal_lane_box_v1 at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    cases same
    rename_i observed
    unfold pair_forest.decode_lane_account_from_program_invariant_v1 at observed
    accepted_steps observed
    all_goals apply invariant_root_canonical20; assumption

/-- Derive the root property from the accepted load without changing its
witness statement or assuming an additional source-helper success. -/
theorem load_root_canonical20 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8)
    (inputs : pair_forest.TerminalInputsV1)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs)) :
    CanonicalWords11 inputs.lane.tree.root := by
  unfold pair_forest.load_terminal_inputs_v1 at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    apply terminal_root_canonical20
    assumption

#print axioms invariant_root_canonical20
#print axioms terminal_root_canonical20
#print axioms load_root_canonical20
end AspisRefine.BorrowFix20
end
```

## docs/research/future-version/lean/refine/AspisWithdrawPage20.lean

Source SHA256: `0ca607e8880c312a5b927ef7964a131e859b8b1b3ce467e6e2f6e730cd666be3`.

- 13: `PageSeeds20`
- 18: `Page20`
- 21: `ObsPage20`
- 31: `page_boundary20`

```lean
import AspisWithdrawLoadRoot20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def PageSeeds20 (laneBytes : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    Array.to_slice laneBytes,Array.to_slice (core.num.U64.to_le_bytes (0#u64)),
    Array.to_slice (Array.make 1#usize [bump])])

def Page20 (laneBytes : Array U8 32#usize) (lane : Lane12) : Array U8 8256#usize :=
  PageImage13 laneBytes (digestEncoderBytes ZeroDigest11) (digestEncoderBytes lane.tree.root)

def ObsPage20 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (laneBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize) (bump : U8)
    (g : Guard14) (r : Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 3) = .ok (.Ok g,r) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice pageImage) ∧
  solana_pubkey.Pubkey.to_bytes (a 2).key = .ok laneBytes ∧
  solana_pubkey.Pubkey.create_program_address (PageSeeds20 laneBytes bump) pool = .ok (.Ok (a 3).key)

/-- The terminal page uses the existing symbolic page codec and the exact
stored-hint CREATE. The opaque observations are primitive SDK calls only. -/
theorem page_boundary20 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (lane : Lane12)
    (laneBytes : Array U8 32#usize) (bump : U8) (g : Guard14) (r : Release14)
    (owner : (a 3).owner = pool) (writable : (a 3).is_writable = true)
    (signer : (a 3).is_signer = false) (executable : (a 3).executable = false)
    (indexOne : lane.tree.next_leaf_index = 1#u64) (canonical : CanonicalWords11 lane.tree.root)
    (obs : ObsPage20 pool a laneBytes (Page20 laneBytes lane) bump g r) :
    pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some bump) =
      .ok (.Ok ⟨(a 2).key,0#u64,0#u64,2#u16⟩) := by
  obtain ⟨borrow,read,bytes,pda⟩ := obs
  have ctor := fixed.2.1.1 (a 2).key laneBytes bytes
  obtain ⟨decoded,retained⟩ := page_image_decodes3 fixed.2.2.2.2.1 fixed.2.2.2.2.2.2.2.1 fixed.1
    (a 2).key laneBytes ZeroDigest11 lane.tree.root _ _ zero_canonical11 canonical ctor
    (digest_encoder_returns _) (digest_encoder_returns _)
  have asRef := fixed.2.2.2.2.2.2.2.2.1 (a 2).key laneBytes bytes
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have combinator := fixed.2.2.2.2.2.1
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  simp only [PageSeeds20] at pda
  have address : history.require_root_page_address_with_bump pool (a 2).key (0#u64) bump (a 3) =
      .ok (.Ok ()) := by
    simp [history.require_root_page_address_with_bump,registry.stored_bump_address_matches,asRef,
      pda,combinator,
      registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
      registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
      eqRow,lift,bind_tc_eq]
  simp [pair_forest.validate_lane_current_page,indexOne,locations_one_two19.1,
    history.require_program_account,owner,writable,signer,executable,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,eqRow,
    address,borrow,read,Page20,decoded,retained,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,word_zip_self13,U16.size,U16.numBits,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms page_boundary20
end AspisRefine.BorrowFix20
end
```

## docs/research/future-version/lean/refine/AspisWithdrawPreparationFrontier20.lean

Source SHA256: `9006f77362261687ca160e71b45e34e0891fc939390764074b6d89b21c805125`.

- 15: `MarkerValue20`
- 22: `payer_corrected20`
- 37: `marker_zero20`
- 52: `preparation_requires_marker20`
- 80: `marker_plan_requires_address20`

```lean
import AspisWithdrawRelativeLayout20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def MarkerValue20 (masterBytes : Array U8 32#usize) (inputs : pair_forest.TerminalInputsV1)
    (pub : WithdrawalPublic18) : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1 :=
  ⟨.Withdrawal,masterBytes,inputs.master.identity.deployment_domain,pub.nullifier,
    inputs.checkpoint.checkpoint_sequence,inputs.checkpoint.global_root,
    inputs.request.verifier_profile,inputs.request.verifier_release⟩

/-- Corrected payer and System metadata passes the actual source precheck. -/
theorem payer_corrected20 (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo)
    (key : (raw 6).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader) :
    processor.require_payer_and_system_program (Accounts20 pool token loader system nativeLoader raw 5)
      (Accounts20 pool token loader system nativeLoader raw 6) = .ok (.Ok ()) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [processor.require_payer_and_system_program,Accounts20,Accounts19,systemId,nativeId,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,eqRow,key,lift,bind_tc_eq]

/-- The selected program-owned marker's two reads may reuse this same zero
image. The full address/encoded-marker plan is a separate obligation. -/
theorem marker_zero20 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo) (g : Guard14) (r : Release14)
    (owner : info.owner = pool) (signer : info.is_signer = false)
    (writable : info.is_writable = true) (executable : info.executable = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok g,r))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize)))) :
    nullifier.classify_nullifier_marker_account_v1 pool info = .ok (.Ok .PopulateProgramOwnedZeroed) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp only [nullifier.classify_nullifier_marker_account_v1,owner,signer,writable,executable,
    eqRow,borrow,read,array_len12,aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
    page_zero3,uncurry_apply_pair,bind_ok,decide_true,Bool.false_eq_true,ite_false,ite_true,bne_self_eq_false]

/-- Exact next source obligation after the proved layout and payer check.
It is a necessary condition, not a hypothesis of a successful-handler witness. -/
theorem preparation_requires_marker20 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (pub : WithdrawalPublic18) (masterBytes : Array U8 32#usize) (header : history.RootPageHeaderV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (prepared : pair_forest.PairForestSpendLayoutV1 × nullifier.PlannedPairForestNullifierMarkerV1 ×
      Option vault.LegacyWithdrawalTransferPlanV1 × Option Usize)
    (requestPublic : inputs.request.public = .Withdrawal pub)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (layout : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.hints =
      .ok (.Ok (Layout18 header)))
    (payer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()))
    (success : pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok prepared,runtimeOut)) :
    ∃ marker, nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 masterBytes inputs pub) = .ok (.Ok marker) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at4 : Slice.index_usize (Entry18 a) 4#usize = .ok (a 4) := by simp [Entry18,Slice.index_usize]
  have at5 : Slice.index_usize (Entry18 a) 5#usize = .ok (a 5) := by simp [Entry18,Slice.index_usize]
  have at6 : Slice.index_usize (Entry18 a) 6#usize = .ok (a 6) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.prepare_terminal_marker_v1 at success
  simp only [at0,layout,Layout18,at4,at5,at6,payer,keyBytes,requestPublic,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at success
  accepted_steps success
  all_goals first | exact ⟨_,by assumption⟩ | simp_all [core.convert.FromSame.from,bind_ok]

/-- Plain classification success cannot replace the marker address site. -/
theorem marker_plan_requires_address20 (pool : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo)
    (value : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (success : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool info value = .ok (.Ok marker)) :
    ∃ (master : solana_pubkey.Pubkey) (encoded : Array U8 32#usize) (key : solana_pubkey.Pubkey)
      (seed : Array U8 32#usize),
      solana_pubkey.Pubkey.new_from_array value.pool = .ok master ∧
      aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1.canonical_nullifier_encoding value = .ok encoded ∧
      nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoded = .ok (.Ok (key,seed)) := by
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at success
  accepted_steps success
  all_goals exact ⟨_,_,_,_,by assumption,by assumption,by assumption⟩

#print axioms payer_corrected20
#print axioms marker_zero20
#print axioms preparation_requires_marker20
#print axioms marker_plan_requires_address20
end AspisRefine.BorrowFix20
end
```

## docs/research/future-version/lean/refine/AspisWithdrawRelativeLayout20.lean

Source SHA256: `5d04ae0b5d909cf8ea47003245acae5529fce190be702c298de48aee64e9f686`.

- 14: `LayoutImages20`
- 18: `ObsLayout20`
- 28: `relative_layout_and_consistent20`

```lean
import AspisWithdrawLayoutConsistency20
import AspisWithdrawAccountMetadata20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def LayoutImages20 (background : Fin 17 → Slice U8) (m : Array U8 384#usize)
    (c : Array U8 192#usize) (l : Array U8 768#usize) (p : Array U8 8256#usize) (i : Fin 17) : Slice U8 :=
  if i = 3 then Array.to_slice p else LoadImages19 background m c l i

def ObsLayout20 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (bytes : Fin 18 → Array U8 32#usize) (inputs : pair_forest.TerminalInputsV1)
    (m : Array U8 384#usize) (c : Array U8 192#usize) (l : Array U8 768#usize)
    (p : Array U8 8256#usize) (bump : U8) (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  ObsLoad19 pool a (bytes 17) (bytes 1) inputs m c l g r ∧
  ObsPage20 pool a (bytes 2) p bump (g 3) (r 3) ∧ ObsThen20

/-- One tuple through the actual load, page validator and full layout.
This retains relative_load_and_consistent19 unchanged. It does not assert
success of marker preparation, verification, settlement, writes or handler. -/
theorem relative_layout_and_consistent20
    (pool token loader system nativeLoader : solana_pubkey.Pubkey) (raw : Fin 17 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (unique : Function.Injective (fun i => (raw i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) :
    let a := Accounts20 pool token loader system nativeLoader raw
    ∃ (bytes : Fin 18 → Array U8 32#usize) (zero : solana_pubkey.Pubkey),
      (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
      ∀ closed : ClosedLoad19,
      (∀ b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release],
        NonzeroBytes18 b) → hints.next_page = 0#u8 →
      ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (masterImage : Array U8 384#usize)
        (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
        (inputs : pair_forest.TerminalInputsV1),
      inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ ∧
      inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding (1#u32) masterBump ∧
      inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
      inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
      wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
      let pageImage := Page20 (bytes 2) inputs.lane
      let images := LayoutImages20 background masterImage checkpointImage laneImage pageImage
      ObsLoadConsistent19 pool a bytes images inputs g r ∧
      ObsLayoutConsistent20 pool a bytes zero images inputs hints.current_page g r ∧
      (ObsLayout20 pool a bytes inputs masterImage checkpointImage laneImage pageImage hints.current_page g r →
        pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧
        pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true (some inputs.hints.current_page) =
          .ok (.Ok ⟨(a 2).key,0#u64,0#u64,2#u16⟩) ∧
        pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.hints =
          .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)) ∧
        SamePageLayoutBoundary19 pool a inputs) := by
  dsimp only
  let a := Accounts20 pool token loader system nativeLoader raw
  obtain ⟨bytes,returned,loadWitness⟩ := relative_load_and_consistent19 pool token loader system raw
    deployment registry authority binding profile release masterBump checkpointBump laneBump hints background g r
    fixed total unique guards handles
  let old := Accounts19 pool token loader system raw
  have keyRoles : Key19 pool a = Key19 pool old := by
    funext i
    simp [Key19,a,old,Accounts19]
  have returnedA : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i) := by
    simpa only [keyRoles] using returned
  obtain ⟨zero,zeroCtor,_⟩ := fixed.2.1.2 (Array.repeat 32#usize (0#u8))
  refine ⟨bytes,zero,returnedA,?_⟩
  intro closed nonzero nextZero
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,wireBytes,checkpointEncoded,loadChecked,_,load⟩ := loadWitness closed nonzero
  let pageImage := Page20 (bytes 2) inputs.lane
  let images := LayoutImages20 background masterImage checkpointImage laneImage pageImage
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,corrected_key20] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,corrected_data20] using handles
  have keyChecked : KeyConsistent19 (Key19 pool a) bytes := by
    simpa only [keyRoles] using loadChecked.2.2.2.2.1
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,wireBytes,checkpointEncoded,
    load_observations_consistent19 pool a bytes images inputs g r uniqueA guards handlesA keyChecked master mint checkpoint laneMaster,
    layout_observations_consistent20 pool a bytes zero images inputs hints.current_page g r fixed.2.1 returnedA zeroCtor
      uniqueA guards handlesA master mint checkpoint laneMaster,?_⟩
  intro obs
  have oldObs : ObsLoad19 pool old (bytes 17) (bytes 1) inputs masterImage checkpointImage laneImage g r := by
    simpa [ObsLoad19,ObsCheckpoint19,a,old,Accounts20] using obs.1
  have loaded : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) := by
    rw [corrected_load20]
    exact load oldObs
  have fields := load_fields20 pool a wire (Array.to_slice requestImage) hints inputs
    (split_wire20 closed.2.1 requestImage hints wire wireBytes) loaded
  have withdrawal : inputs.withdrawal = true := by simpa only [requestEq] using fields.2
  have hintNext : inputs.hints.next_page = 0#u8 := by rw [fields.1]; exact nextZero
  have page := page_boundary20 fixed pool a inputs.lane (bytes 2) hints.current_page (g 3) (r 3)
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    indexOne (load_root_canonical20 pool a wire inputs loaded) obs.2.1
  have page' : pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true (some inputs.hints.current_page) =
      .ok (.Ok ⟨(a 2).key,0#u64,0#u64,2#u16⟩) := by rw [fields.1]; exact page
  have layout := layout_from_page20 fixed pool a inputs.lane inputs.hints _ uniqueA indexOne hintNext obs.2.2 page'
  have layout' : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.hints =
      .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)) := by
    simpa only [withdrawal] using layout
  exact ⟨loaded,page',layout',⟨_,layout'⟩⟩

#print axioms relative_layout_and_consistent20
end AspisRefine.BorrowFix20
end
```

## docs/research/future-version/lean/refine/AspisWithdrawUnique20.lean

Source SHA256: `74b644b9f1f6ee688222635ebb7a4039ebd19161cf9a62cd144d12e240ca38e5`.

- 13: `UniqueKeys20`
- 18: `scan_row17_20`
- 29: `scan_row16_20`
- 42: `scan_row15_20`
- 57: `scan_row14_20`
- 74: `scan_row13_20`
- 93: `scan_row12_20`
- 114: `scan_row11_20`
- 137: `scan_row10_20`
- 162: `scan_row9_20`
- 189: `scan_row8_20`
- 218: `scan_row7_20`
- 249: `scan_row6_20`
- 282: `scan_row5_20`
- 317: `scan_row4_20`
- 354: `scan_row3_20`
- 393: `scan_row2_20`
- 436: `scan_row1_20`
- 481: `scan_row0_20`
- 525: `unique_seventeen20`

```lean
import AspisWithdrawPage20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def UniqueKeys20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey) :
    Array solana_pubkey.Pubkey 18#usize :=
  Array.make 18#usize [(a 0).key,(a 1).key,(a 2).key,(a 3).key,(a 4).key,(a 5).key,(a 6).key,(a 7).key,(a 8).key,(a 9).key,(a 10).key,(a 11).key,(a 12).key,(a 13).key,(a 14).key,(a 15).key,(a 16).key,zero]

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row17_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (17#usize) (18#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w17])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row16_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (16#usize) (17#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w16,w17,scan_row17_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row15_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (15#usize) (16#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w15,w16,w17,scan_row16_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row14_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (14#usize) (15#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w14,w15,w16,w17,scan_row15_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row13_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (13#usize) (14#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w13,w14,w15,w16,w17,scan_row14_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row12_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (12#usize) (13#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w12,w13,w14,w15,w16,w17,scan_row13_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row11_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (11#usize) (12#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w11,w12,w13,w14,w15,w16,w17,scan_row12_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row10_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (10#usize) (11#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w10,w11,w12,w13,w14,w15,w16,w17,scan_row11_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row9_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (9#usize) (10#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row10_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row8_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (8#usize) (9#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row9_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row7_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (7#usize) (8#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row8_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row6_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (6#usize) (7#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row7_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row5_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (5#usize) (6#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row6_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row4_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (4#usize) (5#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row5_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row3_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (3#usize) (4#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row4_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row2_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (2#usize) (3#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w2 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize :=
    usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row3_20 a zero unique eqRow])

-- One symbolic row of the seventeen-key scan.
-- The bounded row traverses seventeen symbolic key positions; no byte or hash reduction.
set_option maxHeartbeats 400000 in
theorem scan_row1_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (1#usize) (2#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w1 : Usize.wrapping_add (1#usize) (1#usize) = 2#usize :=
    usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize :=
    usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row2_20 a zero unique eqRow])

-- One symbolic row of the seventeen-key scan.
-- The bounded row traverses seventeen symbolic key positions; no byte or hash reduction.
set_option maxHeartbeats 400000 in
theorem scan_row0_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (0#usize) (1#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w0 : Usize.wrapping_add (0#usize) (1#usize) = 1#usize :=
    usize_add_eq _ _ _ (by decide)
  have w1 : Usize.wrapping_add (1#usize) (1#usize) = 2#usize :=
    usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize :=
    usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row1_20 a zero unique eqRow])

theorem unique_seventeen20 (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (Entry18 a) = .ok (.Ok ()) := by
  obtain ⟨zero,ctor,_⟩ := bytesRow.2 (Array.repeat 32#usize (0#u8))
  have scan := scan_row0_20 a zero unique eqRow
  unfold UniqueKeys20 at scan
  have count : Slice.len (Entry18 a) = 17#usize := by
    apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  unfold processor.require_unique_accounts
  rw [count]
  simp [processor.keys_repeat,processor.UNIQUE_ACCOUNTS_MAX,
    processor.account_key_or_zero,Entry18,Slice.len,Slice.index_usize,ctor,scan]

#print axioms scan_row0_20
#print axioms scan_row1_20
#print axioms scan_row2_20
#print axioms scan_row3_20
#print axioms scan_row4_20
#print axioms scan_row5_20
#print axioms scan_row6_20
#print axioms scan_row7_20
#print axioms scan_row8_20
#print axioms scan_row9_20
#print axioms scan_row10_20
#print axioms scan_row11_20
#print axioms scan_row12_20
#print axioms scan_row13_20
#print axioms scan_row14_20
#print axioms scan_row15_20
#print axioms scan_row16_20
#print axioms scan_row17_20
#print axioms unique_seventeen20
end AspisRefine.BorrowFix20
end
```

