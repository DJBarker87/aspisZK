import AspisWithdrawRelativePrepare21
import AspisWithdrawCheckpoint19
import AspisWithdrawMarkerValue21
import AspisPoolHashRequestDecode2

/-! Round 53, part 1a. The digest of the withdrawal's public values as a parameter `z`.

The round 19 to 52 withdrawal witness fixes `ZeroDigest11` as the anchor root, the nullifier, the change commitment, the checkpoint
global root, the first retained root and the result's roots. In this tower the same digest is a canonical parameter `z : Digest12` in
all those roles; the lane the withdrawal reads is `pool_v1_pair_forest_output_lane_v1 z`. `WithdrawalValue53 z`, `CheckpointValue53 z`,
`MarkerPlain53 z` are `WithdrawalValue19`, `CheckpointValue19`, `MarkerPlain21` with `ZeroDigest11` replaced by `z`;
`ObsMarker53`, `ObsPrepare53`, `ObsPrefixConsistent53` and `prefix_consistent53` are the round 21 definitions and theorem with the
single occurrence of `ZeroDigest11` in the marker address and hash observation replaced by `z`. Nothing about `z` is used except its
canonicality (`nm_canonical53`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def WithdrawalValue53 (z : Digest12) (master deployment destination : Array U8 32#usize) : WithdrawalPublic18 :=
  ⟨master,deployment,1#u64,z,z,1#u32,1#u32,destination,z⟩

def CheckpointValue53 (z : Digest12) (master deployment : Array U8 32#usize) (bump : U8) : Checkpoint18 :=
  ⟨bump,master,deployment,1#u64,z,Array.repeat 8#usize (1#u64)⟩

theorem checkpoint_request_bindings53 (z : Digest12)
    (master deployment destination : Array U8 32#usize) (bump : U8) :
    let c := CheckpointValue53 z master deployment bump
    let p := WithdrawalValue53 z master deployment destination
    c.master = p.pool ∧ c.deployment_domain = p.deployment_domain ∧
    c.checkpoint_sequence = p.anchor_sequence ∧ c.global_root = p.anchor_root ∧
    (∀ n ∈ c.lane_sequences.val, n.val ≤ 1048576) := by
  dsimp [CheckpointValue53,WithdrawalValue53]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro n member
  simp only [Array.repeat_val,List.mem_replicate] at member
  rcases member with ⟨_,rfl⟩
  decide

def MarkerPlain53 (z : Digest12) (master deployment profile release : Array U8 32#usize) :
    aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1 :=
  ⟨.Withdrawal,master,deployment,z,1#u64,z,profile,release⟩

theorem nm_canonical53 (z : Digest12) (hc : CanonicalWords11 z) :
    aspis_statement.pool_v1.nullifier_marker.digest_is_canonical z = .ok true := by
  obtain ⟨x0,h0,e0⟩ := AspisRefine.PoolHash1.spec_result (Array.index_usize_spec z 0#usize (by scalar_tac))
  have c0 : x0 < aspis_core.field.P := by
    have : x0.val < 2147483647 := hc _ (by rw [e0]; exact List.getElem_mem _)
    unfold aspis_core.field.P; simpa [UScalar.lt_equiv] using this
  obtain ⟨x1,h1,e1⟩ := AspisRefine.PoolHash1.spec_result (Array.index_usize_spec z 1#usize (by scalar_tac))
  have c1 : x1 < aspis_core.field.P := by
    have : x1.val < 2147483647 := hc _ (by rw [e1]; exact List.getElem_mem _)
    unfold aspis_core.field.P; simpa [UScalar.lt_equiv] using this
  obtain ⟨x2,h2,e2⟩ := AspisRefine.PoolHash1.spec_result (Array.index_usize_spec z 2#usize (by scalar_tac))
  have c2 : x2 < aspis_core.field.P := by
    have : x2.val < 2147483647 := hc _ (by rw [e2]; exact List.getElem_mem _)
    unfold aspis_core.field.P; simpa [UScalar.lt_equiv] using this
  obtain ⟨x3,h3,e3⟩ := AspisRefine.PoolHash1.spec_result (Array.index_usize_spec z 3#usize (by scalar_tac))
  have c3 : x3 < aspis_core.field.P := by
    have : x3.val < 2147483647 := hc _ (by rw [e3]; exact List.getElem_mem _)
    unfold aspis_core.field.P; simpa [UScalar.lt_equiv] using this
  obtain ⟨x4,h4,e4⟩ := AspisRefine.PoolHash1.spec_result (Array.index_usize_spec z 4#usize (by scalar_tac))
  have c4 : x4 < aspis_core.field.P := by
    have : x4.val < 2147483647 := hc _ (by rw [e4]; exact List.getElem_mem _)
    unfold aspis_core.field.P; simpa [UScalar.lt_equiv] using this
  obtain ⟨x5,h5,e5⟩ := AspisRefine.PoolHash1.spec_result (Array.index_usize_spec z 5#usize (by scalar_tac))
  have c5 : x5 < aspis_core.field.P := by
    have : x5.val < 2147483647 := hc _ (by rw [e5]; exact List.getElem_mem _)
    unfold aspis_core.field.P; simpa [UScalar.lt_equiv] using this
  obtain ⟨x6,h6,e6⟩ := AspisRefine.PoolHash1.spec_result (Array.index_usize_spec z 6#usize (by scalar_tac))
  have c6 : x6 < aspis_core.field.P := by
    have : x6.val < 2147483647 := hc _ (by rw [e6]; exact List.getElem_mem _)
    unfold aspis_core.field.P; simpa [UScalar.lt_equiv] using this
  obtain ⟨x7,h7,e7⟩ := AspisRefine.PoolHash1.spec_result (Array.index_usize_spec z 7#usize (by scalar_tac))
  have c7 : x7 < aspis_core.field.P := by
    have : x7.val < 2147483647 := hc _ (by rw [e7]; exact List.getElem_mem _)
    unfold aspis_core.field.P; simpa [UScalar.lt_equiv] using this
  unfold aspis_statement.pool_v1.nullifier_marker.digest_is_canonical
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,bind_ok,c0,c1,c2,c3,c4,c5,c6,c7,ite_true,decide_true]

theorem marker_valid53 (z : Digest12) (zc : CanonicalWords11 z) (master deployment profile release : Array U8 32#usize)
    (nonzero : ∀ b ∈ [master,deployment,profile,release], NonzeroBytes18 b) :
    aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker
      (MarkerPlain53 z master deployment profile release) = .ok (.Ok ()) := by
  obtain ⟨cap,capOk,capVal⟩ := AspisRefine.PoolHash1.spec_result capacity3
  have capEq : cap = 1048576#u64 := by apply UScalar.eq_of_val_eq; exact capVal
  rw [capEq] at capOk
  have nz (b) (mem : b ∈ [master,deployment,profile,release]) := nonzero b mem
  simp only [aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker,MarkerPlain53,
    nonzero_compare3 master (nz master (by simp)),nonzero_compare3 deployment (nz deployment (by simp)),
    nonzero_compare3 profile (nz profile (by simp)),nonzero_compare3 release (nz release (by simp)),
    capOk,bind_ok,Bool.false_eq_true,ite_false,nm_canonical53 z zc]
  simp

def ObsMarker53 (z : Digest12) (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (masterBytes digest seed : Array U8 32#usize) (hash : solana_hash.Hash) (text : Str)
    (g : Guard14) (r : Release14) : Prop :=
  ObsMarkerAddress21 pool (a 0).key (a 4).key masterBytes (digestEncoderBytes z) digest seed hash text ∧
  solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok g,r) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize)))

def ObsPrepare53 (z : Digest12) (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (m : Array U8 384#usize) (c : Array U8 192#usize)
    (l : Array U8 768#usize) (p : Array U8 8256#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (balance : U64)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  ObsLayout20 pool a bytes inputs m c l p hints.current_page g r ∧
  ObsMarker53 z pool a (bytes 0) digest seed hash (Array.to_slice seed) (g 4) (r 4) ∧
  ObsTokenPlan21 pool token loader system a bytes hints base g r ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_sdk_ids.native_loader.id = .ok nativeLoader ∧
  solana_account_info.AccountInfo.impl.lamports (a 4) = .ok balance ∧
  solana_rent.Rent.is_exempt rent balance 208#usize = .ok true

/-- Finite load/layout/marker/Token-plan check. The UTF8 result is literally
the same byte slice; the FIND's implied CREATE is the authority entry. -/
def ObsPrefixConsistent53 (z : Digest12) (pool token loader system nativeLoader zero : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash)
    (rent : solana_rent.Rent) (lamports : U64) (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  ObsLayoutConsistent20 pool a bytes zero images inputs hints.current_page g r ∧
  Functional13 (Assignments14 PrefixReadSites21 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 PrefixReadSites21 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 PrefixReadSites21 (fun i => (a i).data) images) ∧
  (∀ i, Cells18 a images (a i).data = images i) ∧
  Functional13 (Assignments14 (List.finRange 18) (Key19 pool a) (fun i => Result.ok (bytes i))) ∧
  Functional13 (Assignments14 (List.finRange 18) bytes (fun i => Result.ok (Key19 pool a i)) ++
    [(ZeroKeyBytes20,Result.ok zero)]) ∧
  Functional13 (Assignments14 [0,0,2,0,0] (Key19 pool a) (fun i => Result.ok (Array.to_slice (bytes i)))) ∧
  Functional13 (Assignments14 ([0,1,2,2,3,4,5] : List (Fin 6))
    (fun i => (PrefixCreateSeeds21 inputs bytes hints i,pool))
    (fun i => Result.ok (core.result.Result.Ok (a (PrefixCreateRole21 i)).key :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  Functional13 [((VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0),pool),
    Result.ok ((a 14).key,hints.vault_authority))] ∧
  (PrefixCreateSeeds21 inputs bytes hints 5).val =
    (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0)).val ++
      [Array.to_slice (Array.make 1#usize [hints.vault_authority])] ∧
  PrefixCreateRole21 5 = 14 ∧
  Functional13 [(MarkerHashInput21 (bytes 0) (digestEncoderBytes z),Result.ok hash)] ∧
  Functional13 [(hash,Result.ok digest)] ∧
  Functional13 [(Array.to_slice seed,Result.ok (core.result.Result.Ok (Array.to_slice seed : Str) :
    core.result.Result Str core.str.error.Utf8Error))] ∧
  Functional13 [(((a 0).key,(Array.to_slice seed : Str),pool),
    Result.ok (core.result.Result.Ok (a 4).key : core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))] ∧
  Functional13 [((rent,lamports,208#usize),Result.ok true)] ∧
  Functional13 [(a 14,Result.ok true)] ∧ Functional13 [(a 4,Result.ok lamports)] ∧
  Functional13 [((),Result.ok token)] ∧ Functional13 [((),Result.ok loader)] ∧
  Functional13 [((),Result.ok system),((),Result.ok system)] ∧ Functional13 [((),Result.ok nativeLoader)]

theorem prefix_consistent53 (z : Digest12) (fixed : Fixed10)
    (pool token loader system nativeLoader zero : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash)
    (rent : solana_rent.Rent) (lamports : U64) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i))
    (zeroCtor : solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero)
    (master : inputs.master.identity.pool = bytes 0) (mint : inputs.master.identity.asset_mint = bytes 11)
    (checkpoint : inputs.checkpoint.master = bytes 0) (lane : inputs.lane.master = bytes 0) :
    ObsPrefixConsistent53 z pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent lamports g r := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  have old := layout_observations_consistent20 pool a bytes zero images inputs hints.current_page g r
    fixed.2.1 returned zeroCtor unique guards handles master mint checkpoint lane
  have byteSame : ∀ i j, Key19 pool a i = Key19 pool a j → bytes i = bytes j := by
    intro i j equal
    exact Result.ok_injective ((returned i).symm.trans (equal ▸ returned j))
  have keySame : ∀ i j, bytes i = bytes j → Key19 pool a i = Key19 pool a j := old.2.2.2.2.2.2.2.1
  have zeroSame : ∀ i, bytes i = ZeroKeyBytes20 → Key19 pool a i = zero := old.2.2.2.2.2.2.2.2.1
  refine ⟨old,assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,cells_at18 a images handles,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h)),?_,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h)),
    assignments_functional14 _ _ _ ?_,functional_singleton14 _ _,?_,rfl,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,?_,functional_singleton14 _ _⟩
  · intro x y hx hy equal
    simp only [List.mem_append,List.mem_singleton] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact congrArg Result.ok (keySame i j equal)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact congrArg Result.ok (zeroSame i equal)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact congrArg Result.ok (zeroSame j equal.symm).symm
    · rfl
  · intro i j equal
    exact prefix_create_injective21 inputs bytes hints (congrArg Prod.fst equal)
  · simp [PrefixCreateSeeds21,AuthoritySeeds18,VaultSeeds14,Array.to_slice,Array.make_val]
  · intro x y hx hy _
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,or_self] at hx hy
    subst x; subst y; rfl

#print axioms nm_canonical53
#print axioms marker_valid53
#print axioms prefix_consistent53
end AspisRefine.BorrowFix53
end
