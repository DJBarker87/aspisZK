import AspisWithdrawOwner60
import AspisWithdrawBase53
import AspisPoolHashRequestDecode2

/-! Round 56, part 1b. Marker validity for the separate digests (`g` the checkpoint root retained in the marker, `n` the nullifier), the observation set of the marker/layout/Token-plan
prefix with the destination image's owner field `o`, and the checkpoint-to-request bindings with the anchor root `a`. `ObsMarker53`, `ObsPrefixConsistent53`, `prefix_consistent53`,
`nm_canonical53` (round 53) are reused with their digest argument read as the nullifier: it enters only as the marker hash input. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix60
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix53
attribute [local instance] Classical.propDecidable

theorem checkpoint_request_bindings60 (seq : U64) (lseq : Array U64 8#usize) (nx : U64) (mlast : Array U64 8#usize) (seqB : seq.val ≤ 1048576) (lseqB : ∀ n ∈ lseq.val, n.val ≤ 1048576) (nxNZ : nx ≠ 0#u64) (mlastB : ∀ n ∈ mlast.val, n.val ≤ 1048576) (masterCodec : MasterCodecGoal60) (a g : Digest12) (hg : g = a)
    (master deployment destination : Array U8 32#usize) (bump : U8) (n c : Digest12) :
    let ck := CheckpointValue60 seq lseq g master deployment bump
    let p := WithdrawalValue60 seq a n c master deployment destination
    ck.master = p.pool ∧ ck.deployment_domain = p.deployment_domain ∧
    ck.checkpoint_sequence = p.anchor_sequence ∧ ck.global_root = p.anchor_root ∧
    (∀ m ∈ ck.lane_sequences.val, m.val ≤ 1048576) := by
  subst hg
  dsimp [CheckpointValue60,WithdrawalValue60]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  exact lseqB

theorem marker_valid60 (seq : U64) (seqB : seq.val ≤ 1048576) (g n : Digest12) (gc : CanonicalWords11 g) (nc : CanonicalWords11 n) (master deployment profile release : Array U8 32#usize)
    (nonzero : ∀ b ∈ [master,deployment,profile,release], NonzeroBytes18 b) :
    aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker
      (MarkerPlain60 seq g n master deployment profile release) = .ok (.Ok ()) := by
  obtain ⟨cap,capOk,capVal⟩ := AspisRefine.PoolHash1.spec_result capacity3
  have capEq : cap = 1048576#u64 := by apply UScalar.eq_of_val_eq; exact capVal
  rw [capEq] at capOk
  have nz (b) (mem : b ∈ [master,deployment,profile,release]) := nonzero b mem
  simp only [aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker,MarkerPlain60,
    nonzero_compare3 master (nz master (by simp)),nonzero_compare3 deployment (nz deployment (by simp)),
    nonzero_compare3 profile (nz profile (by simp)),nonzero_compare3 release (nz release (by simp)),
    capOk,bind_ok,Bool.false_eq_true,ite_false,nm_canonical53 g gc,nm_canonical53 n nc]
  simp
  exact seqB

def ObsPrepare60 (n : Digest12) (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize) (o : Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (m : Array U8 384#usize) (c : Array U8 192#usize)
    (l : Array U8 768#usize) (p : Array U8 8256#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (balance : U64)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  ObsLayout20 pool a bytes inputs m c l p hints.current_page g r ∧
  AspisRefine.BorrowFix53.ObsMarker53 n pool a (bytes 0) digest seed hash (Array.to_slice seed) (g 4) (r 4) ∧
  ObsTokenPlan60 pool token loader system a bytes o hints base g r ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_sdk_ids.native_loader.id = .ok nativeLoader ∧
  solana_account_info.AccountInfo.impl.lamports (a 4) = .ok balance ∧
  solana_rent.Rent.is_exempt rent balance 208#usize = .ok true

#print axioms marker_valid60
#print axioms checkpoint_request_bindings60
end AspisRefine.BorrowFix60
end
