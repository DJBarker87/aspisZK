import E2ELeafTreeCore
import AspisStateRawMarkerWire8

/-!
# E2ELeafProvenanceInvariant — M-F1-6 Part (2) + Combined Headlines 2 & 3

Proves Part (2) and the combined end-to-end invariant for `docs/end-to-end/E2E-SCOPE.md` row
**M-F1-6 (`checkpoint_tree_sequence_invariant`)** on the real `AspisX2` state layout
(`SELECTION-PIN-NEXT.tsv`), building on `E2ECheckpointRootInvariant.lean` (Part 1 — ROOTS)
and `E2ELeafTreeCore.lean` (Merkle/codec bridges, `PoolTreeStateInv`, `foreign_cpis_preserve_tree_inv`,
`rootWrites_preserves_tree_inv`):

1. **All 7 handler / step preservation theorems for `PoolTreeStateInv`**:
   - `initialize_establishes_tree_inv` (`AS8I`, SPL & native: initial Pool creation → empty 8-lane forest)
   - `initialize_later_preserves_tree_inv` (`AS8I`, SPL & native: later Pool creation → unchanged, zero PDA-uniqueness axiom)
   - `deposit_preserves_tree_inv` (`AS8D`, SPL & native: appends `poolCompress commitment poolEmptyLeaf` to the deposit lane)
   - `checkpoint_preserves_tree_inv` (`AS8C`: computes `forestGlobalRoot` of the 8 live lanes and records a `RecordedForestSnapshot`)
   - `terminal_preserves_tree_inv` (`ASQ8`, PrivateTransfer & Withdrawal, SPL & native: (A) ties accepted anchor root to an earlier `RecordedForestSnapshot` whose leaves all came from earlier committed deposits/terminals; (B) advances the output lane by `terminalOutputPairDigest req`)
   - `nonPool_preserves_tree_inv` (adopted per-invocation `RuntimePoolNestedOutcome15At7` + open `ForeignZeroAssignAtom`)
   - `preprocess_preserves_tree_inv` & `failed_preserves_tree_inv` (`FailedTransactionRow43`)
2. **Sequence induction (`thread21_leaf_provenance_invariant`)** over `Thread21` tracking exact
   strictly-earlier transaction indices (`evIdx < ckIdx < termIdx`).
3. **HEADLINE 2 (`checkpoint_tree_sequence_invariant`)**: combined Part (1) ROOTS + Part (2) LEAVES +
   deterministic CR dichotomy (`forest_root_determines_leaves_or_collision`) + depth-24 Merkle inclusion
   path corollary (`merkle_path_24_in_forest_or_collision`) over `Transactions13 (initTx :: rest)`.
4. **HEADLINE 3 (`checkpoint_tree_sequence_invariant_with_p2cr`)**: computational multiset-binding
   security theorem under adopted (9 Dec 2026) query-bounded Poseidon2 collision resistance
   `Poseidon2CRBound prob poolCompress Q_P`, with explicit birthday bound
   `poseidon2BirthdayBound Q_P = Q_P^2 / (2 * (2^31 - 1)^8) ≤ Q_P^2 / 2^248 ≤ Q_P / 2^148` (for `Q_P ≤ 2^100`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.LeafProvenance

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33 AspisRefine.State.RawMarker8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Extraction & Safety Helpers for `AS8I`, `AS8D`, `AS8C`, and `ASQ8` -/

/-- Exact equivalence between `pair_forest.pool_v1_pair_forest_global_root_v1` and
`E2EMerkleForestModel.forestSuperRoot poolCompress`! -/
theorem pool_global_root_ok_eq_forestSuperRoot
    (laneRoots : Array Digest12 8#usize) (out : Digest12)
    (h : pair_forest.pool_v1_pair_forest_global_root_v1 laneRoots = .ok out) :
    out = forestSuperRoot poolCompress (fun i : Fin 8 => laneRoots.val[i.val]'(by simp [Array.length])) := by
  unfold pair_forest.pool_v1_pair_forest_global_root_v1 at h
  have hAt : ∀ (k : Usize) (hk : k.val < 8), Array.index_usize laneRoots k =
      .ok (laneRoots.val[k.val]'(by simp [Array.length]; exact hk)) := by
    intro k hk; simp [Array.index_usize, hk]
  rw [hAt 0#usize (by decide), bind_ok, hAt 1#usize (by decide), bind_ok] at h
  obtain ⟨a2, ha2, h⟩ := bind_ok_inv _ _ _ h
  rw [hAt 2#usize (by decide), bind_ok, hAt 3#usize (by decide), bind_ok] at h
  obtain ⟨a5, ha5, h⟩ := bind_ok_inv _ _ _ h
  rw [hAt 4#usize (by decide), bind_ok, hAt 5#usize (by decide), bind_ok] at h
  obtain ⟨a8, ha8, h⟩ := bind_ok_inv _ _ _ h
  rw [hAt 6#usize (by decide), bind_ok, hAt 7#usize (by decide), bind_ok] at h
  obtain ⟨a11, ha11, h⟩ := bind_ok_inv _ _ _ h
  have hM4 : ∀ (x0 x1 x2 x3 : Digest12),
      Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 0#usize = .ok x0 ∧
      Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 1#usize = .ok x1 ∧
      Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 2#usize = .ok x2 ∧
      Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 3#usize = .ok x3 := by
    intro x0 x1 x2 x3; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Array.index_usize, Array.make]
  obtain ⟨m0, m1, m2, m3⟩ := hM4 a2 a5 a8 a11
  rw [m0, bind_ok, m1, bind_ok] at h
  obtain ⟨a14, ha14, h⟩ := bind_ok_inv _ _ _ h
  rw [m2, bind_ok, m3, bind_ok] at h
  obtain ⟨a17, ha17, h⟩ := bind_ok_inv _ _ _ h
  have hM2 : Array.index_usize (Array.make 2#usize [a14, a17]) 0#usize = .ok a14 ∧
      Array.index_usize (Array.make 2#usize [a14, a17]) 1#usize = .ok a17 :=
    ⟨by simp [Array.index_usize, Array.make], by simp [Array.index_usize, Array.make]⟩
  rw [hM2.1, bind_ok, hM2.2, bind_ok] at h
  have h2 := (poolCompress_eq_of_ok ha2).symm
  have h5 := (poolCompress_eq_of_ok ha5).symm
  have h8 := (poolCompress_eq_of_ok ha8).symm
  have h11 := (poolCompress_eq_of_ok ha11).symm
  have h14 := (poolCompress_eq_of_ok ha14).symm
  have h17 := (poolCompress_eq_of_ok ha17).symm
  have hOut := (poolCompress_eq_of_ok h).symm
  rw [hOut, h14, h17, h2, h5, h8, h11]
  rfl

private theorem page_bytes_const_8256 :
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES = .ok 8256#usize := by
  have hCap : aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY = .ok 256#usize := by
    unfold aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY
      aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY_LOG2
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
    have hlt : (8#u8).val < UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, Usize.numBits, *]
    simp only [hlt, ↓reduceIte]
    congr 1
    apply UScalar.val_eq_imp
    change (1#usize.bv <<< (8#u8).val).toNat = (256#usize).val
    rw [BitVec.toNat_shiftLeft]
    have h1 : (1#usize).bv.toNat = 1 := rfl
    have h8 : (8#u8).val = 8 := rfl
    have h256 : (256#usize).val = 256 := rfl
    have hPow : 256 < 2 ^ UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, Usize.numBits, *]
    rw [h1, h8, h256, Nat.mod_eq_of_lt (by omega)]
    decide
  unfold aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_HEADER_BYTES
  rw [hCap, bind_ok, AspisRefine.Parser.usize_mul_result 32#usize 256#usize 8192#usize (by scalar_tac), bind_ok]
  exact AspisRefine.Parser.usize_add_result 64#usize 8192#usize 8256#usize (by scalar_tac)

private theorem wrapping_add_1_k (k : Nat) (hk : k < 8) :
    Std.Usize.wrapping_add 1#usize (Usize.ofNatCore k (by scalar_tac)) =
      Usize.ofNatCore (1 + k) (by scalar_tac) := by
  apply UScalar.eq_of_val_eq
  have hSz : 20 < UScalar.size .Usize := by simpa [Usize.size] using (20#usize).hSize
  have h1 : (1#usize).val = 1 := rfl
  rw [Usize.wrapping_add_val_eq, h1]
  have hkV : (Usize.ofNatCore k (by scalar_tac)).val = k := rfl
  have h1kV : (Usize.ofNatCore (1 + k) (by scalar_tac)).val = 1 + k := rfl
  rw [hkV, h1kV, Nat.mod_eq_of_lt (by omega)]

/-- Extract the exact 9 write entries emitted by `initializeWrites`. -/
theorem initializeWrites_exact_entries {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (masterImg : Array U8 384#usize)
    (laneImgs : Slice (Array U8 768#usize)) (initial final : List (Entry R))
    (h : initializeWrites accounts created masterImg laneImgs initial = .ok (.Ok (), final)) :
    ∃ (a0 l0 l1 l2 l3 l4 l5 l6 l7 : solana_account_info.AccountInfo)
      (im0 im1 im2 im3 im4 im5 im6 im7 : Array U8 768#usize),
      Slice.index_usize accounts 0#usize = .ok a0 ∧
      Slice.index_usize accounts 1#usize = .ok l0 ∧
      Slice.index_usize accounts 2#usize = .ok l1 ∧
      Slice.index_usize accounts 3#usize = .ok l2 ∧
      Slice.index_usize accounts 4#usize = .ok l3 ∧
      Slice.index_usize accounts 5#usize = .ok l4 ∧
      Slice.index_usize accounts 6#usize = .ok l5 ∧
      Slice.index_usize accounts 7#usize = .ok l6 ∧
      Slice.index_usize accounts 8#usize = .ok l7 ∧
      Slice.index_usize laneImgs 0#usize = .ok im0 ∧
      Slice.index_usize laneImgs 1#usize = .ok im1 ∧
      Slice.index_usize laneImgs 2#usize = .ok im2 ∧
      Slice.index_usize laneImgs 3#usize = .ok im3 ∧
      Slice.index_usize laneImgs 4#usize = .ok im4 ∧
      Slice.index_usize laneImgs 5#usize = .ok im5 ∧
      Slice.index_usize laneImgs 6#usize = .ok im6 ∧
      Slice.index_usize laneImgs 7#usize = .ok im7 ∧
      account_write.write_account_data_v1 a0 0#usize 384#usize (Array.to_slice masterImg) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l0 0#usize 768#usize (Array.to_slice im0) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l1 0#usize 768#usize (Array.to_slice im1) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l2 0#usize 768#usize (Array.to_slice im2) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l3 0#usize 768#usize (Array.to_slice im3) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l4 0#usize 768#usize (Array.to_slice im4) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l5 0#usize 768#usize (Array.to_slice im5) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l6 0#usize 768#usize (Array.to_slice im6) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l7 0#usize 768#usize (Array.to_slice im7) = .ok (.Ok ()) ∧
      final = initial ++ [
        Entry.WRITE a0 0#usize 384#usize (Array.to_slice masterImg) (.Ok ()),
        Entry.WRITE l0 0#usize 768#usize (Array.to_slice im0) (.Ok ()),
        Entry.WRITE l1 0#usize 768#usize (Array.to_slice im1) (.Ok ()),
        Entry.WRITE l2 0#usize 768#usize (Array.to_slice im2) (.Ok ()),
        Entry.WRITE l3 0#usize 768#usize (Array.to_slice im3) (.Ok ()),
        Entry.WRITE l4 0#usize 768#usize (Array.to_slice im4) (.Ok ()),
        Entry.WRITE l5 0#usize 768#usize (Array.to_slice im5) (.Ok ()),
        Entry.WRITE l6 0#usize 768#usize (Array.to_slice im6) (.Ok ()),
        Entry.WRITE l7 0#usize 768#usize (Array.to_slice im7) (.Ok ())] := by
  unfold initializeWrites write emit
    pair_forest.FOREST_MASTER_ACCOUNT_INDEX
    pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES at h
  rw [LeafTreeCore.lane_bytes_const_768] at h
  have hw0 : Std.Usize.wrapping_add 1#usize 0#usize = 1#usize := wrapping_add_1_k 0 (by decide)
  have hw1 : Std.Usize.wrapping_add 1#usize 1#usize = 2#usize := wrapping_add_1_k 1 (by decide)
  have hw2 : Std.Usize.wrapping_add 1#usize 2#usize = 3#usize := wrapping_add_1_k 2 (by decide)
  have hw3 : Std.Usize.wrapping_add 1#usize 3#usize = 4#usize := wrapping_add_1_k 3 (by decide)
  have hw4 : Std.Usize.wrapping_add 1#usize 4#usize = 5#usize := wrapping_add_1_k 4 (by decide)
  have hw5 : Std.Usize.wrapping_add 1#usize 5#usize = 6#usize := wrapping_add_1_k 5 (by decide)
  have hw6 : Std.Usize.wrapping_add 1#usize 6#usize = 7#usize := wrapping_add_1_k 6 (by decide)
  have hw7 : Std.Usize.wrapping_add 1#usize 7#usize = 8#usize := wrapping_add_1_k 7 (by decide)
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] at h
  simp only [lift, bind_ok] at h
  trace_steps h
  all_goals
    have hwe := Result.ok_injective h
    cases hwe
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      by assumption, by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, ?_⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Extract `genesis_lane_image_box_v1` for each `i : Fin 8` from `genesis_lane_images_v1`. -/
theorem genesis_lane_images_extract
    (expectedMaster : solana_pubkey.Pubkey) (bumps : Array U8 8#usize)
    (images : alloc.vec.Vec (Array U8 768#usize))
    (h : pair_forest.genesis_lane_images_v1 expectedMaster bumps = .ok (.Ok images)) :
    ∀ i : Fin 8, ∃ (img : Array U8 768#usize) (bmp : U8),
      Slice.index_usize (alloc.vec.Vec.deref images) (Usize.ofNatCore i.val (by scalar_tac)) = .ok img ∧
      pair_forest.genesis_lane_image_box_v1 expectedMaster
        (UScalar.ofNatCore i.val (by scalar_tac)) bmp = .ok (.Ok img) := by
  unfold pair_forest.genesis_lane_images_v1 at h
  obtain ⟨b0, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r0, hr0, h⟩ := bind_ok_inv _ _ _ h
  cases r0 with | Err _ => simp at h | Ok im0 =>
  obtain ⟨v1, hv1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
  cases r1 with | Err _ => simp at h | Ok im1 =>
  obtain ⟨v2, hv2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r2, hr2, h⟩ := bind_ok_inv _ _ _ h
  cases r2 with | Err _ => simp at h | Ok im2 =>
  obtain ⟨v3, hv3, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r3, hr3, h⟩ := bind_ok_inv _ _ _ h
  cases r3 with | Err _ => simp at h | Ok im3 =>
  obtain ⟨v4, hv4, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b4, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r4, hr4, h⟩ := bind_ok_inv _ _ _ h
  cases r4 with | Err _ => simp at h | Ok im4 =>
  obtain ⟨v5, hv5, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b5, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r5, hr5, h⟩ := bind_ok_inv _ _ _ h
  cases r5 with | Err _ => simp at h | Ok im5 =>
  obtain ⟨v6, hv6, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b6, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r6, hr6, h⟩ := bind_ok_inv _ _ _ h
  cases r6 with | Err _ => simp at h | Ok im6 =>
  obtain ⟨v7, hv7, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b7, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r7, hr7, h⟩ := bind_ok_inv _ _ _ h
  cases r7 with | Err _ => simp at h | Ok im7 =>
  obtain ⟨v8, hv8, h⟩ := bind_ok_inv _ _ _ h
  have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
  subst hEq
  have hPush : ∀ {α : Type} (v v' : alloc.vec.Vec α) (x : α),
      alloc.vec.Vec.push v x = .ok v' → v'.val = v.val ++ [x] := by
    intro α v v' x hp
    unfold alloc.vec.Vec.push at hp; dsimp only at hp
    split at hp
    · cases Result.ok_injective hp; simp [alloc.vec.Vec.from, alloc.vec.Vec.val, List.concat_eq_append]
    · exact False.elim (fail_not_ok hp)
  have hVal : v8.val = [im0, im1, im2, im3, im4, im5, im6, im7] := by
    rw [hPush _ _ _ hv8, hPush _ _ _ hv7, hPush _ _ _ hv6, hPush _ _ _ hv5,
        hPush _ _ _ hv4, hPush _ _ _ hv3, hPush _ _ _ hv2, hPush _ _ _ hv1]
    simp [alloc.vec.Vec.with_capacity]
  have hDerefVal : (alloc.vec.Vec.deref v8).val = [im0, im1, im2, im3, im4, im5, im6, im7] := by
    simpa [alloc.vec.Vec.deref, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using hVal
  intro ⟨idx, hIdx⟩
  interval_cases idx
  · exact ⟨im0, b0, by simp [Slice.index_usize, Slice.getElem?_Usize_eq, hDerefVal], hr0⟩
  · exact ⟨im1, b1, by simp [Slice.index_usize, Slice.getElem?_Usize_eq, hDerefVal], hr1⟩
  · exact ⟨im2, b2, by simp [Slice.index_usize, Slice.getElem?_Usize_eq, hDerefVal], hr2⟩
  · exact ⟨im3, b3, by simp [Slice.index_usize, Slice.getElem?_Usize_eq, hDerefVal], hr3⟩
  · exact ⟨im4, b4, by simp [Slice.index_usize, Slice.getElem?_Usize_eq, hDerefVal], hr4⟩
  · exact ⟨im5, b5, by simp [Slice.index_usize, Slice.getElem?_Usize_eq, hDerefVal], hr5⟩
  · exact ⟨im6, b6, by simp [Slice.index_usize, Slice.getElem?_Usize_eq, hDerefVal], hr6⟩
  · exact ⟨im7, b7, by simp [Slice.index_usize, Slice.getElem?_Usize_eq, hDerefVal], hr7⟩

/-- Helper: extract `plan_fresh_program_pda` from `pair_forest.plan_initialize_lane_v1`. -/
private theorem plan_initialize_lane_fresh
    (pool expM : solana_pubkey.Pubkey) (acc : solana_account_info.AccountInfo) (lid : U8)
    (out : processor.FreshPdaPreparationV1 × U8)
    (h : pair_forest.plan_initialize_lane_v1 pool expM acc lid = .ok (.Ok out)) :
    ∃ expL prep,
      processor.plan_fresh_program_pda acc pool expL 768#usize = .ok (.Ok prep) := by
  unfold pair_forest.plan_initialize_lane_v1 at h
  obtain ⟨rA, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cfA, _, h⟩ := bind_ok_inv _ _ _ h
  cases cfA with
  | Break res => exact False.elim (from_residual_not_ok _ _ _ h)
  | Continue pairA =>
    rcases pairA with ⟨expL, bmp⟩
    obtain ⟨sz, hSz, h⟩ := bind_ok_inv _ _ _ h
    have h768 : sz = 768#usize := Result.ok_injective (hSz.symm.trans LeafTreeCore.lane_bytes_const_768)
    subst h768
    obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h
    cases cf with
    | Break res => exact False.elim (from_residual_not_ok _ _ _ h)
    | Continue prep =>
      have hOk := try_branch_continue_inv r prep hcf
      rw [hOk] at hr
      exact ⟨expL, prep, hr⟩

/-- Extract master key equality and all 9 `plan_fresh_program_pda` obligations from
`pair_forest.plan_initialize_accounts_v1` (SPL `AS8I`). -/
theorem plan_initialize_spl_extract
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1)
    (h : pair_forest.plan_initialize_accounts_v1 pool accounts = .ok (.Ok plan)) :
    (∃ a0 prep0, Slice.index_usize accounts 0#usize = .ok a0 ∧ a0.key = plan.expected_master ∧
      processor.plan_fresh_program_pda a0 pool plan.expected_master
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = .ok (.Ok prep0)) ∧
    (∀ i : Fin 8, ∃ ai expL prepL,
      Slice.index_usize accounts (Usize.ofNatCore (1 + i.val) (by scalar_tac)) = .ok ai ∧
      processor.plan_fresh_program_pda ai pool expL 768#usize = .ok (.Ok prepL)) := by
  unfold pair_forest.plan_initialize_accounts_v1
    pair_forest.FOREST_MASTER_ACCOUNT_INDEX pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX at h
  obtain ⟨a0, hA0, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨expM, mbmp⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r0, hr0, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf0, hcf0, h⟩ := bind_ok_inv _ _ _ h
  cases cf0 with | Break res => exact False.elim (from_residual_not_ok _ _ _ h) | Continue prep0 =>
  have hr0Ok : processor.plan_fresh_program_pda a0 pool expM
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = .ok (.Ok prep0) := by
    rw [← try_branch_continue_inv r0 prep0 hcf0]; exact hr0
  obtain ⟨rV, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cfV, _, h⟩ := bind_ok_inv _ _ _ h
  cases cfV with | Break res => exact False.elim (from_residual_not_ok _ _ _ h) | Continue _ =>
  simp only [lift, bind_ok] at h
  have hwAdd := wrapping_add_1_k
  obtain ⟨l0, hl0, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl0, hrl0, h⟩ := bind_ok_inv _ _ _ h; cases rl0 with | Err _ => simp at h | Ok p0 =>
  obtain ⟨l1, hl1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl1, hrl1, h⟩ := bind_ok_inv _ _ _ h; cases rl1 with | Err _ => simp at h | Ok p1 =>
  obtain ⟨l2, hl2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl2, hrl2, h⟩ := bind_ok_inv _ _ _ h; cases rl2 with | Err _ => simp at h | Ok p2 =>
  obtain ⟨l3, hl3, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl3, hrl3, h⟩ := bind_ok_inv _ _ _ h; cases rl3 with | Err _ => simp at h | Ok p3 =>
  obtain ⟨l4, hl4, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl4, hrl4, h⟩ := bind_ok_inv _ _ _ h; cases rl4 with | Err _ => simp at h | Ok p4 =>
  obtain ⟨l5, hl5, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl5, hrl5, h⟩ := bind_ok_inv _ _ _ h; cases rl5 with | Err _ => simp at h | Ok p5 =>
  obtain ⟨l6, hl6, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl6, hrl6, h⟩ := bind_ok_inv _ _ _ h; cases rl6 with | Err _ => simp at h | Ok p6 =>
  obtain ⟨l7, hl7, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl7, hrl7, h⟩ := bind_ok_inv _ _ _ h; cases rl7 with | Err _ => simp at h | Ok p7 =>
  have hPlanEq := core.result.Result.Ok.inj (Result.ok_injective h)
  have hExpEq : plan.expected_master = expM := by rw [← hPlanEq]
  rw [hExpEq]
  refine ⟨⟨a0, prep0, hA0, plan_fresh_program_pda_key_eq eqRow a0 pool expM _ prep0 hr0Ok, hr0Ok⟩, ?_⟩
  intro ⟨idx, hIdx⟩
  interval_cases idx
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l0 0#u8 p0 hrl0
    exact ⟨l0, e, p, by rw [← hwAdd 0 (by decide)]; exact hl0, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l1 1#u8 p1 hrl1
    exact ⟨l1, e, p, by rw [← hwAdd 1 (by decide)]; exact hl1, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l2 2#u8 p2 hrl2
    exact ⟨l2, e, p, by rw [← hwAdd 2 (by decide)]; exact hl2, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l3 3#u8 p3 hrl3
    exact ⟨l3, e, p, by rw [← hwAdd 3 (by decide)]; exact hl3, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l4 4#u8 p4 hrl4
    exact ⟨l4, e, p, by rw [← hwAdd 4 (by decide)]; exact hl4, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l5 5#u8 p5 hrl5
    exact ⟨l5, e, p, by rw [← hwAdd 5 (by decide)]; exact hl5, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l6 6#u8 p6 hrl6
    exact ⟨l6, e, p, by rw [← hwAdd 6 (by decide)]; exact hl6, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l7 7#u8 p7 hrl7
    exact ⟨l7, e, p, by rw [← hwAdd 7 (by decide)]; exact hl7, hp⟩

/-- Extract master key equality and all 9 `plan_fresh_program_pda` obligations from
`pair_forest.plan_native_initialize_accounts_v1` (Native SOL `AS8I`). -/
theorem plan_initialize_native_extract
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (plan : pair_forest.InitializePlanV1)
    (h : pair_forest.plan_native_initialize_accounts_v1 pool accounts rent = .ok (.Ok plan)) :
    (∃ a0 prep0, Slice.index_usize accounts 0#usize = .ok a0 ∧ a0.key = plan.expected_master ∧
      processor.plan_fresh_program_pda a0 pool plan.expected_master
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = .ok (.Ok prep0)) ∧
    (∀ i : Fin 8, ∃ ai expL prepL,
      Slice.index_usize accounts (Usize.ofNatCore (1 + i.val) (by scalar_tac)) = .ok ai ∧
      processor.plan_fresh_program_pda ai pool expL 768#usize = .ok (.Ok prepL)) := by
  unfold pair_forest.plan_native_initialize_accounts_v1
    pair_forest.FOREST_MASTER_ACCOUNT_INDEX pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX at h
  obtain ⟨a0, hA0, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨expM, mbmp⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r0, hr0, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf0, hcf0, h⟩ := bind_ok_inv _ _ _ h
  cases cf0 with | Break res => exact False.elim (from_residual_not_ok _ _ _ h) | Continue prep0 =>
  have hr0Ok : processor.plan_fresh_program_pda a0 pool expM
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = .ok (.Ok prep0) := by
    rw [← try_branch_continue_inv r0 prep0 hcf0]; exact hr0
  obtain ⟨rV, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cfV, _, h⟩ := bind_ok_inv _ _ _ h
  cases cfV with | Break res => exact False.elim (from_residual_not_ok _ _ _ h) | Continue _ =>
  simp only [lift, bind_ok] at h
  have hwAdd := wrapping_add_1_k
  obtain ⟨l0, hl0, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl0, hrl0, h⟩ := bind_ok_inv _ _ _ h; cases rl0 with | Err _ => simp at h | Ok p0 =>
  obtain ⟨l1, hl1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl1, hrl1, h⟩ := bind_ok_inv _ _ _ h; cases rl1 with | Err _ => simp at h | Ok p1 =>
  obtain ⟨l2, hl2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl2, hrl2, h⟩ := bind_ok_inv _ _ _ h; cases rl2 with | Err _ => simp at h | Ok p2 =>
  obtain ⟨l3, hl3, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl3, hrl3, h⟩ := bind_ok_inv _ _ _ h; cases rl3 with | Err _ => simp at h | Ok p3 =>
  obtain ⟨l4, hl4, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl4, hrl4, h⟩ := bind_ok_inv _ _ _ h; cases rl4 with | Err _ => simp at h | Ok p4 =>
  obtain ⟨l5, hl5, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl5, hrl5, h⟩ := bind_ok_inv _ _ _ h; cases rl5 with | Err _ => simp at h | Ok p5 =>
  obtain ⟨l6, hl6, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl6, hrl6, h⟩ := bind_ok_inv _ _ _ h; cases rl6 with | Err _ => simp at h | Ok p6 =>
  obtain ⟨l7, hl7, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rl7, hrl7, h⟩ := bind_ok_inv _ _ _ h; cases rl7 with | Err _ => simp at h | Ok p7 =>
  have hPlanEq := core.result.Result.Ok.inj (Result.ok_injective h)
  have hExpEq : plan.expected_master = expM := by rw [← hPlanEq]
  rw [hExpEq]
  refine ⟨⟨a0, prep0, hA0, plan_fresh_program_pda_key_eq eqRow a0 pool expM _ prep0 hr0Ok, hr0Ok⟩, ?_⟩
  intro ⟨idx, hIdx⟩
  interval_cases idx
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l0 0#u8 p0 hrl0
    exact ⟨l0, e, p, by rw [← hwAdd 0 (by decide)]; exact hl0, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l1 1#u8 p1 hrl1
    exact ⟨l1, e, p, by rw [← hwAdd 1 (by decide)]; exact hl1, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l2 2#u8 p2 hrl2
    exact ⟨l2, e, p, by rw [← hwAdd 2 (by decide)]; exact hl2, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l3 3#u8 p3 hrl3
    exact ⟨l3, e, p, by rw [← hwAdd 3 (by decide)]; exact hl3, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l4 4#u8 p4 hrl4
    exact ⟨l4, e, p, by rw [← hwAdd 4 (by decide)]; exact hl4, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l5 5#u8 p5 hrl5
    exact ⟨l5, e, p, by rw [← hwAdd 5 (by decide)]; exact hl5, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l6 6#u8 p6 hrl6
    exact ⟨l6, e, p, by rw [← hwAdd 6 (by decide)]; exact hl6, hp⟩
  · obtain ⟨e, p, hp⟩ := plan_initialize_lane_fresh pool expM l7 7#u8 p7 hrl7
    exact ⟨l7, e, p, by rw [← hwAdd 7 (by decide)]; exact hl7, hp⟩

/-- Extract deposit inputs (`accounts[0]`, `accounts[1]`, `commitment`, `laneId < 8`, `leaf`,
`CanonicalWords11 leaf`, `LaneAccountDecodesAs`, `next_leaf_index < 2^20`, `prepare_deposit_append_v1`)
from `pair_forest.load_deposit_inputs_v1`. -/
theorem deposit_load_extract
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (root : Execution21) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (inputs : pair_forest.DepositInputsV1)
    (hLoad : pair_forest.load_deposit_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    ∃ (a0 a1 : solana_account_info.AccountInfo) (maBytes : Array U8 32#usize)
      (commitment leaf : Digest12) (laneId : U8)
      (drv : deposit.DepositRequestV1),
      Slice.index_usize accounts 0#usize = .ok a0 ∧
      Slice.index_usize accounts 1#usize = .ok a1 ∧
      pair_forest.decode_pair_forest_deposit_instruction_v1 data = .ok (.Ok drv) ∧
      solana_pubkey.Pubkey.to_bytes a0.key = .ok maBytes ∧
      aspis_statement.pool_v1.format.pool_v1_note_commitment drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt = .ok commitment ∧
      aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment = .ok (.Ok laneId) ∧
      laneId.val < 8 ∧
      (root.pre a1.key).copied_owner = pool ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
        (root.pre a1.key).copied_data.deref EmptyTable = .ok (.Ok inputs.lane) ∧
      inputs.lane.master = maBytes ∧
      inputs.lane.lane_id = laneId ∧
      inputs.lane.tree.next_leaf_index.val < 2 ^ 20 ∧
      (∃ w, aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok w) ∧
            aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest w = .ok (.Ok leaf)) ∧
      CanonicalWords11 leaf ∧
      pair_forest.prepare_deposit_append_v1 inputs.lane laneId leaf = .ok (.Ok (inputs.append, inputs.next_lane_image)) := by
  unfold pair_forest.load_deposit_inputs_v1
    pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX
    pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX
    pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX at hLoad
  obtain ⟨r0, hr0, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨r1, hr1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf0, hcf0, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf0 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue drv =>
  have hDrv : pair_forest.decode_pair_forest_deposit_instruction_v1 data = .ok (.Ok drv) := by
    have h4 := try_branch_continue_inv r1 drv hcf0
    have h3 := map_err_ok_inv _ r0 () drv (hr1.trans (congrArg Result.ok h4))
    rw [← h3]; exact hr0
  change (if Slice.len accounts ≤ 0#usize then _ else _) = _ at hLoad
  by_cases hC0 : Slice.len accounts ≤ 0#usize
  · rw [if_pos hC0] at hLoad; obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; simp at hLoad
  · rw [if_neg hC0] at hLoad
    obtain ⟨a0, hA0, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    change (if Slice.len accounts ≤ 1#usize then _ else _) = _ at hLoad
    by_cases hC1 : Slice.len accounts ≤ 1#usize
    · rw [if_pos hC1] at hLoad; obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; simp at hLoad
    · rw [if_neg hC1] at hLoad
      obtain ⟨a1, hA1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      change (if Slice.len accounts ≤ 2#usize then _ else _) = _ at hLoad
      by_cases hC2 : Slice.len accounts ≤ 2#usize
      · rw [if_pos hC2] at hLoad; obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; simp at hLoad
      · rw [if_neg hC2] at hLoad
        obtain ⟨r2, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨cf1, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        cases cf1 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue mVal =>
        obtain ⟨commitment, hComm, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨r3, hr3, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨r4, hr4, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨cf2, hcf2, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        cases cf2 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue laneId =>
        have hr3Ok : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment = .ok (.Ok laneId) := by
          have h4 := try_branch_continue_inv r4 laneId hcf2
          have h3 := map_err_ok_inv _ r3 () laneId (hr4.trans (congrArg Result.ok h4))
          rw [← h3]; exact hr3
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨i5, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        by_cases hI5 : i5 = 0#u8
        · rw [if_pos hI5] at hLoad; obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; simp at hLoad
        · rw [if_neg hI5] at hLoad
          obtain ⟨r5, hr5, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          obtain ⟨cf3, hcf3, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          cases cf3 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue laneVal =>
          have hr5Ok : pair_forest.decode_deposit_lane_box_v1 pool a0.key laneId a1 = .ok (.Ok laneVal) := by
            rw [← try_branch_continue_inv r5 laneVal hcf3]; exact hr5
          obtain ⟨cap, hCap, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          have hCapEq : cap = 1048576#u64 := Result.ok_injective (hCap.symm.trans pair_capacity_value3)
          subst hCapEq
          by_cases hGeCap : laneVal.tree.next_leaf_index ≥ 1048576#u64
          · rw [if_pos hGeCap] at hLoad; obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; simp at hLoad
          · rw [if_neg hGeCap] at hLoad
            have hCapLt : laneVal.tree.next_leaf_index.val < 2 ^ 20 := by
              simp only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq] at hGeCap; omega
            obtain ⟨r6, hr6, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            cases r6 with
            | Err _ =>
              obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; simp at hLoad
            | Ok witness =>
              obtain ⟨r7, hr7, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              cases r7 with
              | Err _ =>
                obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; simp at hLoad
              | Ok leaf =>
                have hSO : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok witness) := hr6
                have hLD : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest witness = .ok (.Ok leaf) := hr7
                obtain ⟨r9, hr9, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                obtain ⟨cf5, hcf5, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                cases cf5 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue pVal =>
                rcases pVal with ⟨appVal, imgVal⟩
                have hr9Ok : pair_forest.prepare_deposit_append_v1 laneVal laneId leaf = .ok (.Ok (appVal, imgVal)) := by
                  rw [← try_branch_continue_inv r9 (appVal, imgVal) hcf5]; exact hr9
                have hInEq := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                subst hInEq
                have hDecLaneBox : pair_forest.decode_lane_account pool a0.key laneId a1 true = .ok (.Ok laneVal) := by
                  unfold pair_forest.decode_deposit_lane_box_v1 at hr5Ok
                  obtain ⟨rL, hrL, hB⟩ := bind_ok_inv _ _ _ hr5Ok
                  obtain ⟨cfL, hcfL, hB⟩ := bind_ok_inv _ _ _ hB
                  cases cfL with | Break res => exact False.elim (from_residual_not_ok _ _ _ hB) | Continue v =>
                  have hvEq := core.result.Result.Ok.inj (Result.ok_injective hB); subst hvEq
                  rw [← try_branch_continue_inv rL v hcfL]; exact hrL
                have hDecLaneExtract :
                    (root.pre a1.key).copied_owner = pool ∧
                    aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
                      (root.pre a1.key).copied_data.deref EmptyTable = .ok (.Ok laneVal) ∧
                    ∃ maBytes, solana_pubkey.Pubkey.to_bytes a0.key = .ok maBytes ∧
                      laneVal.master = maBytes ∧ laneVal.lane_id = laneId := by
                  have hTail : ∀ (expKey : solana_pubkey.Pubkey) (expBump : U8),
                      (if a1.is_signer then do
                          let pe ← core.convert.IntoFrom.into
                            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                            error.PoolV1ProgramError.InvalidPoolStateAddress
                          Result.ok (core.result.Result.Err pe)
                       else do
                          let b ← core.cmp.PartialEq.ne.trait_default
                            solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a1.key expKey
                          if b then do
                            let pe ← core.convert.IntoFrom.into
                              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                              error.PoolV1ProgramError.InvalidPoolStateAddress
                            Result.ok (core.result.Result.Err pe)
                          else do
                            let (r3, _) ← solana_account_info.AccountInfo.try_borrow_data a1
                            match r3 with
                            | core.result.Result.Ok data => do
                              let s ← core.cell.Ref.Insts.CoreOpsDerefDeref.deref data
                              let a ← empty_roots.POOL_V1_PAIR_EMPTY_ROOTS
                              let r4 ← aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 s a
                              let r5 ← core.result.Result.map_err
                                pair_forest.decode_lane_account.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError
                                r4 ()
                              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
                              match cf3 with
                              | core.ops.control_flow.ControlFlow.Continue val2 => do
                                let a1b ← solana_pubkey.Pubkey.to_bytes a0.key
                                let b1 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val2.master a1b
                                if b1 then do
                                  let pe ← core.convert.IntoFrom.into
                                    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                                    error.PoolV1ProgramError.StateHistoryMismatch
                                  Result.ok (core.result.Result.Err pe)
                                else if val2.lane_id != laneId then do
                                  let pe ← core.convert.IntoFrom.into
                                    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                                    error.PoolV1ProgramError.StateHistoryMismatch
                                  Result.ok (core.result.Result.Err pe)
                                else if val2.bump != expBump then do
                                  let pe ← core.convert.IntoFrom.into
                                    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                                    error.PoolV1ProgramError.StateHistoryMismatch
                                  Result.ok (core.result.Result.Err pe)
                                else Result.ok (core.result.Result.Ok val2)
                              | core.ops.control_flow.ControlFlow.Break residual =>
                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                  aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
                                  solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                                  residual
                            | core.result.Result.Err err => Result.ok (core.result.Result.Err err)) = .ok (.Ok laneVal) →
                      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
                        (root.pre a1.key).copied_data.deref EmptyTable = .ok (.Ok laneVal) ∧
                      ∃ maBytes, solana_pubkey.Pubkey.to_bytes a0.key = .ok maBytes ∧
                        laneVal.master = maBytes ∧ laneVal.lane_id = laneId := by
                    intro expKey expBump hT
                    by_cases hSig : a1.is_signer = true
                    · rw [if_pos hSig] at hT; obtain ⟨_, _, hT⟩ := bind_ok_inv _ _ _ hT; simp at hT
                    · rw [if_neg hSig] at hT
                      obtain ⟨bNe, _, hT⟩ := bind_ok_inv _ _ _ hT
                      cases bNe with | true => obtain ⟨_, _, hT⟩ := bind_ok_inv _ _ _ hT; simp at hT | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hT
                      obtain ⟨⟨r3, _⟩, hBor, hT⟩ := bind_ok_inv _ _ _ hT
                      cases r3 with | Err _ => simp at hT | Ok ref =>
                      obtain ⟨sl, hDeref, hT⟩ := bind_ok_inv _ _ _ hT
                      obtain ⟨tbl, hTbl, hT⟩ := bind_ok_inv _ _ _ hT
                      obtain ⟨r4, hr4, hT⟩ := bind_ok_inv _ _ _ hT
                      obtain ⟨r5', hr5', hT⟩ := bind_ok_inv _ _ _ hT
                      obtain ⟨cf3', hcf3', hT⟩ := bind_ok_inv _ _ _ hT
                      cases cf3' with | Break res => exact False.elim (from_residual_not_ok _ _ _ hT) | Continue val2 =>
                      obtain ⟨maBytes, hToB, hT⟩ := bind_ok_inv _ _ _ hT
                      obtain ⟨b1, hb1, hT⟩ := bind_ok_inv _ _ _ hT
                      cases b1 with | true => obtain ⟨_, _, hT⟩ := bind_ok_inv _ _ _ hT; simp at hT | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hT
                      by_cases hLNe : (val2.lane_id != laneId) = true
                      · rw [if_pos hLNe] at hT; obtain ⟨_, _, hT⟩ := bind_ok_inv _ _ _ hT; simp at hT
                      · rw [if_neg hLNe] at hT
                        by_cases hBNe : (val2.bump != expBump) = true
                        · rw [if_pos hBNe] at hT; obtain ⟨_, _, hT⟩ := bind_ok_inv _ _ _ hT; simp at hT
                        · rw [if_neg hBNe] at hT
                          have hValEq := core.result.Result.Ok.inj (Result.ok_injective hT)
                          subst hValEq
                          have hSlEq : sl = (root.pre a1.key).copied_data.deref :=
                            (carried a1 ref _ sl hBor hDeref).trans (hEntryData 1#usize a1 hA1)
                          have hTblEq : tbl = EmptyTable := Result.ok_injective (hTbl.symm.trans pair_table_image3)
                          have hDecVal : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 sl tbl = .ok (.Ok val2) := by
                            have h1 := try_branch_continue_inv r5' val2 hcf3'
                            have h0 := map_err_ok_inv _ r4 () val2 (hr5'.trans (congrArg Result.ok h1))
                            rw [← h0]; exact hr4
                          rw [hSlEq, hTblEq] at hDecVal
                          have hM : val2.master = maBytes := by
                            simp only [core.array.equality.PartialEqArray.ne, byte_array_eq3, bind_tc_eq, bind_ok,
                              Result.ok.injEq, decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hb1
                            apply Aeneas.Std.Array.ext; exact hb1
                          have hLid : val2.lane_id = laneId :=
                            bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hLNe)
                          exact ⟨hDecVal, maBytes, hToB, hM, hLid⟩
                  unfold pair_forest.decode_lane_account at hDecLaneBox
                  obtain ⟨rReq, hrReq, hDecLaneBox⟩ := bind_ok_inv _ _ _ hDecLaneBox
                  obtain ⟨cfReq, hcfReq, hDecLaneBox⟩ := bind_ok_inv _ _ _ hDecLaneBox
                  cases cfReq with | Break res => exact False.elim (from_residual_not_ok _ _ _ hDecLaneBox) | Continue _ =>
                  have hOwnA1 : a1.owner = pool := by
                    have hReqOk : history.require_program_account a1 pool true = .ok (.Ok ()) := by
                      rw [← try_branch_continue_inv rReq () hcfReq]; exact hrReq
                    unfold history.require_program_account at hReqOk
                    obtain ⟨bO, hbO, hReqOk⟩ := bind_ok_inv _ _ _ hReqOk
                    cases bO with
                    | true => simp at hReqOk
                    | false =>
                      change core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a1.owner pool = .ok false at hbO
                      unfold core.cmp.PartialEq.ne.trait_default at hbO
                      change (do let be ← solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a1.owner pool; Result.ok (!be)) = .ok false at hbO
                      rw [eqRow a1.owner pool, bind_tc_ok] at hbO
                      have hDec : decide (a1.owner = pool) = true := by
                        have hEqB := Result.ok_injective hbO
                        cases hd : decide (a1.owner = pool)
                        · rw [hd] at hEqB; cases hEqB
                        · rfl
                      exact of_decide_eq_true hDec
                  have hOwn1 : (root.pre a1.key).copied_owner = pool :=
                    (hEntryOwner 1#usize a1 hA1).symm.trans hOwnA1
                  obtain ⟨_, _, hDecLaneBox⟩ := bind_ok_inv _ _ _ hDecLaneBox
                  obtain ⟨cf1, _, hDecLaneBox⟩ := bind_ok_inv _ _ _ hDecLaneBox
                  cases cf1 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hDecLaneBox) | Continue optBump =>
                  cases optBump with
                  | none =>
                    obtain ⟨_, _, hDecLaneBox⟩ := bind_ok_inv _ _ _ hDecLaneBox
                    obtain ⟨cf2, _, hDecLaneBox⟩ := bind_ok_inv _ _ _ hDecLaneBox
                    cases cf2 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hDecLaneBox) | Continue p =>
                    exact ⟨hOwn1, hTail p.1 p.2 hDecLaneBox⟩
                  | some bmp =>
                    obtain ⟨_, _, hDecLaneBox⟩ := bind_ok_inv _ _ _ hDecLaneBox
                    obtain ⟨cf2, _, hDecLaneBox⟩ := bind_ok_inv _ _ _ hDecLaneBox
                    cases cf2 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hDecLaneBox) | Continue bMatch =>
                    cases bMatch with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hDecLaneBox
                      obtain ⟨_, _, hDecLaneBox⟩ := bind_ok_inv _ _ _ hDecLaneBox
                      obtain ⟨cf3'', _, hDecLaneBox⟩ := bind_ok_inv _ _ _ hDecLaneBox
                      cases cf3'' with | Break res => exact False.elim (from_residual_not_ok _ _ _ hDecLaneBox) | Continue p =>
                      exact ⟨hOwn1, hTail p.1 p.2 hDecLaneBox⟩
                    | true =>
                      simp only [↓reduceIte] at hDecLaneBox
                      exact ⟨hOwn1, hTail a1.key bmp hDecLaneBox⟩
                obtain ⟨hOwn1, hDec1, maBytes, hToB, hMasterEq, hLidEq⟩ := hDecLaneExtract
                obtain ⟨hLidLt, _, _⟩ := decode_lane_field_bounds _ EmptyTable laneVal hDec1
                rw [hLidEq] at hLidLt
                have hLeafCanon := leaf_digest_canonical witness leaf hLD
                exact ⟨a0, a1, maBytes, commitment, leaf, laneId, drv, hA0, hA1, hDrv, hToB, hComm, hr3Ok, hLidLt,
                  hOwn1, hDec1, hMasterEq, hLidEq, hCapLt, ⟨witness, hSO, hLD⟩, hLeafCanon, hr9Ok⟩

/-- Extract page-account safety (`aiPage.key ≠ master`, `∀ i, aiPage.key ≠ laneKeys i`, and
`ExistingSamePage → len = 8256`) from `select_deposit_page_mode_v1`! -/
theorem deposit_page_safe_extract
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (before : PhysicalAccountState)
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots before)
    (accounts : Slice solana_account_info.AccountInfo)
    (la pa : solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (isNat : Bool)
    (mode : pair_forest.PairForestDepositPageModeV1) (tokStart expCnt : Usize)
    (wPageIdx : Usize)
    (hEntryOwner : EntryOwner8 accounts before)
    (hEntryData : ∀ i a, Slice.index_usize accounts i = .ok a → cellBytes a.data = (before a.key).copied_data.deref)
    (hPaIdx : Slice.index_usize accounts 2#usize = .ok pa)
    (hSel : pair_forest.select_deposit_page_mode_v1 pool accounts la pa inputs.lane inputs.append.root_sequence isNat =
      .ok (.Ok (mode, tokStart, expCnt)))
    (hWPage : (∀ prep b, mode = .FreshGenesis prep b → wPageIdx = 2#usize) ∧
              (∀ hdr, mode = .ExistingSamePage hdr → wPageIdx = 2#usize) ∧
              (∀ prep pn b, mode = .FreshRollover prep pn b → wPageIdx = 3#usize))
    (pageIdx : Usize) (pageWrite : pair_forest.RootPageWriteV1) (pageErr : error.PoolV1ProgramError)
    (aiPage : solana_account_info.AccountInfo)
    (hMode : pair_forest.deposit_page_write_v1 mode wPageIdx la.key inputs =
      .ok (pageIdx, pageWrite, pageErr))
    (hAiPage : Slice.index_usize accounts pageIdx = .ok aiPage) :
    (aiPage.key ≠ master ∧ ∀ i : Fin 8, aiPage.key ≠ laneKeys i) ∧
    (∀ app, pageWrite = .AppendOne app → (before aiPage.key).copied_owner = pool ∧ (before aiPage.key).copied_data.deref.val.length = 8256) ∧
    (∀ pref, pageWrite = .OneRootPrefix pref → (Array.to_slice pref).val[2]? = some 80#u8) ∧
    (∀ pref, pageWrite = .TwoRootPrefix pref → (Array.to_slice pref).val[2]? = some 80#u8) := by
  -- Helper: from `plan_fresh_program_pda ai pool exp 8256 = .ok (.Ok prep)`, `ai.key ≠ master ∧ ∀ i, ai.key ≠ laneKeys i`
  have hFreshSafe : ∀ (idx : Usize) (ai : solana_account_info.AccountInfo) (exp : solana_pubkey.Pubkey) (prep : processor.FreshPdaPreparationV1),
      Slice.index_usize accounts idx = .ok ai →
      processor.plan_fresh_program_pda ai pool exp 8256#usize = .ok (.Ok prep) →
      ai.key ≠ master ∧ ∀ i : Fin 8, ai.key ≠ laneKeys i := by
    intro idx ai exp prep hIdx hFr
    exact ⟨fun he => fresh_pda_not_pool_nonzero eqRow cellBytes carried before pool ai
        (hEntryOwner idx ai hIdx) (hEntryData idx ai hIdx) exp 8256#usize prep hFr (he ▸ hInv.masterPresent),
      fun i he => fresh_pda_not_pool_nonzero eqRow cellBytes carried before pool ai
        (hEntryOwner idx ai hIdx) (hEntryData idx ai hIdx) exp 8256#usize prep hFr (he ▸ poolTreeStateInv_lane_nonzero hInv i)⟩
  -- Helper: from `validate_lane_current_page pool la pa inputs.lane true none = .ok (.Ok hdr)`, `pa` has len 8256
  have hValSafe : ∀ (hdr : history.RootPageHeaderV1),
      pair_forest.validate_lane_current_page pool la pa inputs.lane true none = .ok (.Ok hdr) →
      (pa.key ≠ master ∧ ∀ i : Fin 8, pa.key ≠ laneKeys i) ∧
      ((before pa.key).copied_owner = pool ∧ (before pa.key).copied_data.deref.val.length = 8256) := by
    intro hdr hVal
    obtain ⟨hOwn, hLen⟩ := validate_lane_current_page_owner_and_len eqRow cellBytes carried before
      pool la pa inputs.lane true none (hEntryOwner 2#usize pa hPaIdx) (hEntryData 2#usize pa hPaIdx) hdr hVal
    exact ⟨⟨fun he => by rw [he, hInv.masterLen] at hLen; omega,
            fun i he => by have := poolTreeStateInv_lane_len hInv i; rw [he, this] at hLen; omega⟩,
           ⟨hOwn, hLen⟩⟩
  -- Extract the exact `select_deposit_page_mode_v1` validation for each constructor of `mode`
  have hSelBranch :
      (∀ prep b, mode = .FreshGenesis prep b →
        ∃ exp, processor.plan_fresh_program_pda pa pool exp 8256#usize = .ok (.Ok prep)) ∧
      (∀ hdr, mode = .ExistingSamePage hdr →
        pair_forest.validate_lane_current_page pool la pa inputs.lane true none = .ok (.Ok hdr)) ∧
      (∀ prep pn b, mode = .FreshRollover prep pn b →
        ∃ a3 exp, Slice.index_usize accounts 3#usize = .ok a3 ∧
          processor.plan_fresh_program_pda a3 pool exp 8256#usize = .ok (.Ok prep)) := by
    unfold pair_forest.select_deposit_page_mode_v1 at hSel
    rw [page_bytes_const_8256] at hSel
    simp only [bind_ok] at hSel
    trace_steps hSel
    all_goals
      have hEq := core.result.Result.Ok.inj (Result.ok_injective hSel)
      have hM : mode = _ := (congrArg Prod.fst hEq).symm
      subst hM
      refine ⟨?_, ?_, ?_⟩
      · intro p b h; cases h <;> exact ⟨_, by assumption⟩
      · intro hdr h; cases h <;> assumption
      · intro p pn b h; cases h <;> exact ⟨_, _, by assumption, by assumption⟩
  cases hM : mode with
  | FreshGenesis prep b =>
    rw [hM, hWPage.1 prep b hM] at hMode
    unfold pair_forest.deposit_page_write_v1 at hMode
    obtain ⟨pref, hPref, hMode⟩ := bind_ok_inv _ _ _ hMode
    rcases Prod.mk.inj (Result.ok_injective hMode) with ⟨hPI, hRest⟩
    rcases Prod.mk.inj hRest with ⟨hPW, _⟩
    subst hPI; subst hPW
    have hEqPa : aiPage = pa := Result.ok_injective (hAiPage.symm.trans hPaIdx)
    subst hEqPa
    obtain ⟨exp, hFr⟩ := hSelBranch.1 prep b hM
    refine ⟨hFreshSafe 2#usize aiPage exp prep hPaIdx hFr,
      (fun _ h => by cases h), (fun _ h => by cases h),
      (fun pref' h => by cases h; simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using prefix_two_byte2_80 _ _ _ pref hPref)⟩
  | ExistingSamePage hdr =>
    rw [hM, hWPage.2.1 hdr hM] at hMode
    unfold pair_forest.deposit_page_write_v1 at hMode
    obtain ⟨app, _, hMode⟩ := bind_ok_inv _ _ _ hMode
    rcases Prod.mk.inj (Result.ok_injective hMode) with ⟨hPI, hRest⟩
    rcases Prod.mk.inj hRest with ⟨hPW, _⟩
    subst hPI; subst hPW
    have hEqPa : aiPage = pa := Result.ok_injective (hAiPage.symm.trans hPaIdx)
    subst hEqPa
    obtain ⟨hNe, hOL⟩ := hValSafe hdr (hSelBranch.2.1 hdr hM)
    exact ⟨hNe, (fun _ _ => hOL), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | FreshRollover prep pn b =>
    rw [hM, hWPage.2.2 prep pn b hM] at hMode
    unfold pair_forest.deposit_page_write_v1 at hMode
    obtain ⟨pref, hPref, hMode⟩ := bind_ok_inv _ _ _ hMode
    rcases Prod.mk.inj (Result.ok_injective hMode) with ⟨hPI, hRest⟩
    rcases Prod.mk.inj hRest with ⟨hPW, _⟩
    subst hPI; subst hPW
    obtain ⟨a3, exp, hA3, hFr⟩ := hSelBranch.2.2 prep pn b hM
    have hEq3 : aiPage = a3 := Result.ok_injective (hAiPage.symm.trans hA3)
    subst hEq3
    refine ⟨hFreshSafe 3#usize aiPage exp prep hA3 hFr,
      (fun _ h => by cases h),
      (fun pref' h => by cases h; simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using prefix_one_byte2_80 _ _ _ _ pref hPref),
      (fun _ h => by cases h)⟩

/-- Extract `encode_master_magic` and checkpoint PDA freshness from
`pair_forest.plan_pair_forest_checkpoint_accounts_v1`. -/
theorem checkpoint_plan_magic_and_fresh
    (pool : solana_pubkey.Pubkey)
    (ma ca : solana_account_info.AccountInfo) (lanes : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (hPlan : pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool ma lanes ca = .ok (.Ok plan)) :
    HasNonzeroByte (Array.to_slice plan.next_master_image).val ∧
    (Array.to_slice plan.next_master_image).val[2]? = some 77#u8 ∧
    ∃ prep, processor.plan_fresh_program_pda ca pool plan.checkpoint
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES = .ok (.Ok prep) := by
  unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1 at hPlan
  by_cases hLNe : (Slice.len lanes != aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT) = true
  · rw [if_pos hLNe] at hPlan
    by_cases hLLt : Slice.len lanes < aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT
    · rw [if_pos hLLt] at hPlan; simp at hPlan
    · rw [if_neg hLLt] at hPlan; simp at hPlan
  · rw [if_neg hLNe] at hPlan
    obtain ⟨r0, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨cf0, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    cases cf0 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hPlan) | Continue _ =>
    obtain ⟨r1, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨cf1, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    cases cf1 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hPlan) | Continue _ =>
    obtain ⟨r2, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨cf2, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    cases cf2 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hPlan) | Continue _ =>
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨⟨expCk, _⟩, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨r3, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨r4, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨cf3, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    cases cf3 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hPlan) | Continue pStmt =>
    obtain ⟨r5, hr5, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨cf4, hcf4, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    cases cf4 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hPlan) | Continue prep =>
    have hFr : processor.plan_fresh_program_pda ca pool expCk
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES = .ok (.Ok prep) := by
      rw [← try_branch_continue_inv r5 prep hcf4]; exact hr5
    obtain ⟨r6, hr6, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨r7, hr7, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨cf5, hcf5, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    cases cf5 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hPlan) | Continue mImg =>
    have hEncM : aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 pStmt.next_master = .ok (.Ok mImg) := by
      have h7 := try_branch_continue_inv r7 mImg hcf5
      have h6 := map_err_ok_inv _ r6 () mImg (hr7.trans (congrArg Result.ok h7))
      rw [← h6]; exact hr6
    obtain ⟨r8, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨r9, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨cf6, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    cases cf6 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hPlan) | Continue ckImg =>
    have hEq := core.result.Result.Ok.inj (Result.ok_injective hPlan)
    subst hEq
    obtain ⟨hNz, hB2⟩ := encode_master_magic _ mImg hEncM
    exact ⟨hNz, hB2, prep, hFr⟩

/-- Extract `a0` (`accounts[0]`), `a2` (`accounts[2]`), `maBytes`, `inputs.output_lane < 8`,
and `LaneAccountDecodesAs pool maBytes inputs.output_lane root.pre a2.key inputs.lane` from
`pair_forest.load_terminal_inputs_v1`. -/
theorem terminal_load_lane_extract
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (root : Execution21) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (inputs : pair_forest.TerminalInputsV1)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    ∃ (a0 a1 a2 : solana_account_info.AccountInfo) (maBytes : Array U8 32#usize),
      Slice.index_usize accounts 0#usize = .ok a0 ∧
      Slice.index_usize accounts 1#usize = .ok a1 ∧
      Slice.index_usize accounts 2#usize = .ok a2 ∧
      solana_pubkey.Pubkey.to_bytes a0.key = .ok maBytes ∧
      inputs.output_lane.val < 8 ∧
      LaneAccountDecodes pool a0.key inputs.output_lane root.pre a2.key inputs.lane ∧
      HasMasterLaneHeader maBytes (root.pre a2.key).copied_data.deref ∧
      terminalPoolBytes inputs.request = maBytes := by
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨r0, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf0, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf0 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue p0 =>
  rcases p0 with ⟨reqBytes, hints⟩
  obtain ⟨r1, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf1, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf1 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue req =>
  obtain ⟨bEmp, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases bEmp with | true => simp at hLoad | false =>
  obtain ⟨a0, hA0, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  have hNotC1 : ¬ Slice.len accounts ≤ 1#usize := by
    intro hC1; rw [if_pos hC1] at hLoad; simp at hLoad
  rw [if_neg hNotC1] at hLoad
  obtain ⟨a1, hA1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  have hNotC2 : ¬ Slice.len accounts ≤ 2#usize := by
    intro hC2; rw [if_pos hC2] at hLoad; simp at hLoad
  rw [if_neg hNotC2] at hLoad
  obtain ⟨a2, hA2, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨r2, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf2, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf2 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue mVal =>
  obtain ⟨r3, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf3, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf3 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue ckVal =>
  obtain ⟨nullif, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨r4, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨r5, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf4, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf4 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue outLane =>
  obtain ⟨r6, hr6, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf5, hcf5, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf5 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue laneVal =>
  have hDecLaneBox : pair_forest.decode_lane_account_from_program_invariant_v1 pool a0.key outLane a2 true = .ok (.Ok laneVal) := by
    have hBox : pair_forest.decode_terminal_lane_box_v1 pool a0.key outLane a2 = .ok (.Ok laneVal) := by
      rw [← try_branch_continue_inv r6 laneVal hcf5]; exact hr6
    unfold pair_forest.decode_terminal_lane_box_v1 at hBox
    obtain ⟨rL, hrL, hB⟩ := bind_ok_inv _ _ _ hBox
    obtain ⟨cfL, hcfL, hB⟩ := bind_ok_inv _ _ _ hB
    cases cfL with | Break res => exact False.elim (from_residual_not_ok _ _ _ hB) | Continue v =>
    have hvEq := core.result.Result.Ok.inj (Result.ok_injective hB); subst hvEq
    rw [← try_branch_continue_inv rL v hcfL]; exact hrL
  obtain ⟨r7, hr7, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf6, hcf6, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf6 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hLoad) | Continue _ =>
  have hValReq : pair_forest.validate_pair_forest_request_accounts_v1 pool a0 a1 a2 mVal ckVal laneVal req = .ok (.Ok ()) := by
    rw [← try_branch_continue_inv r7 () hcf6]; exact hr7
  have hLaneDecInv : LaneAccountDecodes pool a0.key outLane root.pre a2.key laneVal :=
    AspisE2E.CheckpointRoots.decode_lane_account_extract eqRow cellBytes carried root.pre pool a0.key outLane a2 true
      (hEntryOwner 2#usize a2 hA2) (hEntryData 2#usize a2 hA2) laneVal hDecLaneBox
  obtain ⟨hOwn2, bmp, hDecInvBytes⟩ := hLaneDecInv
  have hIteErr : ∀ {α : Type} {c : Prop} [Decidable c] {e : error.PoolV1ProgramError}
      {t : Result (core.result.Result α solana_program_error.ProgramError)} {x : α},
      (if c then do
        let pe ← core.convert.IntoFrom.into
          solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError e
        Result.ok (core.result.Result.Err pe)
      else t) = .ok (.Ok x) → ¬ c ∧ t = .ok (.Ok x) := by
    intro α c _ e t x h
    by_cases hc : c
    · rw [if_pos hc] at h; obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h; simp at h
    · rw [if_neg hc] at h; exact ⟨hc, h⟩
  obtain ⟨maBytes, hToB, hLidLt⟩ : ∃ mb, solana_pubkey.Pubkey.to_bytes a0.key = .ok mb ∧ outLane.val < 8 := by
    have hD := hDecInvBytes
    unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at hD
    dsimp only at hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨_, hD⟩ := hIteErr hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨b, _, hD⟩ := bind_ok_inv _ _ _ hD
    cases b with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨_, hD⟩ := hIteErr hD
    obtain ⟨i3, hi3, hD⟩ := bind_ok_inv _ _ _ hD
    try simp only [lift, bind_ok] at hD
    obtain ⟨hLidG, hD⟩ := hIteErr hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    try simp only [lift, bind_ok] at hD
    obtain ⟨_, hD⟩ := hIteErr hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    try simp only [lift, bind_ok] at hD
    obtain ⟨_, hD⟩ := hIteErr hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨b1, _, hD⟩ := bind_ok_inv _ _ _ hD
    cases b1 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨b2, _, hD⟩ := bind_ok_inv _ _ _ hD
    cases b2 with | false => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | true =>
    simp only [↓reduceIte] at hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨b3, _, hD⟩ := bind_ok_inv _ _ _ hD
    cases b3 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hD
    obtain ⟨mb, hmb, hD⟩ := bind_ok_inv _ _ _ hD
    obtain ⟨b4, _, hD⟩ := bind_ok_inv _ _ _ hD
    cases b4 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hD
    obtain ⟨hNotNe, _⟩ := hIteErr hD
    have hi3Eq : i3 = outLane := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hNotNe)
    subst i3
    have hOutLt : outLane.val < 8 := by
      unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT at hLidG
      have hCast : (core.convert.num.FromUsizeU8.from outLane).val = outLane.val := by
        simp [core.convert.num.FromUsizeU8.from_val_eq]
      simp only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq, hCast] at hLidG
      omega
    exact ⟨mb, hmb, hOutLt⟩
  obtain ⟨hHdr2, _, _⟩ :=
    hasMasterLaneHeader_of_decode_lane_inv _ a0.key maBytes outLane bmp laneVal hToB hDecInvBytes
  obtain ⟨_, _, _, hToB2⟩ := validate_request_anchor_extract pool a0 a1 a2 mVal ckVal laneVal req hValReq
  have hPoolEq : terminalPoolBytes req = maBytes := Result.ok_injective (hToB2.symm.trans hToB)
  have hFields : inputs.request = req ∧ inputs.lane = laneVal ∧ inputs.output_lane = outLane := by
    cases hPub : req.public with
    | PrivateTransfer _ =>
      rw [hPub] at hLoad
      obtain ⟨⟨fa, _⟩, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      obtain ⟨vl, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      split at hLoad; · simp at hLoad
      split at hLoad
      · have he := core.result.Result.Ok.inj (Result.ok_injective hLoad); subst he; exact ⟨rfl, rfl, rfl⟩
      · split at hLoad; · simp at hLoad
        split at hLoad; · simp at hLoad
        have he := core.result.Result.Ok.inj (Result.ok_injective hLoad); subst he; exact ⟨rfl, rfl, rfl⟩
    | Withdrawal _ =>
      rw [hPub] at hLoad
      obtain ⟨⟨fa, _⟩, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      obtain ⟨vl, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      split at hLoad; · simp at hLoad
      have he := core.result.Result.Ok.inj (Result.ok_injective hLoad); subst he; exact ⟨rfl, rfl, rfl⟩
  rcases hFields with ⟨hReqEq, hLaneEq, hOutEq⟩
  rw [hReqEq, hLaneEq, hOutEq]
  exact ⟨a0, a1, a2, maBytes, hA0, hA1, hA2, hToB, hLidLt, ⟨hOwn2, bmp, hDecInvBytes⟩, hHdr2, hPoolEq⟩

/-- Extract `result`, `nextLane`, `next_pair_forest_lane_v1`, and `encode_lane_from_authenticated_result_v1`
from `verifyTrace` (both `none` and `some index` checkpoint branches)! -/
theorem verifyTrace_extract_authenticated {R : Type}
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l1 l2 : List (Entry R))
    (hVer : verifyTrace pool accounts inputs layout slot () l1 = .ok ((.Ok verified, host1), l2)) :
    ∃ (result : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
      (nextLane : Lane12),
      pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated = .ok result ∧
      pair_forest.next_pair_forest_lane_v1 inputs.lane result = .ok (.Ok nextLane) ∧
      pair_forest.encode_lane_from_authenticated_result_v1 nextLane = .ok (.Ok verified.next_lane_image) := by
  have hNextBox : ∀ (res : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
      (img : Array U8 768#usize),
      pair_forest.next_lane_image_box_v1 inputs.lane res = .ok (.Ok img) →
      ∃ nextLane,
        pair_forest.next_pair_forest_lane_v1 inputs.lane res = .ok (.Ok nextLane) ∧
        pair_forest.encode_lane_from_authenticated_result_v1 nextLane = .ok (.Ok img) := by
    intro res img hB
    unfold pair_forest.next_lane_image_box_v1 at hB
    obtain ⟨r1, hr1, hB⟩ := bind_ok_inv _ _ _ hB
    obtain ⟨cf1, hcf1, hB⟩ := bind_ok_inv _ _ _ hB
    cases cf1 with | Break e => exact False.elim (from_residual_not_ok _ _ _ hB) | Continue nl =>
    have hNL : pair_forest.next_pair_forest_lane_v1 inputs.lane res = .ok (.Ok nl) := by
      rw [← try_branch_continue_inv r1 nl hcf1]; exact hr1
    obtain ⟨r2, hr2, hB⟩ := bind_ok_inv _ _ _ hB
    obtain ⟨cf2, hcf2, hB⟩ := bind_ok_inv _ _ _ hB
    cases cf2 with | Break e => exact False.elim (from_residual_not_ok _ _ _ hB) | Continue out =>
    have hOutEq := core.result.Result.Ok.inj (Result.ok_injective hB); subst hOutEq
    have hEnc : pair_forest.encode_lane_from_authenticated_result_v1 nl = .ok (.Ok out) := by
      rw [← try_branch_continue_inv r2 out hcf2]; exact hr2
    exact ⟨nl, hNL, hEnc⟩
  unfold verifyTrace at hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  cases hIdx : layout.verifier_checkpoint_index with
  | none =>
    rw [hIdx] at hVer; dsimp only at hVer
    obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨⟨r, h1⟩, l1', _, hVer⟩ := trace_bind_inv _ _ _ _ hVer
    obtain ⟨cf, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    cases cf with
    | Break res =>
      obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
      have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
      subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
    | Continue auth =>
      obtain ⟨res, hRes, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨cf1, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      cases cf1 with
      | Break e =>
        obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
        have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
        subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
      | Continue _ =>
        obtain ⟨r2, hr2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨cf2, hcf2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        cases cf2 with
        | Break e =>
          obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
          have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
          subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
        | Continue img =>
          have hImgBox : pair_forest.next_lane_image_box_v1 inputs.lane res = .ok (.Ok img) := by
            rw [← try_branch_continue_inv r2 img hcf2]; exact hr2
          obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨cf3, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          cases cf3 with
          | Break e =>
            obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
            subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
          | Continue rBytes =>
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hVEq := core.result.Result.Ok.inj (Prod.mk.inj hP).1
            subst hVEq
            obtain ⟨nl, hNL, hEnc⟩ := hNextBox res img hImgBox
            exact ⟨res, nl, hRes, hNL, hEnc⟩
  | some idx =>
    rw [hIdx] at hVer; dsimp only at hVer
    obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨⟨r, h1⟩, l1', _, hVer⟩ := trace_bind_inv _ _ _ _ hVer
    obtain ⟨cf, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    cases cf with
    | Break res =>
      obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
      have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
      subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
    | Continue auth =>
      obtain ⟨res, hRes, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨cf1, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      cases cf1 with
      | Break e =>
        obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
        have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
        subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
      | Continue _ =>
        obtain ⟨r2, hr2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨cf2, hcf2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        cases cf2 with
        | Break e =>
          obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
          have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
          subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
        | Continue img =>
          have hImgBox : pair_forest.next_lane_image_box_v1 inputs.lane res = .ok (.Ok img) := by
            rw [← try_branch_continue_inv r2 img hcf2]; exact hr2
          obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨cf3, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          cases cf3 with
          | Break e =>
            obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
            subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
          | Continue rBytes =>
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hVEq := core.result.Result.Ok.inj (Prod.mk.inj hP).1
            subst hVEq
            obtain ⟨nl, hNL, hEnc⟩ := hNextBox res img hImgBox
            exact ⟨res, nl, hRes, hNL, hEnc⟩

/-- Helper: `account_is_zeroed_program_page acc pool = .ok (.Ok true)` implies `acc` is Pool-owned
with ALL bytes equal to `0#u8` at `before` (using ONLY `eqRow`, `PoolBorrowCarried`, and
`page_bytes_are_zero_all_zero`)! -/
private theorem account_is_zeroed_program_page_all_zero
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState) (pool : solana_pubkey.Pubkey)
    (acc : solana_account_info.AccountInfo)
    (hOwn : acc.owner = (before acc.key).copied_owner)
    (hData : cellBytes acc.data = (before acc.key).copied_data.deref)
    (hZ : pair_forest.account_is_zeroed_program_page acc pool = .ok (.Ok true)) :
    (before acc.key).copied_owner = pool ∧
    ∀ x ∈ (before acc.key).copied_data.deref.val, x = 0#u8 := by
  unfold pair_forest.account_is_zeroed_program_page at hZ
  obtain ⟨bNe, hbNe, hZ⟩ := bind_ok_inv _ _ _ hZ
  cases bNe with
  | true => simp at hZ
  | false =>
    have hOwnerEq : acc.owner = pool := by
      simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default] at hbNe
      obtain ⟨bEq, hbEq, hbNe⟩ := bind_ok_inv _ _ _ hbNe
      rw [eqRow] at hbEq
      have hBEq : bEq = decide (acc.owner = pool) := (Result.ok_injective hbEq).symm
      subst hBEq
      have hNot := Result.ok_injective hbNe
      have hEqTrue : decide (acc.owner = pool) = true := by cases h : decide (acc.owner = pool) <;> simp_all
      exact of_decide_eq_true hEqTrue
    obtain ⟨dl, _, hZ⟩ := bind_ok_inv _ _ _ hZ
    rw [page_bytes_const_8256, bind_ok] at hZ
    split at hZ; · simp at hZ
    obtain ⟨⟨rB, rel⟩, hBor, hZ⟩ := bind_ok_inv _ _ _ hZ
    cases rB with
    | Err _ => simp at hZ
    | Ok ref =>
      obtain ⟨sl, hDeref, hZ⟩ := bind_ok_inv _ _ _ hZ
      obtain ⟨bZero, hbZero, hZ⟩ := bind_ok_inv _ _ _ hZ
      have hbT : bZero = true := core.result.Result.Ok.inj (Result.ok_injective hZ)
      subst hbT
      have hSlEq : sl = (before acc.key).copied_data.deref :=
        borrow_data_carried cellBytes carried before acc hData ref rel sl hBor hDeref
      rw [hSlEq] at hbZero
      exact ⟨hOwn.symm.trans hOwnerEq, page_bytes_are_zero_all_zero _ hbZero⟩

/-- For ALL 3 branches of `plan_pair_forest_spend_layout_v1` (`Genesis`, `SamePage`, `Rollover`):
- `Genesis` / `Rollover`: the written page account (`accounts[3]` or `accounts[4]`) is Pool-owned
  with ALL bytes equal to `0#u8` at `before` (so it can NEVER alias any `PoolNonzeroAccount` such
  as `master`, `laneKeys i`, or `a2`!);
- `SamePage hdr`: the written page account (`accounts[3]`) is Pool-owned with length `8256` at
  `before` (so it can NEVER alias `master` (384 B) or any lane (768 B), AND fits `AppendOne`!). -/
theorem spend_layout_page_owner_and_len
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (lane : Lane12)
    (withdrawal hasFee isNative : Bool) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (hEntryOwner : EntryOwner8 accounts before)
    (hEntryData : ∀ i a, Slice.index_usize accounts i = .ok a → cellBytes a.data = (before a.key).copied_data.deref)
    (hLayout : pair_forest.plan_pair_forest_spend_layout_v1 pool accounts lane withdrawal hasFee isNative hints =
      .ok (.Ok layout)) :
    (layout.page = .Genesis → ∃ pg, Slice.index_usize accounts 3#usize = .ok pg ∧
      (before pg.key).copied_owner = pool ∧ ∀ x ∈ (before pg.key).copied_data.deref.val, x = 0#u8) ∧
    (∀ hdr, layout.page = .SamePage hdr → ∃ pg, Slice.index_usize accounts 3#usize = .ok pg ∧
      (before pg.key).copied_owner = pool ∧ (before pg.key).copied_data.deref.val.length = 8256) ∧
    (∀ nextIdx pn, layout.page = .Rollover nextIdx pn → ∃ pg, Slice.index_usize accounts nextIdx = .ok pg ∧
      (before pg.key).copied_owner = pool ∧ ∀ x ∈ (before pg.key).copied_data.deref.val, x = 0#u8) := by
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at hLayout
  trace_steps hLayout
  all_goals
    have hEq := core.result.Result.Ok.inj (Result.ok_injective hLayout)
    subst hEq
    refine ⟨?_, ?_, ?_⟩
    · intro hP; cases hP <;>
      exact ⟨_, by assumption, account_is_zeroed_program_page_all_zero eqRow cellBytes carried before pool _
        (hEntryOwner 3#usize _ (by assumption)) (hEntryData 3#usize _ (by assumption)) (by assumption)⟩
    · intro hdr hP; cases hP <;>
      exact ⟨_, by assumption, validate_lane_current_page_owner_and_len eqRow cellBytes carried before pool _ _ lane true _
        (hEntryOwner 3#usize _ (by assumption)) (hEntryData 3#usize _ (by assumption)) _ (by assumption)⟩
    · intro nextIdx pn hP; cases hP <;>
      exact ⟨_, by assumption, account_is_zeroed_program_page_all_zero eqRow cellBytes carried before pool _
        (hEntryOwner 4#usize _ (by assumption)) (hEntryData 4#usize _ (by assumption)) (by assumption)⟩

/-- Extract marker-account isolation (`aiMk.key ≠ master`, `∀ i, aiMk.key ≠ laneKeys i`) and
wire magic byte 2 = `78#u8` (`'N'`) from `prepare_terminal_marker_v1`! -/
theorem prepare_terminal_marker_safe {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (before : PhysicalAccountState)
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots before)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (r0 r1 : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (aiMk : solana_account_info.AccountInfo)
    (hEntryOwner : EntryOwner8 accounts before)
    (hEntryData : ∀ i a, Slice.index_usize accounts i = .ok a → cellBytes a.data = (before a.key).copied_data.deref)
    (hPrep : pair_forest.prepare_terminal_marker_v1 inst pool accounts inputs rent r0 =
      .ok (.Ok (layout, marker, plan, feePlan, created), r1))
    (hAiMk : Slice.index_usize accounts layout.marker_index = .ok aiMk) :
    (aiMk.key ≠ master ∧ ∀ i : Fin 8, aiMk.key ≠ laneKeys i) ∧
    (Array.to_slice marker.encoded_marker).val[2]? = some 78#u8 := by
  -- Extract `plan_pair_forest_nullifier_marker_consumption_v1 pool aiMk rawMarker = .ok (.Ok planned)`
  -- and `marker.encoded_marker = planned.encoded_marker` (from `create_pair_forest_nullifier_marker_if_needed_v1`)!
  have hPlanMk : ∃ (rawMk : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
      (planned : nullifier.PlannedPairForestNullifierMarkerV1),
      nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool aiMk rawMk = .ok (.Ok planned) ∧
      marker.encoded_marker = planned.encoded_marker := by
    have hCreateEq : ∀ {inst' : processor.PoolCpiRuntimeV1 R} {s0 s1 : R} {pool' : solana_pubkey.Pubkey}
        {aiMa aiMk' aiP aiS : solana_account_info.AccountInfo} {seeds' : Slice (Slice U8)} {rent' : solana_rent.Rent}
        {pl' mk' : nullifier.PlannedPairForestNullifierMarkerV1} {cr' : Option Usize}
        {rRes : core.result.Result (nullifier.PlannedPairForestNullifierMarkerV1 × Option Usize) solana_program_error.ProgramError},
        processor.create_pair_forest_nullifier_marker_if_needed_v1 inst' s0 pool' aiMa seeds' aiMk' aiP aiS pl' rent' =
          .ok (rRes, s1) →
        core.result.Result.Insts.CoreOpsTry.branch rRes = .ok (.Continue (mk', cr')) →
        mk'.encoded_marker = pl'.encoded_marker := by
      intro _ _ _ _ _ _ _ _ _ _ pl' mk' cr' rRes hC hBr
      have hResOk : rRes = .Ok (mk', cr') := try_branch_continue_inv rRes (mk', cr') hBr
      subst hResOk
      unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at hC
      obtain ⟨_, _, hC⟩ := bind_ok_inv _ _ _ hC
      obtain ⟨b, _, hC⟩ := bind_ok_inv _ _ _ hC
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hC
        obtain ⟨_, _, hC⟩ := bind_ok_inv _ _ _ hC
        obtain ⟨cf0, _, hC⟩ := bind_ok_inv _ _ _ hC
        cases cf0 with | Break res => obtain ⟨_, hFR, hC⟩ := bind_ok_inv _ _ _ hC; have hOk := (Prod.mk.inj (Result.ok_injective hC)).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR) | Continue _ =>
        obtain ⟨b1, _, hC⟩ := bind_ok_inv _ _ _ hC
        cases b1 with | true => simp only [↓reduceIte] at hC; obtain ⟨_, _, hC⟩ := bind_ok_inv _ _ _ hC; cases (Prod.mk.inj (Result.ok_injective hC)).1 | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hC
        obtain ⟨_, _, hC⟩ := bind_ok_inv _ _ _ hC
        obtain ⟨b2, _, hC⟩ := bind_ok_inv _ _ _ hC
        cases b2 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hC; obtain ⟨_, _, hC⟩ := bind_ok_inv _ _ _ hC; cases (Prod.mk.inj (Result.ok_injective hC)).1 | true =>
        simp only [↓reduceIte] at hC
        have := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hC))
        have hm : mk' = pl' := (congrArg Prod.fst this).symm
        rw [hm]
      | true =>
        simp only [↓reduceIte] at hC
        obtain ⟨_, _, hC⟩ := bind_ok_inv _ _ _ hC
        obtain ⟨_, _, hC⟩ := bind_ok_inv _ _ _ hC
        obtain ⟨cf0, _, hC⟩ := bind_ok_inv _ _ _ hC
        cases cf0 with | Break res => obtain ⟨_, hFR, hC⟩ := bind_ok_inv _ _ _ hC; have hOk := (Prod.mk.inj (Result.ok_injective hC)).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR) | Continue _ =>
        obtain ⟨⟨r1, _⟩, _, hC⟩ := bind_ok_inv _ _ _ hC
        obtain ⟨cf1, _, hC⟩ := bind_ok_inv _ _ _ hC
        cases cf1 with | Break res => obtain ⟨_, hFR, hC⟩ := bind_ok_inv _ _ _ hC; have hOk := (Prod.mk.inj (Result.ok_injective hC)).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR) | Continue _ =>
        obtain ⟨_, _, hC⟩ := bind_ok_inv _ _ _ hC
        obtain ⟨cf2, _, hC⟩ := bind_ok_inv _ _ _ hC
        cases cf2 with | Break res => obtain ⟨_, hFR, hC⟩ := bind_ok_inv _ _ _ hC; have hOk := (Prod.mk.inj (Result.ok_injective hC)).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR) | Continue _ =>
        obtain ⟨b1, _, hC⟩ := bind_ok_inv _ _ _ hC
        cases b1 with | true => obtain ⟨_, _, hC⟩ := bind_ok_inv _ _ _ hC; cases (Prod.mk.inj (Result.ok_injective hC)).1 | false =>
        obtain ⟨b2, _, hC⟩ := bind_ok_inv _ _ _ hC
        cases b2 with | false => obtain ⟨_, _, hC⟩ := bind_ok_inv _ _ _ hC; cases (Prod.mk.inj (Result.ok_injective hC)).1 | true =>
        have := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hC))
        have hm : mk' = pl' := (congrArg Prod.fst this).symm
        rw [hm]
    unfold pair_forest.prepare_terminal_marker_v1 at hPrep
    obtain ⟨ai0, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨cf0, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    cases cf0 with | Break res => obtain ⟨_, hFR, hPrep⟩ := bind_ok_inv _ _ _ hPrep; have hOk := (Prod.mk.inj (Result.ok_injective hPrep)).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR) | Continue val0 =>
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨cf1, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    cases cf1 with | Break res => obtain ⟨_, hFR, hPrep⟩ := bind_ok_inv _ _ _ hPrep; have hOk := (Prod.mk.inj (Result.ok_injective hPrep)).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR) | Continue _ =>
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨cf2, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    cases cf2 with | Break res => obtain ⟨_, hFR, hPrep⟩ := bind_ok_inv _ _ _ hPrep; have hOk := (Prod.mk.inj (Result.ok_injective hPrep)).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR) | Continue _ =>
    obtain ⟨ai4, hAi4, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨r3, hr3, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨cf3, hcf3, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    cases cf3 with | Break res => obtain ⟨_, hFR, hPrep⟩ := bind_ok_inv _ _ _ hPrep; have hOk := (Prod.mk.inj (Result.ok_injective hPrep)).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR) | Continue planned =>
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨cf4, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    cases cf4 with | Break res => obtain ⟨_, hFR, hPrep⟩ := bind_ok_inv _ _ _ hPrep; have hOk := (Prod.mk.inj (Result.ok_injective hPrep)).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR) | Continue val2 =>
    obtain ⟨_, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨cf5, _, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    cases cf5 with | Break res => obtain ⟨_, hFR, hPrep⟩ := bind_ok_inv _ _ _ hPrep; have hOk := (Prod.mk.inj (Result.ok_injective hPrep)).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR) | Continue val3 =>
    simp only [Aeneas.Std.lift, bind_ok] at hPrep
    obtain ⟨⟨r6, rt1⟩, hr6, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    obtain ⟨cf6, hcf6, hPrep⟩ := bind_ok_inv _ _ _ hPrep
    cases cf6 with | Break res => obtain ⟨_, hFR, hPrep⟩ := bind_ok_inv _ _ _ hPrep; have hOk := (Prod.mk.inj (Result.ok_injective hPrep)).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR) | Continue val4 =>
    rcases val4 with ⟨mk4, cr4⟩
    have hOkEq := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hPrep)).1
    have hL0 : val0 = layout := (Prod.mk.inj hOkEq).1
    have hMk0 : mk4 = marker := (Prod.mk.inj (Prod.mk.inj hOkEq).2).1
    subst hL0; subst hMk0
    have hSameMk : aiMk = ai4 := Result.ok_injective (hAiMk.symm.trans hAi4)
    subst hSameMk
    exact ⟨_, planned, by rw [← try_branch_continue_inv r3 planned hcf3]; exact hr3, hCreateEq hr6 hcf6⟩
  obtain ⟨rawMk, planned, hCon, hEncEq⟩ := hPlanMk
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at hCon
  obtain ⟨rE, hrE, hCon⟩ := bind_ok_inv _ _ _ hCon
  obtain ⟨rE1, hrE1, hCon⟩ := bind_ok_inv _ _ _ hCon
  obtain ⟨cfE, hcfE, hCon⟩ := bind_ok_inv _ _ _ hCon
  cases cfE with | Break res => exact False.elim (from_residual_not_ok _ _ _ hCon) | Continue encBytes =>
  have hEncOk : aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker rawMk = .ok (.Ok encBytes) := by
    have h1 := try_branch_continue_inv rE1 encBytes hcfE
    have h0 := map_err_ok_inv _ rE () encBytes (hrE1.trans (congrArg Result.ok h1))
    rw [← h0]; exact hrE
  obtain ⟨_, _, hCon⟩ := bind_ok_inv _ _ _ hCon
  obtain ⟨_, _, hCon⟩ := bind_ok_inv _ _ _ hCon
  obtain ⟨rA, _, hCon⟩ := bind_ok_inv _ _ _ hCon
  obtain ⟨cfA, _, hCon⟩ := bind_ok_inv _ _ _ hCon
  cases cfA with | Break res => exact False.elim (from_residual_not_ok _ _ _ hCon) | Continue pairA =>
  rcases pairA with ⟨expA, seed⟩
  obtain ⟨bNe, _, hCon⟩ := bind_ok_inv _ _ _ hCon
  cases bNe with | true => obtain ⟨_, _, hCon⟩ := bind_ok_inv _ _ _ hCon; simp at hCon | false =>
  obtain ⟨bEqP, _, hCon⟩ := bind_ok_inv _ _ _ hCon
  cases bEqP with | true => obtain ⟨_, _, hCon⟩ := bind_ok_inv _ _ _ hCon; simp at hCon | false =>
  obtain ⟨rCl, hrCl, hCon⟩ := bind_ok_inv _ _ _ hCon
  obtain ⟨cfCl, hcfCl, hCon⟩ := bind_ok_inv _ _ _ hCon
  cases cfCl with | Break res => exact False.elim (from_residual_not_ok _ _ _ hCon) | Continue prepVal =>
  have hClOk : nullifier.classify_nullifier_marker_account_v1 pool aiMk = .ok (.Ok prepVal) := by
    rw [← try_branch_continue_inv rCl prepVal hcfCl]; exact hrCl
  have hPlEq := core.result.Result.Ok.inj (Result.ok_injective hCon)
  subst hPlEq
  -- Byte 2 = `78#u8` from `AspisStateRawMarkerWire8.encode_wire8`!
  have hWire := encode_wire8 rawMk (encode_validated8 rawMk encBytes hEncOk)
  have hEncWire : encBytes = wire8 rawMk := core.result.Result.Ok.inj (Result.ok_injective (hEncOk.symm.trans hWire))
  have hByte78 : (Array.to_slice marker.encoded_marker).val[2]? = some 78#u8 := by
    rw [hEncEq, hEncWire]
    have hValW : (Array.to_slice (wire8 rawMk)).val =
        ([65#u8, 83#u8, 78#u8, 77#u8, 1#u8, tag8 rawMk.transition_kind, 1#u8, 0#u8] ++
          rawMk.pool.val ++ rawMk.deployment_domain.val ++ (digestEncoderBytes rawMk.nullifier).val ++
          (core.num.U64.to_le_bytes rawMk.retained_anchor_sequence).val ++
          (digestEncoderBytes rawMk.retained_anchor_root).val ++
          rawMk.verifier_profile.val ++ rawMk.verifier_release.val) := by
      unfold wire8
      simp [Array.to_slice]
    rw [hValW]; rfl
  -- `aiMk.key ≠ master ∧ ∀ i, aiMk.key ≠ laneKeys i` from `classify_nullifier_marker_account_v1`!
  have hMkNotTarget : aiMk.key ≠ master ∧ ∀ i : Fin 8, aiMk.key ≠ laneKeys i := by
    unfold nullifier.classify_nullifier_marker_account_v1 at hClOk
    split at hClOk; · obtain ⟨_, _, hClOk⟩ := bind_ok_inv _ _ _ hClOk; simp at hClOk
    split at hClOk; · obtain ⟨_, _, hClOk⟩ := bind_ok_inv _ _ _ hClOk; simp at hClOk
    split at hClOk
    · obtain ⟨bOwn, hbOwn, hClOk⟩ := bind_ok_inv _ _ _ hClOk
      rw [eqRow] at hbOwn
      have hBOwnEq : bOwn = decide (aiMk.owner = pool) := (Result.ok_injective hbOwn).symm
      subst hBOwnEq
      cases hDec : decide (aiMk.owner = pool) with
      | false =>
        have hNeOwn : (before aiMk.key).copied_owner ≠ pool := by
          rw [← hEntryOwner layout.marker_index aiMk hAiMk]
          exact of_decide_eq_false hDec
        exact ⟨fun he => hNeOwn (he ▸ hInv.masterPresent.1),
               fun i he => hNeOwn (he ▸ (poolTreeStateInv_lane_nonzero hInv i).1)⟩
      | true =>
        rw [hDec] at hClOk; simp only [↓reduceIte] at hClOk
        obtain ⟨⟨rB, rel⟩, hBor, hClOk⟩ := bind_ok_inv _ _ _ hClOk
        cases rB with
        | Err _ => simp at hClOk
        | Ok ref =>
          obtain ⟨sl, hDeref, hClOk⟩ := bind_ok_inv _ _ _ hClOk
          by_cases hLenNe : (Slice.len sl != aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES) = true
          · rw [if_pos hLenNe] at hClOk
            obtain ⟨_, _, hClOk⟩ := bind_ok_inv _ _ _ hClOk; simp at hClOk
          · have hSlEq : sl = (before aiMk.key).copied_data.deref :=
              borrow_data_carried cellBytes carried before aiMk
                (hEntryData layout.marker_index aiMk hAiMk) ref rel sl hBor hDeref
            have hF : (Slice.len sl != aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES) = false :=
              Bool.eq_false_iff.mpr hLenNe
            have hLen208 : (before aiMk.key).copied_data.deref.val.length = 208 := by
              have hEqU := bne_eq_false_iff_eq.mp hF
              have hv := congrArg UScalar.val hEqU
              rw [hSlEq] at hv
              simpa [Slice.len, aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES] using hv
            exact ⟨fun he => by rw [he, hInv.masterLen] at hLen208; omega,
                   fun i he => by have := poolTreeStateInv_lane_len hInv i; rw [he, this] at hLen208; omega⟩
    · obtain ⟨_, _, hClOk⟩ := bind_ok_inv _ _ _ hClOk; simp at hClOk
  exact ⟨hMkNotTarget, hByte78⟩

/-! ## 2. Handler & Step Preservation Lemmas for `PoolTreeStateInv` -/

/-- Direct, fast, heartbeat-free extraction of the common post-plan / post-CPI / write-log
structure from `initializeTrace` (covering both SPL and native initialize branches). -/
private theorem init_trace_extract
    (pool : solana_pubkey.Pubkey)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hPoolCpi : ∀ c, Entry.pool c ∈ log → (instruction c).program_id ≠ pool) :
    ∃ (plan : pair_forest.InitializePlanV1) (created : pair_forest.InitializeCreatedV1)
      (masterImg : Array U8 384#usize) (images : alloc.vec.Vec (Array U8 768#usize))
      (cpiLog writeLog : List (Entry Unit)),
      processor.require_unique_accounts accounts = .ok (.Ok ()) ∧
      (∃ a0 prep0, Slice.index_usize accounts 0#usize = .ok a0 ∧ a0.key = plan.expected_master ∧
        processor.plan_fresh_program_pda a0 pool plan.expected_master
          aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = .ok (.Ok prep0)) ∧
      (∀ i : Fin 8, ∃ ai expL prepL,
        Slice.index_usize accounts (Usize.ofNatCore (1 + i.val) (by scalar_tac)) = .ok ai ∧
        processor.plan_fresh_program_pda ai pool expL 768#usize = .ok (.Ok prepL)) ∧
      HasNonzeroByte (Array.to_slice masterImg).val ∧ (Array.to_slice masterImg).val[2]? = some 77#u8 ∧
      pair_forest.genesis_lane_images_v1 plan.expected_master plan.lane_bumps = .ok (.Ok images) ∧
      log = cpiLog ++ writeLog ∧
      (∀ e ∈ cpiLog, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool) ∧
      initializeWrites accounts created masterImg (alloc.vec.Vec.deref images) cpiLog = .ok (.Ok (), log) := by
  unfold initializeTrace at hSrc
  obtain ⟨b, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
  cases b with
  | true =>
    simp only [↓reduceIte] at hSrc
    obtain ⟨rDec, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cfDec, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cfDec with
    | Break _ =>
      dsimp only at hSrc
      obtain ⟨rFR, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1
      rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue val =>
      dsimp only at hSrc
      unfold nativeInitializeTrace at hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cf0, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cf0 with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      dsimp only at hSrc
      obtain ⟨rU, hrU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cfU, hcfU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cfU with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      have hUniq : processor.require_unique_accounts accounts = .ok (.Ok ()) := by
        rw [← try_branch_continue_inv rU () hcfU]; exact hrU
      dsimp only at hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cf2, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cf2 with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      dsimp only at hSrc
      obtain ⟨rPl, hrPl, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rPl with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok plan =>
      dsimp only at hSrc
      obtain ⟨rM, hrM, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rM with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok masterImg =>
      dsimp only at hSrc
      obtain ⟨rI, hrI, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rI with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok images =>
      dsimp only at hSrc
      obtain ⟨⟨rCr, rt1⟩, lCpi, hCr, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
      cases rCr with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok created =>
      dsimp only at hSrc
      obtain ⟨rZ, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rZ with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok _ =>
      dsimp only at hSrc
      obtain ⟨rW, lW, hW, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
      have hEnd := trace_pure_ok_inv _ _ _ _ hSrc
      have hRWOk : rW = .Ok () := (Prod.mk.inj hEnd.1).1
      have hLWEq : lW = log := hEnd.2
      subst hRWOk; subst lW
      unfold create_native_initialize_accounts_v1Trace at hCr
      obtain ⟨pre, _, hCpiEq⟩ := collect_inv _ Entry.pool [] lCpi _ _ hCr
      simp only [List.nil_append] at hCpiEq
      subst hCpiEq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, hLogSplit⟩ :=
        initializeWrites_exact_entries accounts created masterImg (alloc.vec.Vec.deref images) (pre.map Entry.pool) log hW
      obtain ⟨hMNz, hM2⟩ := forest_master_image_magic _ _ _ masterImg hrM
      obtain ⟨hP1, hP2⟩ := plan_initialize_native_extract eqRow pool accounts rent plan hrPl
      refine ⟨plan, created, masterImg, images, pre.map Entry.pool, _, hUniq, hP1, hP2, hMNz, hM2, hrI, hLogSplit, ?_, hW⟩
      intro e heMem; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp heMem
      exact ⟨c, rfl, hPoolCpi c (by rw [hLogSplit]; exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf0, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf0 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨rU, hrU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cfU, hcfU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cfU with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    have hUniq : processor.require_unique_accounts accounts = .ok (.Ok ()) := by
      rw [← try_branch_continue_inv rU () hcfU]; exact hrU
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf2, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf2 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue val =>
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf3, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf3 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf4, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf4 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf5, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf5 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨rPl, hrPl, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rPl with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok plan =>
    dsimp only at hSrc
    obtain ⟨rM, hrM, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rM with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok masterImg =>
    dsimp only at hSrc
    obtain ⟨rI, hrI, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rI with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok images =>
    dsimp only at hSrc
    obtain ⟨⟨rCr, rt1⟩, lCpi, hCr, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
    cases rCr with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok created =>
    dsimp only at hSrc
    obtain ⟨rZ, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rZ with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok _ =>
    dsimp only at hSrc
    obtain ⟨rW, lW, hW, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
    have hEnd := trace_pure_ok_inv _ _ _ _ hSrc
    have hRWOk : rW = .Ok () := (Prod.mk.inj hEnd.1).1
    have hLWEq : lW = log := hEnd.2
    subst hRWOk; subst lW
    unfold create_initialize_accounts_v1Trace at hCr
    obtain ⟨pre, _, hCpiEq⟩ := collect_inv _ Entry.pool [] lCpi _ _ hCr
    simp only [List.nil_append] at hCpiEq
    subst hCpiEq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, hLogSplit⟩ :=
      initializeWrites_exact_entries accounts created masterImg (alloc.vec.Vec.deref images) (pre.map Entry.pool) log hW
    obtain ⟨hMNz, hM2⟩ := forest_master_image_magic _ _ _ masterImg hrM
    obtain ⟨hP1, hP2⟩ := plan_initialize_spl_extract eqRow pool accounts plan hrPl
    refine ⟨plan, created, masterImg, images, pre.map Entry.pool, _, hUniq, hP1, hP2, hMNz, hM2, hrI, hLogSplit, ?_, hW⟩
    intro e heMem; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp heMem
    exact ⟨c, rfl, hPoolCpi c (by rw [hLogSplit]; exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))⟩

/-- Factor out the 9-write final-state projection (master + 8 distinct lanes + all other keys)
so `initialize_establishes_tree_inv` stays compact and well below the default 200k heartbeat cap. -/
private theorem nine_writes_final_state
    (pool master : solana_pubkey.Pubkey)
    (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (a0 l0 l1 l2 l3 l4 l5 l6 l7 : solana_account_info.AccountInfo)
    (masterImg : Array U8 384#usize) (im0 im1 im2 im3 im4 im5 im6 im7 : Array U8 768#usize)
    (sMid : PhysicalAccountState)
    (hA0Key : a0.key = master)
    (laneAcc : Fin 8 → solana_account_info.AccountInfo)
    (laneImg : Fin 8 → Array U8 768#usize)
    (hAcc0 : laneAcc ⟨0, by decide⟩ = l0) (hAcc1 : laneAcc ⟨1, by decide⟩ = l1)
    (hAcc2 : laneAcc ⟨2, by decide⟩ = l2) (hAcc3 : laneAcc ⟨3, by decide⟩ = l3)
    (hAcc4 : laneAcc ⟨4, by decide⟩ = l4) (hAcc5 : laneAcc ⟨5, by decide⟩ = l5)
    (hAcc6 : laneAcc ⟨6, by decide⟩ = l6) (hAcc7 : laneAcc ⟨7, by decide⟩ = l7)
    (hImg0 : laneImg ⟨0, by decide⟩ = im0) (hImg1 : laneImg ⟨1, by decide⟩ = im1)
    (hImg2 : laneImg ⟨2, by decide⟩ = im2) (hImg3 : laneImg ⟨3, by decide⟩ = im3)
    (hImg4 : laneImg ⟨4, by decide⟩ = im4) (hImg5 : laneImg ⟨5, by decide⟩ = im5)
    (hImg6 : laneImg ⟨6, by decide⟩ = im6) (hImg7 : laneImg ⟨7, by decide⟩ = im7)
    (hDistinctLanes : ∀ i j : Fin 8, (laneAcc i).key = (laneAcc j).key → i = j)
    (hDistinctMaster : ∀ i : Fin 8, (laneAcc i).key ≠ master)
    (hMidM : (sMid master).copied_owner = pool ∧ (sMid master).copied_data.deref.val.length = 384)
    (hMidL : ∀ i : Fin 8, (sMid (laneAcc i).key).copied_owner = pool ∧ (sMid (laneAcc i).key).copied_data.deref.val.length = 768)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 : PhysicalAccountState)
    (hs0 : s0 = w a0 0#usize 384#usize (Array.to_slice masterImg) sMid)
    (hs1 : s1 = w l0 0#usize 768#usize (Array.to_slice im0) s0)
    (hs2 : s2 = w l1 0#usize 768#usize (Array.to_slice im1) s1)
    (hs3 : s3 = w l2 0#usize 768#usize (Array.to_slice im2) s2)
    (hs4 : s4 = w l3 0#usize 768#usize (Array.to_slice im3) s3)
    (hs5 : s5 = w l4 0#usize 768#usize (Array.to_slice im4) s4)
    (hs6 : s6 = w l5 0#usize 768#usize (Array.to_slice im5) s5)
    (hs7 : s7 = w l6 0#usize 768#usize (Array.to_slice im6) s6)
    (hs8 : s8 = w l7 0#usize 768#usize (Array.to_slice im7) s7)
    (hb0 : (384#usize).val ≤ (sMid a0.key).copied_data.deref.val.length)
    (hb1 : (768#usize).val ≤ (s0 l0.key).copied_data.deref.val.length)
    (hb2 : (768#usize).val ≤ (s1 l1.key).copied_data.deref.val.length)
    (hb3 : (768#usize).val ≤ (s2 l2.key).copied_data.deref.val.length)
    (hb4 : (768#usize).val ≤ (s3 l3.key).copied_data.deref.val.length)
    (hb5 : (768#usize).val ≤ (s4 l4.key).copied_data.deref.val.length)
    (hb6 : (768#usize).val ≤ (s5 l5.key).copied_data.deref.val.length)
    (hb7 : (768#usize).val ≤ (s6 l6.key).copied_data.deref.val.length)
    (hb8 : (768#usize).val ≤ (s7 l7.key).copied_data.deref.val.length)
    (hw0 : account_write.write_account_data_v1 a0 0#usize 384#usize (Array.to_slice masterImg) = .ok (.Ok ()))
    (hw1 : account_write.write_account_data_v1 l0 0#usize 768#usize (Array.to_slice im0) = .ok (.Ok ()))
    (hw2 : account_write.write_account_data_v1 l1 0#usize 768#usize (Array.to_slice im1) = .ok (.Ok ()))
    (hw3 : account_write.write_account_data_v1 l2 0#usize 768#usize (Array.to_slice im2) = .ok (.Ok ()))
    (hw4 : account_write.write_account_data_v1 l3 0#usize 768#usize (Array.to_slice im3) = .ok (.Ok ()))
    (hw5 : account_write.write_account_data_v1 l4 0#usize 768#usize (Array.to_slice im4) = .ok (.Ok ()))
    (hw6 : account_write.write_account_data_v1 l5 0#usize 768#usize (Array.to_slice im5) = .ok (.Ok ()))
    (hw7 : account_write.write_account_data_v1 l6 0#usize 768#usize (Array.to_slice im6) = .ok (.Ok ()))
    (hw8 : account_write.write_account_data_v1 l7 0#usize 768#usize (Array.to_slice im7) = .ok (.Ok ())) :
    ((s8 master).copied_owner = pool ∧ (s8 master).copied_data.deref = Array.to_slice masterImg) ∧
    (∀ i : Fin 8, (s8 (laneAcc i).key).copied_owner = pool ∧ (s8 (laneAcc i).key).copied_data.deref = Array.to_slice (laneImg i)) ∧
    (∀ k, k ≠ master → (∀ i : Fin 8, k ≠ (laneAcc i).key) → s8 k = sMid k) := by
  have hSub384 : (384#usize).val - (0#usize).val = (Array.to_slice masterImg).val.length := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hSub768 : ∀ (im : Array U8 768#usize), (768#usize).val - (0#usize).val = (Array.to_slice im).val.length := fun im => by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hwd0 := writeData a0 0#usize 384#usize (Array.to_slice masterImg) sMid (Nat.zero_le _) hSub384 hb0 hw0
  have hwd1 := writeData l0 0#usize 768#usize (Array.to_slice im0) s0 (Nat.zero_le _) (hSub768 im0) hb1 hw1
  have hwd2 := writeData l1 0#usize 768#usize (Array.to_slice im1) s1 (Nat.zero_le _) (hSub768 im1) hb2 hw2
  have hwd3 := writeData l2 0#usize 768#usize (Array.to_slice im2) s2 (Nat.zero_le _) (hSub768 im2) hb3 hw3
  have hwd4 := writeData l3 0#usize 768#usize (Array.to_slice im3) s3 (Nat.zero_le _) (hSub768 im3) hb4 hw4
  have hwd5 := writeData l4 0#usize 768#usize (Array.to_slice im4) s4 (Nat.zero_le _) (hSub768 im4) hb5 hw5
  have hwd6 := writeData l5 0#usize 768#usize (Array.to_slice im5) s5 (Nat.zero_le _) (hSub768 im5) hb6 hw6
  have hwd7 := writeData l6 0#usize 768#usize (Array.to_slice im6) s6 (Nat.zero_le _) (hSub768 im6) hb7 hw7
  have hwd8 := writeData l7 0#usize 768#usize (Array.to_slice im7) s7 (Nat.zero_le _) (hSub768 im7) hb8 hw8
  have hw0s : ∀ k, k ≠ a0.key → s0 k = sMid k := fun k hk => hs0 ▸ hwd0.2.2.2 k hk
  have hw1s : ∀ k, k ≠ l0.key → s1 k = s0 k := fun k hk => hs1 ▸ hwd1.2.2.2 k hk
  have hw2s : ∀ k, k ≠ l1.key → s2 k = s1 k := fun k hk => hs2 ▸ hwd2.2.2.2 k hk
  have hw3s : ∀ k, k ≠ l2.key → s3 k = s2 k := fun k hk => hs3 ▸ hwd3.2.2.2 k hk
  have hw4s : ∀ k, k ≠ l3.key → s4 k = s3 k := fun k hk => hs4 ▸ hwd4.2.2.2 k hk
  have hw5s : ∀ k, k ≠ l4.key → s5 k = s4 k := fun k hk => hs5 ▸ hwd5.2.2.2 k hk
  have hw6s : ∀ k, k ≠ l5.key → s6 k = s5 k := fun k hk => hs6 ▸ hwd6.2.2.2 k hk
  have hw7s : ∀ k, k ≠ l6.key → s7 k = s6 k := fun k hk => hs7 ▸ hwd7.2.2.2 k hk
  have hw8s : ∀ k, k ≠ l7.key → s8 k = s7 k := fun k hk => hs8 ▸ hwd8.2.2.2 k hk
  have hNeL : ∀ p q : Fin 8, p ≠ q → (laneAcc p).key ≠ (laneAcc q).key := fun p q h he => h (hDistinctLanes p q he)
  have hNeMA : ∀ p : Fin 8, (laneAcc p).key ≠ a0.key := fun p he => hDistinctMaster p (he.trans hA0Key)
  have hDM0 : l0.key ≠ master := hAcc0 ▸ hDistinctMaster ⟨0, by decide⟩
  have hDM1 : l1.key ≠ master := hAcc1 ▸ hDistinctMaster ⟨1, by decide⟩
  have hDM2 : l2.key ≠ master := hAcc2 ▸ hDistinctMaster ⟨2, by decide⟩
  have hDM3 : l3.key ≠ master := hAcc3 ▸ hDistinctMaster ⟨3, by decide⟩
  have hDM4 : l4.key ≠ master := hAcc4 ▸ hDistinctMaster ⟨4, by decide⟩
  have hDM5 : l5.key ≠ master := hAcc5 ▸ hDistinctMaster ⟨5, by decide⟩
  have hDM6 : l6.key ≠ master := hAcc6 ▸ hDistinctMaster ⟨6, by decide⟩
  have hDM7 : l7.key ≠ master := hAcc7 ▸ hDistinctMaster ⟨7, by decide⟩
  have hFinalMaster : (s8 master).copied_owner = pool ∧ (s8 master).copied_data.deref = Array.to_slice masterImg := by
    have hSkip : s8 master = s0 master := by
      rw [hw8s master hDM7.symm, hw7s master hDM6.symm, hw6s master hDM5.symm, hw5s master hDM4.symm,
          hw4s master hDM3.symm, hw3s master hDM2.symm, hw2s master hDM1.symm, hw1s master hDM0.symm]
    rw [hSkip, hs0, ← hA0Key]
    have hLen384 : (384#usize).val = (Array.to_slice masterImg).val.length := by
      simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
    exact ⟨hwd0.1.trans (hA0Key ▸ hMidM.1),
      write_zero_exact_slice_of_len w writeData a0 384#usize (Array.to_slice masterImg) sMid
        hLen384 hb0 hw0 (by rw [hwd0.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop, hA0Key, hMidM.2]; simp)⟩
  have hExact768 : ∀ (acc : solana_account_info.AccountInfo) (im : Array U8 768#usize) (st : PhysicalAccountState),
      (st acc.key).copied_owner = pool → (st acc.key).copied_data.deref.val.length = 768 →
      (768#usize).val ≤ (st acc.key).copied_data.deref.val.length →
      account_write.write_account_data_v1 acc 0#usize 768#usize (Array.to_slice im) = .ok (.Ok ()) →
      (w acc 0#usize 768#usize (Array.to_slice im) st acc.key).copied_owner = pool ∧
      (w acc 0#usize 768#usize (Array.to_slice im) st acc.key).copied_data.deref = Array.to_slice im := by
    intro acc im st hO hL hB hW
    have hwd := writeData acc 0#usize 768#usize (Array.to_slice im) st (Nat.zero_le _) (hSub768 im) hB hW
    have hLen768 : (768#usize).val = (Array.to_slice im).val.length := by
      simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
    exact ⟨hwd.1.trans hO, write_zero_exact_slice_of_len w writeData acc 768#usize (Array.to_slice im) st
      hLen768 hB hW
      (by rw [hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop, hL]; simp)⟩
  have hFinalLane : ∀ i : Fin 8, (s8 (laneAcc i).key).copied_owner = pool ∧
      (s8 (laneAcc i).key).copied_data.deref = Array.to_slice (laneImg i) := by
    intro ⟨idx, hIdx⟩
    interval_cases idx
    · rw [hAcc0, hImg0]
      have hPost : s8 l0.key = s1 l0.key := by
        rw [hw8s l0.key (hAcc7 ▸ hAcc0 ▸ (hNeL ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw7s l0.key (hAcc6 ▸ hAcc0 ▸ (hNeL ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw6s l0.key (hAcc5 ▸ hAcc0 ▸ (hNeL ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw5s l0.key (hAcc4 ▸ hAcc0 ▸ (hNeL ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw4s l0.key (hAcc3 ▸ hAcc0 ▸ (hNeL ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw3s l0.key (hAcc2 ▸ hAcc0 ▸ (hNeL ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw2s l0.key (hAcc1 ▸ hAcc0 ▸ (hNeL ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)).symm)]
      have hPre : s0 l0.key = sMid l0.key := hw0s l0.key (hAcc0 ▸ hNeMA ⟨0, by decide⟩)
      rw [hPost, hs1]; exact hExact768 l0 im0 s0 (hPre ▸ hAcc0 ▸ (hMidL ⟨0, by decide⟩).1) (hPre ▸ hAcc0 ▸ (hMidL ⟨0, by decide⟩).2) hb1 hw1
    · rw [hAcc1, hImg1]
      have hPost : s8 l1.key = s2 l1.key := by
        rw [hw8s l1.key (hAcc7 ▸ hAcc1 ▸ (hNeL ⟨7, by decide⟩ ⟨1, by decide⟩ (by decide)).symm),
            hw7s l1.key (hAcc6 ▸ hAcc1 ▸ (hNeL ⟨6, by decide⟩ ⟨1, by decide⟩ (by decide)).symm),
            hw6s l1.key (hAcc5 ▸ hAcc1 ▸ (hNeL ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide)).symm),
            hw5s l1.key (hAcc4 ▸ hAcc1 ▸ (hNeL ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)).symm),
            hw4s l1.key (hAcc3 ▸ hAcc1 ▸ (hNeL ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)).symm),
            hw3s l1.key (hAcc2 ▸ hAcc1 ▸ (hNeL ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)).symm)]
      have hPre : s1 l1.key = sMid l1.key := by
        rw [hw1s l1.key (hAcc0 ▸ hAcc1 ▸ (hNeL ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)).symm), hw0s l1.key (hAcc1 ▸ hNeMA ⟨1, by decide⟩)]
      rw [hPost, hs2]; exact hExact768 l1 im1 s1 (hPre ▸ hAcc1 ▸ (hMidL ⟨1, by decide⟩).1) (hPre ▸ hAcc1 ▸ (hMidL ⟨1, by decide⟩).2) hb2 hw2
    · rw [hAcc2, hImg2]
      have hPost : s8 l2.key = s3 l2.key := by
        rw [hw8s l2.key (hAcc7 ▸ hAcc2 ▸ (hNeL ⟨7, by decide⟩ ⟨2, by decide⟩ (by decide)).symm),
            hw7s l2.key (hAcc6 ▸ hAcc2 ▸ (hNeL ⟨6, by decide⟩ ⟨2, by decide⟩ (by decide)).symm),
            hw6s l2.key (hAcc5 ▸ hAcc2 ▸ (hNeL ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide)).symm),
            hw5s l2.key (hAcc4 ▸ hAcc2 ▸ (hNeL ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)).symm),
            hw4s l2.key (hAcc3 ▸ hAcc2 ▸ (hNeL ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)).symm)]
      have hPre : s2 l2.key = sMid l2.key := by
        rw [hw2s l2.key (hAcc1 ▸ hAcc2 ▸ (hNeL ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)).symm),
            hw1s l2.key (hAcc0 ▸ hAcc2 ▸ (hNeL ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)).symm), hw0s l2.key (hAcc2 ▸ hNeMA ⟨2, by decide⟩)]
      rw [hPost, hs3]; exact hExact768 l2 im2 s2 (hPre ▸ hAcc2 ▸ (hMidL ⟨2, by decide⟩).1) (hPre ▸ hAcc2 ▸ (hMidL ⟨2, by decide⟩).2) hb3 hw3
    · rw [hAcc3, hImg3]
      have hPost : s8 l3.key = s4 l3.key := by
        rw [hw8s l3.key (hAcc7 ▸ hAcc3 ▸ (hNeL ⟨7, by decide⟩ ⟨3, by decide⟩ (by decide)).symm),
            hw7s l3.key (hAcc6 ▸ hAcc3 ▸ (hNeL ⟨6, by decide⟩ ⟨3, by decide⟩ (by decide)).symm),
            hw6s l3.key (hAcc5 ▸ hAcc3 ▸ (hNeL ⟨5, by decide⟩ ⟨3, by decide⟩ (by decide)).symm),
            hw5s l3.key (hAcc4 ▸ hAcc3 ▸ (hNeL ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide)).symm)]
      have hPre : s3 l3.key = sMid l3.key := by
        rw [hw3s l3.key (hAcc2 ▸ hAcc3 ▸ (hNeL ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)).symm),
            hw2s l3.key (hAcc1 ▸ hAcc3 ▸ (hNeL ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)).symm),
            hw1s l3.key (hAcc0 ▸ hAcc3 ▸ (hNeL ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)).symm), hw0s l3.key (hAcc3 ▸ hNeMA ⟨3, by decide⟩)]
      rw [hPost, hs4]; exact hExact768 l3 im3 s3 (hPre ▸ hAcc3 ▸ (hMidL ⟨3, by decide⟩).1) (hPre ▸ hAcc3 ▸ (hMidL ⟨3, by decide⟩).2) hb4 hw4
    · rw [hAcc4, hImg4]
      have hPost : s8 l4.key = s5 l4.key := by
        rw [hw8s l4.key (hAcc7 ▸ hAcc4 ▸ (hNeL ⟨7, by decide⟩ ⟨4, by decide⟩ (by decide)).symm),
            hw7s l4.key (hAcc6 ▸ hAcc4 ▸ (hNeL ⟨6, by decide⟩ ⟨4, by decide⟩ (by decide)).symm),
            hw6s l4.key (hAcc5 ▸ hAcc4 ▸ (hNeL ⟨5, by decide⟩ ⟨4, by decide⟩ (by decide)).symm)]
      have hPre : s4 l4.key = sMid l4.key := by
        rw [hw4s l4.key (hAcc3 ▸ hAcc4 ▸ (hNeL ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)).symm),
            hw3s l4.key (hAcc2 ▸ hAcc4 ▸ (hNeL ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)).symm),
            hw2s l4.key (hAcc1 ▸ hAcc4 ▸ (hNeL ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)).symm),
            hw1s l4.key (hAcc0 ▸ hAcc4 ▸ (hNeL ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)).symm), hw0s l4.key (hAcc4 ▸ hNeMA ⟨4, by decide⟩)]
      rw [hPost, hs5]; exact hExact768 l4 im4 s4 (hPre ▸ hAcc4 ▸ (hMidL ⟨4, by decide⟩).1) (hPre ▸ hAcc4 ▸ (hMidL ⟨4, by decide⟩).2) hb5 hw5
    · rw [hAcc5, hImg5]
      have hPost : s8 l5.key = s6 l5.key := by
        rw [hw8s l5.key (hAcc7 ▸ hAcc5 ▸ (hNeL ⟨7, by decide⟩ ⟨5, by decide⟩ (by decide)).symm),
            hw7s l5.key (hAcc6 ▸ hAcc5 ▸ (hNeL ⟨6, by decide⟩ ⟨5, by decide⟩ (by decide)).symm)]
      have hPre : s5 l5.key = sMid l5.key := by
        rw [hw5s l5.key (hAcc4 ▸ hAcc5 ▸ (hNeL ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)).symm),
            hw4s l5.key (hAcc3 ▸ hAcc5 ▸ (hNeL ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)).symm),
            hw3s l5.key (hAcc2 ▸ hAcc5 ▸ (hNeL ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)).symm),
            hw2s l5.key (hAcc1 ▸ hAcc5 ▸ (hNeL ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)).symm),
            hw1s l5.key (hAcc0 ▸ hAcc5 ▸ (hNeL ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)).symm), hw0s l5.key (hAcc5 ▸ hNeMA ⟨5, by decide⟩)]
      rw [hPost, hs6]; exact hExact768 l5 im5 s5 (hPre ▸ hAcc5 ▸ (hMidL ⟨5, by decide⟩).1) (hPre ▸ hAcc5 ▸ (hMidL ⟨5, by decide⟩).2) hb6 hw6
    · rw [hAcc6, hImg6]
      have hPost : s8 l6.key = s7 l6.key :=
        hw8s l6.key (hAcc7 ▸ hAcc6 ▸ (hNeL ⟨7, by decide⟩ ⟨6, by decide⟩ (by decide)).symm)
      have hPre : s6 l6.key = sMid l6.key := by
        rw [hw6s l6.key (hAcc5 ▸ hAcc6 ▸ (hNeL ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)).symm),
            hw5s l6.key (hAcc4 ▸ hAcc6 ▸ (hNeL ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)).symm),
            hw4s l6.key (hAcc3 ▸ hAcc6 ▸ (hNeL ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide)).symm),
            hw3s l6.key (hAcc2 ▸ hAcc6 ▸ (hNeL ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)).symm),
            hw2s l6.key (hAcc1 ▸ hAcc6 ▸ (hNeL ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)).symm),
            hw1s l6.key (hAcc0 ▸ hAcc6 ▸ (hNeL ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)).symm), hw0s l6.key (hAcc6 ▸ hNeMA ⟨6, by decide⟩)]
      rw [hPost, hs7]; exact hExact768 l6 im6 s6 (hPre ▸ hAcc6 ▸ (hMidL ⟨6, by decide⟩).1) (hPre ▸ hAcc6 ▸ (hMidL ⟨6, by decide⟩).2) hb7 hw7
    · rw [hAcc7, hImg7]
      have hPre : s7 l7.key = sMid l7.key := by
        rw [hw7s l7.key (hAcc6 ▸ hAcc7 ▸ (hNeL ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw6s l7.key (hAcc5 ▸ hAcc7 ▸ (hNeL ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw5s l7.key (hAcc4 ▸ hAcc7 ▸ (hNeL ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw4s l7.key (hAcc3 ▸ hAcc7 ▸ (hNeL ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw3s l7.key (hAcc2 ▸ hAcc7 ▸ (hNeL ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw2s l7.key (hAcc1 ▸ hAcc7 ▸ (hNeL ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw1s l7.key (hAcc0 ▸ hAcc7 ▸ (hNeL ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)).symm), hw0s l7.key (hAcc7 ▸ hNeMA ⟨7, by decide⟩)]
      rw [hs8]; exact hExact768 l7 im7 s7 (hPre ▸ hAcc7 ▸ (hMidL ⟨7, by decide⟩).1) (hPre ▸ hAcc7 ▸ (hMidL ⟨7, by decide⟩).2) hb8 hw8
  have hFinalOther : ∀ k, k ≠ master → (∀ i : Fin 8, k ≠ (laneAcc i).key) → s8 k = sMid k := by
    intro k hNeM hNeLs
    rw [hw8s k (hAcc7 ▸ hNeLs ⟨7, by decide⟩), hw7s k (hAcc6 ▸ hNeLs ⟨6, by decide⟩),
        hw6s k (hAcc5 ▸ hNeLs ⟨5, by decide⟩), hw5s k (hAcc4 ▸ hNeLs ⟨4, by decide⟩),
        hw4s k (hAcc3 ▸ hNeLs ⟨3, by decide⟩), hw3s k (hAcc2 ▸ hNeLs ⟨2, by decide⟩),
        hw2s k (hAcc1 ▸ hNeLs ⟨1, by decide⟩), hw1s k (hAcc0 ▸ hNeLs ⟨0, by decide⟩),
        hw0s k (hA0Key ▸ hNeM)]
  exact ⟨hFinalMaster, hFinalLane, hFinalOther⟩

/-- **Handler 1a (Initial `AS8I` `initialize`, SPL & native)**: establishes `PoolTreeStateInv` from
`PreInitClean` with empty `laneLeaves := fun _ => []`, `events := []`, `snapshots := []`! -/
theorem initialize_establishes_tree_inv
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (builders : SystemBuilders12)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
      u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hInitCopy : InitializeCreatedCopyFaithful pool u s v w accounts data rent r0 r1 log root.pre)
    (hMasterKey : ∃ a0, Slice.index_usize accounts 0#usize = .ok a0 ∧ a0.key = master)
    (hPreClean : PreInitClean pool masterBytes root.pre) :
    ∃ laneKeys : Fin 8 → solana_pubkey.Pubkey,
      (∀ i : Fin 8, ∃ ai, Slice.index_usize accounts (Usize.ofNatCore (1 + i.val) (by scalar_tac)) = .ok ai ∧
        ai.key = laneKeys i) ∧
      PoolTreeStateInv pool master masterBytes laneKeys (fun _ => []) [] [] root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, _⟩ := initialize_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId
    solana accounts data rent r0 r1 log hSrc
  obtain ⟨plan, created, masterImg, images, cpiLog, writeLog, hUniq, ⟨a0', _, hA0', hExpKey, _⟩, _,
    hMNz, hM2, hLIR, hOutSplit, hCpiPool, hWFull⟩ :=
    init_trace_extract pool eqRow accounts data rent r0 r1 log hSrc hPoolCpi
  obtain ⟨a0'', hA0'', hA0Master⟩ := hMasterKey
  have hA0Same : a0' = a0'' := Result.ok_injective (hA0'.symm.trans hA0'')
  have hExpMaster : plan.expected_master = master := hExpKey.symm.trans (hA0Same ▸ hA0Master)
  rw [hExpMaster] at hLIR
  obtain ⟨a0, l0, l1, l2, l3, l4, l5, l6, l7, im0, im1, im2, im3, im4, im5, im6, im7,
    hA0, hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7,
    hI0, hI1, hI2, hI3, hI4, hI5, hI6, hI7,
    hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hLogAll⟩ :=
    initializeWrites_exact_entries accounts created masterImg (alloc.vec.Vec.deref images) cpiLog log hWFull
  have hWLEq : writeLog = [
      Entry.WRITE a0 0#usize 384#usize (Array.to_slice masterImg) (.Ok ()),
      Entry.WRITE l0 0#usize 768#usize (Array.to_slice im0) (.Ok ()),
      Entry.WRITE l1 0#usize 768#usize (Array.to_slice im1) (.Ok ()),
      Entry.WRITE l2 0#usize 768#usize (Array.to_slice im2) (.Ok ()),
      Entry.WRITE l3 0#usize 768#usize (Array.to_slice im3) (.Ok ()),
      Entry.WRITE l4 0#usize 768#usize (Array.to_slice im4) (.Ok ()),
      Entry.WRITE l5 0#usize 768#usize (Array.to_slice im5) (.Ok ()),
      Entry.WRITE l6 0#usize 768#usize (Array.to_slice im6) (.Ok ()),
      Entry.WRITE l7 0#usize 768#usize (Array.to_slice im7) (.Ok ())] :=
    List.append_cancel_left (hOutSplit.symm.trans hLogAll)
  have hA0Key : a0.key = master := by
    have := Result.ok_injective (hA0.symm.trans hA0'')
    rw [this]; exact hA0Master
  let laneAcc : Fin 8 → solana_account_info.AccountInfo := fun ⟨idx, _⟩ =>
    match idx with | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4 | 5 => l5 | 6 => l6 | _ => l7
  let laneImg : Fin 8 → Array U8 768#usize := fun ⟨idx, _⟩ =>
    match idx with | 0 => im0 | 1 => im1 | 2 => im2 | 3 => im3 | 4 => im4 | 5 => im5 | 6 => im6 | _ => im7
  let laneKeys : Fin 8 → solana_pubkey.Pubkey := fun i => (laneAcc i).key
  have hLaneIdx : ∀ i : Fin 8, Slice.index_usize accounts (Usize.ofNatCore (1 + i.val) (by scalar_tac)) = .ok (laneAcc i) := by
    intro ⟨idx, hIdx⟩; interval_cases idx <;> assumption
  have hImgIdx : ∀ i : Fin 8, Slice.index_usize (alloc.vec.Vec.deref images) (Usize.ofNatCore i.val (by scalar_tac)) = .ok (laneImg i) := by
    intro ⟨idx, hIdx⟩; interval_cases idx <;> assumption
  have hDistinctLanes : ∀ i j : Fin 8, laneKeys i = laneKeys j → i = j := by
    intro i j hEq; by_contra hNe
    have hIdxNe : Usize.ofNatCore (1 + i.val) (by scalar_tac) ≠ Usize.ofNatCore (1 + j.val) (by scalar_tac) := by
      intro hU; have := congrArg UScalar.val hU; simp at this; exact hNe (Fin.ext (by omega))
    exact require_unique_accounts_ne eqRow accounts hUniq _ _ (by simp; omega) (by simp; omega)
      (laneAcc i) (laneAcc j) (hLaneIdx i) (hLaneIdx j) hIdxNe hEq
  have hDistinctMaster : ∀ i : Fin 8, laneKeys i ≠ master := by
    intro i hEq
    have hIdxNe : Usize.ofNatCore (1 + i.val) (by scalar_tac) ≠ 0#usize := by
      intro hU; have := congrArg UScalar.val hU; simp at this
    exact require_unique_accounts_ne eqRow accounts hUniq _ _ (by simp; omega) (by decide)
      (laneAcc i) a0 (hLaneIdx i) hA0 hIdxNe (hEq.trans hA0Key.symm)
  -- Pre-write state `sMid = fold u s v w root.pre cpiLog`
  have hWriteEntries : ∀ e ∈ writeLog, ∃ acc st sp sl res, e = .WRITE acc st sp sl res := by
    rw [hWLEq]; intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
  have hInitMid := hInitCopy hSrc cpiLog writeLog hOutSplit
    (fun e he => let ⟨c, hc, _⟩ := hCpiPool e he; ⟨c, hc⟩) hWriteEntries
  obtain ⟨sMid, hsMid⟩ : ∃ sMid, sMid = fold u s v w root.pre cpiLog := ⟨_, rfl⟩
  have hMidM : (sMid master).copied_owner = pool ∧ (sMid master).copied_data.deref.val.length = 384 := by
    rw [hsMid, ← hA0Key]; exact hInitMid.1 a0 hA0
  have hMidL : ∀ i : Fin 8, (sMid (laneKeys i)).copied_owner = pool ∧ (sMid (laneKeys i)).copied_data.deref.val.length = 768 :=
    fun i => by rw [hsMid]; exact hInitMid.2 i (laneAcc i) (hLaneIdx i)
  -- `sMid` preserves `PreInitClean` across foreign CPIs `cpiLog`
  have hMidClean : PreInitClean pool masterBytes sMid := by
    have hUnwr : ∀ k,
        ((root.pre k).copied_owner = pool →
          (sMid k).copied_owner = pool ∧ (sMid k).copied_data = (root.pre k).copied_data) ∧
        ((root.pre k).copied_owner ≠ pool →
          (sMid k).copied_owner = pool →
          ∀ x ∈ (sMid k).copied_data.deref.val, x = 0#u8) := by
      intro k
      rw [hsMid]
      exact fold_preserves_unwritten_pool_key pool u s v w ownerRow zeroAssign writeFrame root.pre cpiLog k
        (fun e he => by obtain ⟨c, rfl, hNe⟩ := hCpiPool e he; exact hNe)
    refine ⟨?_, ?_⟩
    · intro k ck hCk
      by_cases hBO : (root.pre k).copied_owner = pool
      · obtain ⟨_, hD⟩ := (hUnwr k).1 hBO; exact hPreClean.1 k ck ⟨hBO, hD ▸ hCk.2.1, hCk.2.2⟩
      · obtain ⟨x, hxM, hxN⟩ := decode_checkpoint_nonzero _ ck hCk.2.1
        exact hxN ((hUnwr k).2 hBO hCk.1 x hxM)
    · intro k hAO hAHdr
      by_cases hBO : (root.pre k).copied_owner = pool
      · obtain ⟨_, hD⟩ := (hUnwr k).1 hBO; exact hPreClean.2 k hBO (hD ▸ hAHdr)
      · obtain ⟨x, hxM, hxN⟩ := hasMasterLaneHeader_nonzero masterBytes _ hAHdr
        exact hxN ((hUnwr k).2 hBO hAO x hxM)
  -- Track the 9 sequential writes from `sMid` to `sFinal` using opaque free variables (O(1) kernel check!)
  have hSub384 : (384#usize).val - (0#usize).val = (Array.to_slice masterImg).val.length := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hSub768 : ∀ (im : Array U8 768#usize), (768#usize).val - (0#usize).val = (Array.to_slice im).val.length := fun im => by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hWB : WriteLogInBounds u s v w sMid writeLog := by
    rw [hOutSplit] at hBounds
    rw [hsMid]
    exact (writeLogInBounds_append u s v w root.pre cpiLog writeLog).mp hBounds |>.2
  rw [hWLEq] at hWB
  rcases hWB with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, _⟩
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = w a0 0#usize 384#usize (Array.to_slice masterImg) sMid := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = w l0 0#usize 768#usize (Array.to_slice im0) s0 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = w l1 0#usize 768#usize (Array.to_slice im1) s1 := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = w l2 0#usize 768#usize (Array.to_slice im2) s2 := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = w l3 0#usize 768#usize (Array.to_slice im3) s3 := ⟨_, rfl⟩
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = w l4 0#usize 768#usize (Array.to_slice im4) s4 := ⟨_, rfl⟩
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = w l5 0#usize 768#usize (Array.to_slice im5) s5 := ⟨_, rfl⟩
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = w l6 0#usize 768#usize (Array.to_slice im6) s6 := ⟨_, rfl⟩
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = w l7 0#usize 768#usize (Array.to_slice im7) s7 := ⟨_, rfl⟩
  simp only [fold, List.foldl, effect] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  rw [← hs0] at hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  rw [← hs1] at hb2 hb3 hb4 hb5 hb6 hb7 hb8
  rw [← hs2] at hb3 hb4 hb5 hb6 hb7 hb8
  rw [← hs3] at hb4 hb5 hb6 hb7 hb8
  rw [← hs4] at hb5 hb6 hb7 hb8
  rw [← hs5] at hb6 hb7 hb8
  rw [← hs6] at hb7 hb8
  rw [← hs7] at hb8
  have hFoldFinal : fold u s v w root.pre log = s8 := by
    rw [hOutSplit, fold_append, hWLEq, ← hsMid]
    simp only [fold, List.foldl, effect, ← hs0, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7, ← hs8]
  obtain ⟨hFinalMaster, hFinalLane, hFinalOther⟩ :=
    nine_writes_final_state pool master w writeData a0 l0 l1 l2 l3 l4 l5 l6 l7
      masterImg im0 im1 im2 im3 im4 im5 im6 im7 sMid hA0Key laneAcc laneImg
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hDistinctLanes hDistinctMaster hMidM hMidL
      s0 s1 s2 s3 s4 s5 s6 s7 s8 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
      hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8
  have hGenAll := genesis_lane_images_extract master plan.lane_bumps images hLIR
  have hLaneDecEmpty : ∀ i : Fin 8, ∃ lane : Lane12,
      lane.master = masterBytes ∧ lane.lane_id = UScalar.ofNatCore i.val (by have := i.isLt; change i.val < 2 ^ 8; omega) ∧
      IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree lane.tree) [] ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
        (Array.to_slice (laneImg i)) EmptyTable = .ok (.Ok lane) ∧
      laneImg i = laneBytes3 masterBytes (UScalar.ofNatCore i.val (by have := i.isLt; change i.val < 2 ^ 8; omega)) lane.bump lane.tree ∧
      masterBytes.val ≠ List.replicate 32 (0#u8) ∧
      (UScalar.ofNatCore i.val (by have := i.isLt; change i.val < 2 ^ 8; omega) : U8).val < 8 := by
    intro i
    obtain ⟨img', bmp, hIdx', hGenBox⟩ := hGenAll i
    have hSameImg : img' = laneImg i := Result.ok_injective (hIdx'.symm.trans (hImgIdx i))
    subst hSameImg
    obtain ⟨lane, _, hM, hLid, hV, hDec, hImgBytes, hMNz', hLidLt'⟩ :=
      genesis_lane_image_decodes_empty master masterBytes hMasterBytes _ bmp (laneImg i) hGenBox
    exact ⟨lane, hM, hLid, hV, hDec, by rw [← hM, ← hLid]; exact hImgBytes, hM ▸ hMNz', hLid ▸ hLidLt'⟩
  have hMImgLen : (Array.to_slice masterImg).val.length = 384 := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  refine ⟨laneKeys, fun i => ⟨laneAcc i, hLaneIdx i, rfl⟩,
    poolTreeStateInv_of_data_owner_eq (s1 := s8) ?_ (fun k => by rw [← hFoldFinal]; exact hEp k)⟩
  refine {
    masterPresent := ⟨hFinalMaster.1, hFinalMaster.2 ▸ hMNz⟩
    masterLen := by rw [hFinalMaster.2]; exact hMImgLen
    lanesDistinct := ⟨hDistinctLanes, hDistinctMaster⟩
    lanesValid := fun i => by
      obtain ⟨lane, hM, hLid, hV, hDec, hImgBytes, hMNz', hLidLt'⟩ := hLaneDecEmpty i
      obtain ⟨hLO, hLD⟩ := hFinalLane i
      exact ⟨lane, ⟨hLO, hLD ▸ hDec, hM, hLid, by rw [hLD, hImgBytes], hMNz', hLidLt'⟩, hV⟩
    noOtherMasterLanes := by
      intro k hAO hAHdr
      by_cases hEx : ∃ i : Fin 8, k = laneKeys i
      · exact hEx
      · push_neg at hEx
        by_cases hkM : k = master
        · subst hkM; rw [hFinalMaster.2] at hAHdr
          have h2 := hAHdr.2.1; rw [hM2] at h2; simp at h2
        · rw [hFinalOther k hkM hEx] at hAO hAHdr
          exact False.elim (hMidClean.2 k hAO hAHdr)
    leavesFromEvents := fun _ _ hx => nomatch hx
    eventsCanonical := fun _ he => nomatch he
    snapshotsValid := fun _ hs => nomatch hs
    checkpointsBacked := by
      intro k ck hCk
      by_cases hEx : ∃ i : Fin 8, k = laneKeys i
      · obtain ⟨i, rfl⟩ := hEx
        obtain ⟨_, hLD⟩ := hFinalLane i
        obtain ⟨_, _, _, _, hDecL, _, _, _⟩ := hLaneDecEmpty i
        have hLen768 := decode_lane_len_768 _ EmptyTable _ hDecL
        have hLen192 := decode_checkpoint_len_192 _ ck (hLD ▸ hCk.2.1)
        omega
      · push_neg at hEx
        by_cases hkM : k = master
        · subst hkM
          have hLen192 := decode_checkpoint_len_192 _ ck (hFinalMaster.2 ▸ hCk.2.1)
          simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] at hLen192
        · have hSame := hFinalOther k hkM hEx
          exact False.elim (hMidClean.1 k ck ⟨hSame ▸ hCk.1, hSame ▸ hCk.2.1, hCk.2.2⟩)
  }

/-- **Handler 1b (Later `AS8I` `initialize`, SPL & native)**: preserves `PoolTreeStateInv` UNCHANGED!
Zero PDA-uniqueness axiom: `plan_fresh_program_pda` rejects `master` and all `laneKeys i` since they
are `PoolNonzeroAccount`, and for `expM ≠ master`, adopted `SdkTypeModels.poolPubkeyBytes` guarantees
`expBytes ≠ masterBytes`! -/
theorem initialize_later_preserves_tree_inv
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
      u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, _⟩ := initialize_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId
    solana accounts data rent r0 r1 log hSrc
  obtain ⟨plan, created, masterImg, images, cpiLog, writeLog, _,
    ⟨a0', prep0, hA0', hA0Key, hFresh0⟩, hFreshLanes, hMNz, hM2, hLIR, hOutSplit, hCpiPool, hWFull⟩ :=
    init_trace_extract pool eqRow accounts data rent r0 r1 log hSrc hPoolCpi
  obtain ⟨a0, l0, l1, l2, l3, l4, l5, l6, l7, im0, im1, im2, im3, im4, im5, im6, im7,
    hA0, hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7,
    hI0, hI1, hI2, hI3, hI4, hI5, hI6, hI7,
    hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hLogAll⟩ :=
    initializeWrites_exact_entries accounts created masterImg (alloc.vec.Vec.deref images) cpiLog log hWFull
  have hWLEq : writeLog = [
      Entry.WRITE a0 0#usize 384#usize (Array.to_slice masterImg) (.Ok ()),
      Entry.WRITE l0 0#usize 768#usize (Array.to_slice im0) (.Ok ()),
      Entry.WRITE l1 0#usize 768#usize (Array.to_slice im1) (.Ok ()),
      Entry.WRITE l2 0#usize 768#usize (Array.to_slice im2) (.Ok ()),
      Entry.WRITE l3 0#usize 768#usize (Array.to_slice im3) (.Ok ()),
      Entry.WRITE l4 0#usize 768#usize (Array.to_slice im4) (.Ok ()),
      Entry.WRITE l5 0#usize 768#usize (Array.to_slice im5) (.Ok ()),
      Entry.WRITE l6 0#usize 768#usize (Array.to_slice im6) (.Ok ()),
      Entry.WRITE l7 0#usize 768#usize (Array.to_slice im7) (.Ok ())] :=
    List.append_cancel_left (hOutSplit.symm.trans hLogAll)
  let sMid := fold u s v w root.pre cpiLog
  have hInvMid : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots sMid :=
    foreign_cpis_preserve_tree_inv pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow zeroAssign writeFrame cpiLog root.pre hCpiPool hInv
  have hA0Same : a0 = a0' := Result.ok_injective (hA0.symm.trans hA0')
  subst hA0Same
  have hNotMaster0 : a0.key ≠ master := fun he =>
    fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool a0
      (hEntryOwner 0#usize a0 hA0) (hEntryData 0#usize a0 hA0) plan.expected_master _ prep0 hFresh0
      (he ▸ hInv.masterPresent)
  have hExpNeMaster : plan.expected_master ≠ master := hA0Key ▸ hNotMaster0
  obtain ⟨expBytes, hExpBytesOk⟩ : ∃ eb, solana_pubkey.Pubkey.to_bytes plan.expected_master = .ok eb := by
    obtain ⟨_, _, _, hBox0⟩ := (genesis_lane_images_extract plan.expected_master plan.lane_bumps images hLIR) ⟨0, by decide⟩
    unfold pair_forest.genesis_lane_image_box_v1 at hBox0
    obtain ⟨ls, hLs, _⟩ := bind_ok_inv _ _ _ hBox0
    unfold pair_forest.genesis_lane_state at hLs
    obtain ⟨eb, heb, _⟩ := bind_ok_inv _ _ _ hLs
    exact ⟨eb, heb⟩
  have hExpBytesNe : expBytes ≠ masterBytes := by
    intro hSame
    have hNew1 := bytesRow.1 plan.expected_master expBytes hExpBytesOk
    have hNew2 := bytesRow.1 master masterBytes hMasterBytes
    rw [hSame] at hNew1
    exact hExpNeMaster (Result.ok_injective (hNew1.symm.trans hNew2))
  have hNotLane0 : ∀ i : Fin 8, a0.key ≠ laneKeys i := fun i he =>
    fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool a0
      (hEntryOwner 0#usize a0 hA0) (hEntryData 0#usize a0 hA0) plan.expected_master _ prep0 hFresh0
      (he ▸ poolTreeStateInv_lane_nonzero hInv i)
  have hFreshNotTarget : ∀ (j : Fin 8) (aj : solana_account_info.AccountInfo),
      Slice.index_usize accounts (Usize.ofNatCore (1 + j.val) (by scalar_tac)) = .ok aj →
      aj.key ≠ master ∧ ∀ i : Fin 8, aj.key ≠ laneKeys i := by
    intro j aj hAj
    obtain ⟨aj', expL, prepL, hAj', hFr⟩ := hFreshLanes j
    have hSame : aj = aj' := Result.ok_injective (hAj.symm.trans hAj')
    subst hSame
    exact ⟨fun he => fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool aj
        (hEntryOwner _ aj hAj) (hEntryData _ aj hAj) expL 768#usize prepL hFr (he ▸ hInv.masterPresent),
      fun i he => fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool aj
        (hEntryOwner _ aj hAj) (hEntryData _ aj hAj) expL 768#usize prepL hFr (he ▸ poolTreeStateInv_lane_nonzero hInv i)⟩
  have hGenAll := genesis_lane_images_extract plan.expected_master plan.lane_bumps images hLIR
  have hGenOtherMaster : ∀ (j : Fin 8) (im : Array U8 768#usize),
      Slice.index_usize (alloc.vec.Vec.deref images) (Usize.ofNatCore j.val (by scalar_tac)) = .ok im →
      ¬ HasMasterLaneHeader masterBytes (Array.to_slice im) := by
    intro j im hIm
    obtain ⟨im', bmp, hIm', hBox⟩ := hGenAll j
    have hSame : im = im' := Result.ok_injective (hIm.symm.trans hIm')
    subst hSame
    obtain ⟨lane', _, hM', _, _, _, hImgBytes, _, _⟩ :=
      genesis_lane_image_decodes_empty plan.expected_master expBytes hExpBytesOk _ bmp im hBox
    rw [hImgBytes, hM']
    exact not_hasMasterLaneHeader_of_laneBytes3_ne masterBytes expBytes lane'.lane_id lane'.bump lane'.tree hExpBytesNe
  have hWritePres : ∀ (acc : solana_account_info.AccountInfo) (sp : Usize) (sl : Slice U8)
      (st : PhysicalAccountState),
      acc.key ≠ master → (∀ i : Fin 8, acc.key ≠ laneKeys i) →
      sp.val ≤ (st acc.key).copied_data.deref.val.length →
      sl.val.length = sp.val →
      account_write.write_account_data_v1 acc 0#usize sp sl = .ok (.Ok ()) →
      ((sp = 384#usize ∧ sl.val[2]? = some 77#u8) ∨
       (sp = 768#usize ∧ ¬ HasMasterLaneHeader masterBytes sl)) →
      PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots st →
      PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots (w acc 0#usize sp sl st) := by
    intro acc sp sl st hNeM hNeL hInB hSlLen hWrOk hKind hI
    have hSub : sp.val - (0#usize).val = sl.val.length := by simpa using hSlLen.symm
    have hwd := writeData acc 0#usize sp sl st (Nat.zero_le _) hSub hInB hWrOk
    refine {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwd.2.2.2 master (Ne.symm hNeM)]; exact hI.masterPresent
      masterLen := by rw [hwd.2.2.2 master (Ne.symm hNeM)]; exact hI.masterLen
      lanesDistinct := hI.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hI.lanesValid i
        exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwd.2.2.2 (laneKeys i) (Ne.symm (hNeL i))]; exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = acc.key
        · subst hk
          rcases hKind with ⟨rfl, hByte2⟩ | ⟨rfl, hNotHdr⟩
          · exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes acc 384#usize sl st hSlLen.symm hInB hWrOk
              ⟨77#u8, hByte2, by decide⟩ hAHdr)
          · have hExact := write_zero_exact_slice_of_len w writeData acc 768#usize sl st hSlLen.symm hInB hWrOk
              (hAHdr.1.trans (by simpa using hSlLen.symm))
            rw [hExact] at hAHdr; exact False.elim (hNotHdr hAHdr)
        · rw [hwd.2.2.2 k hk] at hAO hAHdr
          exact hI.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hI.leavesFromEvents
      eventsCanonical := hI.eventsCanonical
      snapshotsValid := hI.snapshotsValid
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = acc.key
        · subst hk
          have hLen192 := decode_checkpoint_len_192 _ ck hCk.2.1
          have hPostLen : (w acc 0#usize sp sl st acc.key).copied_data.deref.val.length ≥ sp.val := by
            rw [hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]; omega
          rcases hKind with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp at hPostLen; omega)
        · have hSame := hwd.2.2.2 k hk
          exact hI.checkpointsBacked k ck ⟨hSame ▸ hCk.1, hSame ▸ hCk.2.1, hCk.2.2⟩
    }
  have hWB : WriteLogInBounds u s v w sMid writeLog := by
    rw [hOutSplit] at hBounds
    exact (writeLogInBounds_append u s v w root.pre cpiLog writeLog).mp hBounds |>.2
  have hFoldInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots
      (fold u s v w sMid writeLog) := by
    rw [hWLEq] at hWB ⊢
    rcases hWB with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, _⟩
    simp only [fold, List.foldl, effect] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 ⊢
    have hL384 : (Array.to_slice masterImg).val.length = (384#usize).val := by
      simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
    have hL768 : ∀ (im : Array U8 768#usize), (Array.to_slice im).val.length = (768#usize).val := fun im => by
      simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
    have hS0 := hWritePres a0 384#usize (Array.to_slice masterImg) sMid hNotMaster0 hNotLane0 hb0 hL384 hw0 (Or.inl ⟨rfl, hM2⟩) hInvMid
    have hS1 := hWritePres l0 768#usize (Array.to_slice im0) _ (hFreshNotTarget ⟨0, by decide⟩ l0 hL0).1
      (hFreshNotTarget ⟨0, by decide⟩ l0 hL0).2 hb1 (hL768 im0) hw1 (Or.inr ⟨rfl, hGenOtherMaster ⟨0, by decide⟩ im0 hI0⟩) hS0
    have hS2 := hWritePres l1 768#usize (Array.to_slice im1) _ (hFreshNotTarget ⟨1, by decide⟩ l1 hL1).1
      (hFreshNotTarget ⟨1, by decide⟩ l1 hL1).2 hb2 (hL768 im1) hw2 (Or.inr ⟨rfl, hGenOtherMaster ⟨1, by decide⟩ im1 hI1⟩) hS1
    have hS3 := hWritePres l2 768#usize (Array.to_slice im2) _ (hFreshNotTarget ⟨2, by decide⟩ l2 hL2).1
      (hFreshNotTarget ⟨2, by decide⟩ l2 hL2).2 hb3 (hL768 im2) hw3 (Or.inr ⟨rfl, hGenOtherMaster ⟨2, by decide⟩ im2 hI2⟩) hS2
    have hS4 := hWritePres l3 768#usize (Array.to_slice im3) _ (hFreshNotTarget ⟨3, by decide⟩ l3 hL3).1
      (hFreshNotTarget ⟨3, by decide⟩ l3 hL3).2 hb4 (hL768 im3) hw4 (Or.inr ⟨rfl, hGenOtherMaster ⟨3, by decide⟩ im3 hI3⟩) hS3
    have hS5 := hWritePres l4 768#usize (Array.to_slice im4) _ (hFreshNotTarget ⟨4, by decide⟩ l4 hL4).1
      (hFreshNotTarget ⟨4, by decide⟩ l4 hL4).2 hb5 (hL768 im4) hw5 (Or.inr ⟨rfl, hGenOtherMaster ⟨4, by decide⟩ im4 hI4⟩) hS4
    have hS6 := hWritePres l5 768#usize (Array.to_slice im5) _ (hFreshNotTarget ⟨5, by decide⟩ l5 hL5).1
      (hFreshNotTarget ⟨5, by decide⟩ l5 hL5).2 hb6 (hL768 im5) hw6 (Or.inr ⟨rfl, hGenOtherMaster ⟨5, by decide⟩ im5 hI5⟩) hS5
    have hS7 := hWritePres l6 768#usize (Array.to_slice im6) _ (hFreshNotTarget ⟨6, by decide⟩ l6 hL6).1
      (hFreshNotTarget ⟨6, by decide⟩ l6 hL6).2 hb7 (hL768 im6) hw7 (Or.inr ⟨rfl, hGenOtherMaster ⟨6, by decide⟩ im6 hI6⟩) hS6
    exact hWritePres l7 768#usize (Array.to_slice im7) _ (hFreshNotTarget ⟨7, by decide⟩ l7 hL7).1
      (hFreshNotTarget ⟨7, by decide⟩ l7 hL7).2 hb8 (hL768 im7) hw8 (Or.inr ⟨rfl, hGenOtherMaster ⟨7, by decide⟩ im7 hI7⟩) hS7
  have hFoldSplit : fold u s v w root.pre log = fold u s v w sMid writeLog := by
    rw [hOutSplit]; exact fold_append u s v w root.pre cpiLog writeLog
  exact poolTreeStateInv_of_data_owner_eq hFoldInv (fun k => by simpa only [hFoldSplit] using hEp k)

/-- One committed root either leaves this forest unchanged or appends its
recorded leaf to exactly one lane. -/
inductive LaneHistoryStep (before : Fin 8 → List Digest12) :
    (Fin 8 → List Digest12) → List InsertedLeafEvent → Prop where
  | unchanged : LaneHistoryStep before before []
  | append (event : InsertedLeafEvent) : LaneHistoryStep before
      (fun i => if i = event.lane then before event.lane ++ [event.pairLeaf] else before i) [event]

theorem LaneHistoryStep.prefix {before after : Fin 8 → List Digest12}
    {events : List InsertedLeafEvent} (h : LaneHistoryStep before after events) (i : Fin 8) :
    ∃ suffix, after i = before i ++ suffix := by
  cases h with
  | unchanged => exact ⟨[], by simp⟩
  | append event =>
    by_cases hi : i = event.lane
    · exact ⟨[event.pairLeaf], by simp [hi]⟩
    · exact ⟨[], by simp [hi]⟩

/-- **Handler 2 (`AS8D` `deposit`, SPL & native)**: advances `PoolTreeStateInv` by appending the
exact deposit pair-leaf `poolCompress commitment poolEmptyLeaf` to the deposit lane (and recording
`InsertedLeafEvent.deposit`) when targeting `master`, or preserves `PoolTreeStateInv` unchanged
when targeting another Pool! -/
theorem deposit_preserves_tree_inv_with_lane_step
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : depositTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, depositTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
      u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    ∃ (nextLeaves : Fin 8 → List Digest12) (newEvents : List InsertedLeafEvent),
      (∀ ev ∈ newEvents, ∃ (inputs : pair_forest.DepositInputsV1) (drv : deposit.DepositRequestV1)
          (a0 : solana_account_info.AccountInfo) (commitment leaf : Digest12) (laneId : U8) (hLt : laneId.val < 8)
          (hComm : aspis_statement.pool_v1.format.pool_v1_note_commitment drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt = .ok commitment)
          (hDepLane : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
            .ok (.Ok (UScalar.ofNatCore laneId.val (by scalar_tac))))
          (hPair : ∃ w, aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok w) ∧
                        aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest w = .ok (.Ok leaf)),
          pair_forest.load_deposit_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
          pair_forest.decode_pair_forest_deposit_instruction_v1 data = .ok (.Ok drv) ∧
          Slice.index_usize accounts 0#usize = .ok a0 ∧ a0.key = master ∧
          ev = .deposit ⟨laneId.val, hLt⟩ drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt commitment leaf hComm hDepLane hPair) ∧
      LaneHistoryStep laneLeaves nextLeaves newEvents ∧
      PoolTreeStateInv pool master masterBytes laneKeys nextLeaves (newEvents ++ events) snapshots root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, _⟩ := deposit_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId
    solana accounts data rent r0 r1 log hSrc
  have hSrc' := hSrc
  unfold depositTrace at hSrc'
  obtain ⟨rLoad, hLoad, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases rLoad with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok inputs =>
  dsimp only at hSrc'
  obtain ⟨aiLa, hAiLa, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨aiPa0, hAiPa0, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨isNat, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨rSel, hSel, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases rSel with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok selected =>
  rcases selected with ⟨mode, tokStart, expCnt⟩; dsimp only at hSrc'
  obtain ⟨rPlan, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases rPlan with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok plan =>
  dsimp only at hSrc'
  obtain ⟨⟨r3, rt1⟩, log1, hPrepT, hSrc'⟩ := trace_bind_inv _ _ _ _ hSrc'
  cases r3 with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok prepared =>
  rcases prepared with ⟨wPageIdx, createdLen, updNat⟩; dsimp only at hSrc'
  obtain ⟨r4, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases r4 with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok plan1 =>
  dsimp only at hSrc'
  obtain ⟨⟨r5, rt2⟩, log2, hSettleT, hSrc'⟩ := trace_bind_inv _ _ _ _ hSrc'
  cases r5 with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok _ =>
  dsimp only at hSrc'
  obtain ⟨r6, log3, hDW, hSrc'⟩ := trace_bind_inv _ _ _ _ hSrc'
  have ⟨hEnd, hLogEq⟩ := trace_pure_ok_inv _ _ _ _ hSrc'
  have hR6Ok : r6 = .Ok () := (Prod.mk.inj hEnd).1
  subst hR6Ok; subst hLogEq
  unfold prepare_deposit_writable_page_v1Trace at hPrepT
  unfold settle_deposit_transfer_v1Trace at hSettleT
  obtain ⟨pre, hPrepRun, hPreEq⟩ := collect_inv _ Entry.pool [] _ _ _ hPrepT
  obtain ⟨post, _, hPostEq⟩ := collect_inv _ Entry.pool log1 _ _ _ hSettleT
  simp only [List.nil_append] at hPreEq
  have hMidLog : log2 = (pre ++ post).map Entry.pool := by rw [hPostEq, hPreEq, List.map_append]
  have hWPage : (∀ prep b, mode = .FreshGenesis prep b → wPageIdx = 2#usize) ∧
      (∀ hdr, mode = .ExistingSamePage hdr → wPageIdx = 2#usize) ∧
      (∀ prep pn b, mode = .FreshRollover prep pn b → wPageIdx = 3#usize) := by
    refine ⟨?_, ?_, ?_⟩
    · intro prep b hM
      rw [hM] at hPrepRun
      unfold pair_forest.prepare_deposit_writable_page_v1 pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX at hPrepRun
      cases isNat with
      | true =>
        simp only [↓reduceIte] at hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨⟨rP, _⟩, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨cfP, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        cases cfP with
        | Break res =>
          obtain ⟨_, hFR, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
          have hOk := (Prod.mk.inj (Result.ok_injective hPrepRun)).1
          rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
        | Continue _ =>
          have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hPrepRun))
          exact (congrArg Prod.fst hp).symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨⟨rP, _⟩, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨cfP, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        cases cfP with
        | Break res =>
          obtain ⟨_, hFR, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
          have hOk := (Prod.mk.inj (Result.ok_injective hPrepRun)).1
          rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
        | Continue _ =>
          have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hPrepRun))
          exact (congrArg Prod.fst hp).symm
    · intro hdr hM
      rw [hM] at hPrepRun
      unfold pair_forest.prepare_deposit_writable_page_v1 pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX at hPrepRun
      have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hPrepRun))
      exact (congrArg Prod.fst hp).symm
    · intro prep pn b hM
      rw [hM] at hPrepRun
      unfold pair_forest.prepare_deposit_writable_page_v1 at hPrepRun
      cases isNat with
      | true =>
        simp only [↓reduceIte] at hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨⟨rP, _⟩, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨cfP, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        cases cfP with
        | Break res =>
          obtain ⟨_, hFR, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
          have hOk := (Prod.mk.inj (Result.ok_injective hPrepRun)).1
          rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
        | Continue _ =>
          have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hPrepRun))
          exact (congrArg Prod.fst hp).symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨⟨rP, _⟩, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨cfP, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        cases cfP with
        | Break res =>
          obtain ⟨_, hFR, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
          have hOk := (Prod.mk.inj (Result.ok_injective hPrepRun)).1
          rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
        | Continue _ =>
          have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hPrepRun))
          exact (congrArg Prod.fst hp).symm
  -- Peel `depositWrites` into lane write + `rootWrites`
  unfold depositWrites at hDW
  obtain ⟨aiLane, hAiLane, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  obtain ⟨⟨pageIdx, pageWrite, pageErr⟩, hMode, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  obtain ⟨aiPage, hAiPage, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  obtain ⟨rL0, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW; cases rL0 with | Err _ => dsimp only at hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | Ok len0 =>
  dsimp only at hDW
  obtain ⟨rL1, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW; cases rL1 with | Err _ => dsimp only at hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | Ok len1 =>
  dsimp only at hDW
  obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  obtain ⟨laneLen, hLaneLen, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  obtain ⟨bF0, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  cases bF0 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hDW; obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | true =>
  simp only [↓reduceIte] at hDW
  obtain ⟨bF1, hFits1, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  cases bF1 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hDW; obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | true =>
  simp only [↓reduceIte] at hDW
  obtain ⟨laneSlice, hLaneSlice, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  unfold AspisRefine.Pool.Combined30.write at hDW
  obtain ⟨rLaneWr, hLaneWr, hDW⟩ := trace_emit_inv _ _ _ _ _ hDW
  cases rLaneWr with | Err _ => dsimp only at hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | Ok _ =>
  dsimp only at hDW
  have hL768 : laneLen = 768#usize := Result.ok_injective (hLaneLen.symm.trans LeafTreeCore.lane_bytes_const_768)
  subst hL768
  have hLSVal : laneSlice = Array.to_slice inputs.next_lane_image := (Result.ok_injective hLaneSlice).symm
  subst hLSVal
  -- Step 1: Extract `deposit_load_extract` & `deposit_page_safe_extract`
  obtain ⟨a0, a1, maBytes, commitment, leaf, laneId, drv, hA0, hA1, hDrv, hToB, hComm, hDepLane, hLidLt,
    hA1Own, hA1Dec, hA1Master, hA1Lid, hCapLt, hLeafEq, hLeafCanon, hPrepApp⟩ :=
    deposit_load_extract eqRow cellBytes carried root pool accounts data hEntryOwner hEntryData inputs hLoad
  unfold pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX at hAiLa hAiLane
  unfold pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX at hAiPa0
  have hAiLaEq : aiLa = a1 := Result.ok_injective (hAiLa.symm.trans hA1)
  have hAiLaneEq : aiLane = a1 := Result.ok_injective (hAiLane.symm.trans hA1)
  subst aiLa; subst aiLane
  obtain ⟨hPageNe, hPageAppendOL, hPagePref1, hPagePref2⟩ :=
    deposit_page_safe_extract eqRow cellBytes carried pool master masterBytes laneKeys laneLeaves events snapshots
      root.pre hInv accounts a1 aiPa0 inputs isNat mode tokStart expCnt wPageIdx
      hEntryOwner hEntryData hAiPa0 hSel hWPage pageIdx pageWrite pageErr aiPage hMode hAiPage
  -- Step 2: Extract `rwLog` and `log3 = log2 ++ (laneWrite :: rwLog)` via `rootWrites` shape!
  have hRWShape : ∃ rwLog, log3 = log2 ++ (Entry.WRITE a1 0#usize 768#usize (Array.to_slice inputs.next_lane_image) (.Ok ()) :: rwLog) := by
    cases pageWrite with
    | AppendOne app =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hDW; try dsimp only at hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨r1, _, hDW⟩ := trace_emit_inv _ _ _ _ _ hDW
      cases r1 with | Err _ => dsimp only at hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | Ok _ =>
      dsimp only at hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hDW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
    | OneRootPrefix pref =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hDW; try dsimp only at hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hDW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
    | TwoRootPrefix pref =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hDW; try dsimp only at hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hDW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
  obtain ⟨rwLog0, hLogSplit0⟩ := hRWShape
  have hCpiF : ∀ e ∈ log2, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool := by
    intro e he; rw [hMidLog] at he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact ⟨c, rfl, hPoolCpi c (by rw [hLogSplit0]; exact List.mem_append_left _ (by rw [hMidLog]; exact List.mem_map.mpr ⟨c, hc, rfl⟩))⟩
  let st2 := fold u s v w root.pre log2
  have hInv2 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots st2 :=
    foreign_cpis_preserve_tree_inv pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow zeroAssign writeFrame log2 root.pre hCpiF hInv
  have hPoolStable2 : ∀ k, (root.pre k).copied_owner = pool →
      (st2 k).copied_owner = pool ∧ (st2 k).copied_data = (root.pre k).copied_data := by
    intro k hkO
    exact (fold_preserves_unwritten_pool_key pool u s v w ownerRow zeroAssign writeFrame root.pre log2 k
      (fun e he => by obtain ⟨c, rfl, hNe⟩ := hCpiF e he; exact hNe)).1 hkO
  -- Step 3: Case split on `a0.key = master` vs `a0.key ≠ master`!
  rw [hLogSplit0] at hBounds
  obtain ⟨_, hBSuf⟩ := (writeLogInBounds_append u s v w root.pre log2 _).mp hBounds
  obtain ⟨hBLane, hBRW⟩ := hBSuf
  have hLSub : (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hL768Len : (Array.to_slice inputs.next_lane_image).val.length = (768#usize).val := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  let stL := w a1 0#usize 768#usize (Array.to_slice inputs.next_lane_image) st2
  have hwdL := writeData a1 0#usize 768#usize (Array.to_slice inputs.next_lane_image) st2 (by scalar_tac) hLSub hBLane hLaneWr
  have hwdLs : ∀ k, k ≠ a1.key → stL k = st2 k := fun k hk => hwdL.2.2.2 k hk
  -- `a1` had length 768 at `st2` (Pool-owned `ASL8` at `root.pre`, stable across `log2`!), so `stL a1.key` = `Array.to_slice inputs.next_lane_image`!
  have hA1PreLen : (root.pre a1.key).copied_data.deref.val.length = 768 :=
    decode_lane_len_768 _ EmptyTable inputs.lane hA1Dec
  have hA1St2 := hPoolStable2 a1.key hA1Own
  have hStLA1Data : (stL a1.key).copied_data.deref = Array.to_slice inputs.next_lane_image :=
    write_zero_exact_slice_of_len w writeData a1 768#usize (Array.to_slice inputs.next_lane_image) st2
      hL768Len.symm hBLane hLaneWr
      (by rw [hwdL.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop, hA1St2.2, hA1PreLen]; simp)
  have hStLA1Own : (stL a1.key).copied_owner = pool := hwdL.1.trans hA1St2.1
  have hA1NeM : a1.key ≠ master := fun he => by
    rw [he, hInv.masterLen] at hA1PreLen; omega
  have hPageLenStL : ∀ app, pageWrite = .AppendOne app → (stL aiPage.key).copied_data.deref.val.length = 8256 := by
    intro app hA
    obtain ⟨hPO, hPL⟩ := hPageAppendOL app hA
    have hPSt2 := hPoolStable2 aiPage.key hPO
    have hPageNeA1 : aiPage.key ≠ a1.key := fun he => by rw [he, hA1PreLen] at hPL; omega
    rw [hwdLs aiPage.key hPageNeA1, hPSt2.2]; exact hPL
  by_cases hTarget : a0.key = master
  · -- Target Pool `master`!
    subst hTarget
    have hMaBytesEq : maBytes = masterBytes := Result.ok_injective (hToB.symm.trans hMasterBytes)
    subst hMaBytesEq
    obtain ⟨i', hIdEq, hKeyEq, hOldDec', hOldValid'⟩ :=
      poolTreeStateInv_decode_lane_strict_eq hInv a1.key inputs.lane hA1Own hA1Dec hA1Master
    have hIVal : i'.val = laneId.val := by rw [← hIdEq, hA1Lid]
    have hA1IsLane : a1.key = laneKeys i' := hKeyEq
    obtain ⟨laneOld, hOldDec, hOldValid⟩ := hInv.lanesValid i'
    have hLaneSame : inputs.lane = laneOld :=
      core.result.Result.Ok.inj (Result.ok_injective ((hA1IsLane ▸ hA1Dec).symm.trans hOldDec.2.1))
    rw [hLaneSame] at hPrepApp hCapLt hA1Dec hA1Master hA1Lid
    have hOldCanon : ∀ x ∈ laneLeaves i', CanonicalWords11 x := fun x hx => by
      obtain ⟨ev, hev, _, rfl⟩ := hInv.leavesFromEvents i' x hx
      exact hInv.eventsCanonical ev hev
    have hMasterNz : laneOld.master.val ≠ List.replicate 32 (0#u8) :=
      (decode_lane_field_bounds _ EmptyTable laneOld hOldDec.2.1).2.1
    obtain ⟨nextTree, hNextValid, hNextDec, hNextImgEq⟩ :=
      prepare_deposit_append_valid laneOld laneId leaf (laneLeaves i') inputs.append inputs.next_lane_image
        hOldValid hCapLt hOldCanon hLeafCanon hMasterNz hLidLt hPrepApp
    have hIValLt : i'.val < 2 ^ UScalarTy.U8.numBits := by
      have := i'.isLt; change i'.val < 2 ^ 8; omega
    have hLidEqU : laneId = UScalar.ofNatCore i'.val hIValLt := by
      apply UScalar.eq_of_val_eq; exact hIVal.symm
    have hDepLane' : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
        .ok (.Ok (UScalar.ofNatCore i'.val hIValLt)) := by
      rw [← hLidEqU]; exact hDepLane
    let evNew : InsertedLeafEvent :=
      .deposit i' drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt commitment leaf hComm hDepLane' hLeafEq
    let nextLeaves : Fin 8 → List Digest12 := fun i => if i = i' then laneLeaves i' ++ [leaf] else laneLeaves i
    have hInvStL : PoolTreeStateInv pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots stL := {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwdLs a0.key (Ne.symm hA1NeM)]; exact hInv2.masterPresent
      masterLen := by rw [hwdLs a0.key (Ne.symm hA1NeM)]; exact hInv2.masterLen
      lanesDistinct := hInv2.lanesDistinct
      lanesValid := fun i => by
        by_cases hi : i = i'
        · subst hi
          refine ⟨{ laneOld with lane_id := laneId, tree := nextTree }, ?_, by simp only [nextLeaves, ↓reduceIte]; exact hNextValid⟩
          refine ⟨hA1IsLane ▸ hStLA1Own, ?_, hOldDec.2.2.1, hLidEqU, ?_, hOldDec.2.2.2.2.2.1, hOldDec.2.2.2.2.2.2⟩
          · rw [← hA1IsLane, hStLA1Data]; exact hNextDec
          · rw [← hA1IsLane, hStLA1Data, hNextImgEq, hOldDec.2.2.1, hLidEqU]
        · have hNeKey : laneKeys i ≠ a1.key := fun he => hi (hInv2.lanesDistinct.1 i i' (he.trans hA1IsLane))
          obtain ⟨l, hD, hV⟩ := hInv2.lanesValid i
          exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwdLs (laneKeys i) hNeKey]; exact hD, by simpa [nextLeaves, hi] using hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = a1.key
        · subst hk; exact ⟨i', hA1IsLane⟩
        · rw [hwdLs k hk] at hAO hAHdr
          exact hInv2.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := by
        intro i x hx
        by_cases hi : i = i'
        · subst hi; simp only [nextLeaves, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
          rcases hx with hOld | rfl
          · obtain ⟨ev, hev, h1, h2⟩ := hInv2.leavesFromEvents i x hOld
            exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
          · exact ⟨evNew, List.mem_cons_self, rfl, rfl⟩
        · simp only [nextLeaves, hi, ↓reduceIte] at hx
          obtain ⟨ev, hev, h1, h2⟩ := hInv2.leavesFromEvents i x hx
          exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
      eventsCanonical := by
        intro ev hev; rcases List.mem_cons.mp hev with rfl | hOld
        · exact hLeafCanon
        · exact hInv2.eventsCanonical ev hOld
      snapshotsValid := by
        intro snap hSnap i x hx
        obtain ⟨ev, hev, h1, h2⟩ := hInv2.snapshotsValid snap hSnap i x hx
        exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = a1.key
        · subst hk; have h192 := decode_checkpoint_len_192 _ ck hCk.2.1
          rw [hStLA1Data] at h192
          simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] at h192
        · have hS := hwdLs k hk
          exact hInv2.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
    obtain ⟨rwLog, hLogEq, hRWPres⟩ :=
      rootWrites_preserves_tree_inv u s v w writeData pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots
        aiPage pageWrite len1 (log2 ++ [Entry.WRITE a1 0#usize 768#usize (Array.to_slice inputs.next_lane_image) (.Ok ())])
        log3 stL hFits1 hDW ⟨hPageNe, hPageLenStL, hPagePref1, hPagePref2⟩ hInvStL
    have hRWLogSame : rwLog = rwLog0 := by
      have h := hLogEq.symm.trans hLogSplit0
      rw [List.append_assoc] at h
      exact (List.cons.inj (List.append_cancel_left h)).2
    subst hRWLogSame
    have hInvFinal : PoolTreeStateInv pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots
        (fold u s v w root.pre log3) := by
      rw [hLogSplit0, fold_append]
      simpa [fold, List.foldl, effect, st2, stL] using hRWPres hBRW
    have hStep : LaneHistoryStep laneLeaves nextLeaves [evNew] := by
      simpa only [nextLeaves, evNew, InsertedLeafEvent.lane, InsertedLeafEvent.pairLeaf] using
        LaneHistoryStep.append (before := laneLeaves) evNew
    refine ⟨nextLeaves, [evNew], ?_, hStep, poolTreeStateInv_of_data_owner_eq hInvFinal hEp⟩
    intro ev hev; simp only [List.mem_singleton] at hev; subst hev
    have hFinSame : i' = ⟨laneId.val, hLidLt⟩ := Fin.ext hIVal
    have hDepLaneId : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
        .ok (.Ok (UScalar.ofNatCore laneId.val (by have := hLidLt; change laneId.val < 2 ^ 8; omega))) := by
      have hEqU : UScalar.ofNatCore laneId.val (by have := hLidLt; change laneId.val < 2 ^ 8; omega) = laneId :=
        UScalar.eq_of_val_eq rfl
      rw [hEqU]; exact hDepLane
    exact ⟨inputs, drv, a0, commitment, leaf, laneId, hLidLt, hComm, hDepLaneId, hLeafEq, hLoad, hDrv, hA0, rfl,
      by subst hFinSame; rfl⟩
  · -- Different Pool (`a0.key ≠ master`): `maBytes ≠ masterBytes` via adopted `SdkTypeModels.poolPubkeyBytes`!
    have hMaNe : maBytes ≠ masterBytes := by
      intro hSame
      have hNew1 := bytesRow.1 a0.key maBytes hToB
      have hNew2 := bytesRow.1 master masterBytes hMasterBytes
      rw [hSame] at hNew1
      exact hTarget (Result.ok_injective (hNew1.symm.trans hNew2))
    have hA1NeLane : ∀ i : Fin 8, a1.key ≠ laneKeys i := by
      intro i he
      obtain ⟨l, hD, _⟩ := hInv.lanesValid i
      rw [he] at hA1Dec
      have hSame := core.result.Result.Ok.inj (Result.ok_injective (hA1Dec.symm.trans hD.2.1))
      exact hMaNe (hA1Master.symm.trans (hSame ▸ hD.2.2.1))
    -- `inputs.next_lane_image = laneBytes3 maBytes ...` fails `HasMasterLaneHeader masterBytes`!
    have hNextNotHdr : ¬ HasMasterLaneHeader masterBytes (Array.to_slice inputs.next_lane_image) := by
      unfold pair_forest.prepare_deposit_append_v1 at hPrepApp
      rw [pair_table_image3, bind_ok] at hPrepApp
      obtain ⟨rA, _, hP1⟩ := bind_ok_inv _ _ _ hPrepApp
      obtain ⟨rA1, _, hP2⟩ := bind_ok_inv _ _ _ hP1
      obtain ⟨cfA, _, hP3⟩ := bind_ok_inv _ _ _ hP2
      cases cfA with | Break res => exact False.elim (from_residual_not_ok _ _ _ hP3) | Continue pVal =>
      rcases pVal with ⟨nt, app'⟩; dsimp only at hP3
      obtain ⟨rE, hEnc, hP4⟩ := bind_ok_inv _ _ _ hP3
      obtain ⟨rE1, hM3, hP5⟩ := bind_ok_inv _ _ _ hP4
      obtain ⟨cfE, hcfE, hP6⟩ := bind_ok_inv _ _ _ hP5
      cases cfE with | Break res => exact False.elim (from_residual_not_ok _ _ _ hP6) | Continue img =>
      have hR3 := try_branch_continue_inv rE1 img hcfE
      have hR2 := map_err_ok_inv _ rE () img (hM3.trans (congrArg Result.ok hR3))
      subst hR2
      have hPair := core.result.Result.Ok.inj (Result.ok_injective hP6)
      have hImgSame : img = inputs.next_lane_image := congrArg Prod.snd hPair
      rw [hImgSame] at hEnc
      have hEnc0 := hEnc
      unfold aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 at hEnc
      dsimp only at hEnc
      simp only [lift, bind_ok] at hEnc
      split at hEnc; · simp at hEnc
      obtain ⟨bz, hbz, hEnc⟩ := bind_ok_inv _ _ _ hEnc
      cases bz with | true => simp at hEnc | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hEnc
      obtain ⟨cap, hCap, hEnc⟩ := bind_ok_inv _ _ _ hEnc
      have hCapEq : cap = 1048576#u64 := Result.ok_injective (hCap.symm.trans pair_capacity_value3)
      subst hCapEq
      split at hEnc; · simp at hEnc
      rename_i hIdxLe
      obtain ⟨rV, hrV, hEnc⟩ := bind_ok_inv _ _ _ hEnc
      obtain ⟨cfV, hcfV, hEnc⟩ := bind_ok_inv _ _ _ hEnc
      cases cfV with | Break res => exact False.elim (from_residual_not_ok _ _ _ hEnc) | Continue treeImg =>
      have hTreeEncOk : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots nt EmptyTable = .ok (.Ok treeImg) := by
        rw [← try_branch_continue_inv rV treeImg hcfV]; exact hrV
      have hVOk : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots nt EmptyTable = .ok (.Ok ()) := by
        unfold aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots at hTreeEncOk
        obtain ⟨rv0, hrv0, hT⟩ := bind_ok_inv _ _ _ hTreeEncOk
        obtain ⟨cf0, hcf0, hT⟩ := bind_ok_inv _ _ _ hT
        cases cf0 with | Break _ => exact False.elim (from_residual_not_ok _ _ _ hT) | Continue _ =>
        rw [← try_branch_continue_inv rv0 () hcf0]; exact hrv0
      have hMNz : inputs.lane.master.val ≠ List.replicate 32 (0#u8) :=
        (decode_lane_field_bounds _ EmptyTable inputs.lane hA1Dec).2.1
      have hIdxLe' : nt.next_leaf_index.val ≤ 2 ^ 20 := by
        simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq] at hIdxLe; omega
      have hEncExact := lane_encode3 inputs.lane.master laneId inputs.lane.bump nt EmptyTable hMNz hLidLt hIdxLe' hVOk
      have hImgExact : inputs.next_lane_image = laneBytes3 inputs.lane.master laneId inputs.lane.bump nt :=
        core.result.Result.Ok.inj (Result.ok_injective (hEnc0.symm.trans hEncExact))
      rw [hImgExact, hA1Master]
      exact not_hasMasterLaneHeader_of_laneBytes3_ne masterBytes maBytes laneId inputs.lane.bump nt hMaNe
    have hInvStL : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots stL := {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwdLs master (Ne.symm hA1NeM)]; exact hInv2.masterPresent
      masterLen := by rw [hwdLs master (Ne.symm hA1NeM)]; exact hInv2.masterLen
      lanesDistinct := hInv2.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hInv2.lanesValid i
        exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwdLs (laneKeys i) (Ne.symm (hA1NeLane i))]; exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = a1.key
        · subst hk; rw [hStLA1Data] at hAHdr
          exact False.elim (hNextNotHdr hAHdr)
        · rw [hwdLs k hk] at hAO hAHdr
          exact hInv2.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hInv2.leavesFromEvents
      eventsCanonical := hInv2.eventsCanonical
      snapshotsValid := hInv2.snapshotsValid
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = a1.key
        · subst hk; have h192 := decode_checkpoint_len_192 _ ck hCk.2.1
          rw [hStLA1Data] at h192
          simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] at h192
        · have hS := hwdLs k hk
          exact hInv2.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
    obtain ⟨rwLog, hLogEq, hRWPres⟩ :=
      rootWrites_preserves_tree_inv u s v w writeData pool master masterBytes laneKeys laneLeaves events snapshots
        aiPage pageWrite len1 (log2 ++ [Entry.WRITE a1 0#usize 768#usize (Array.to_slice inputs.next_lane_image) (.Ok ())])
        log3 stL hFits1 hDW ⟨hPageNe, hPageLenStL, hPagePref1, hPagePref2⟩ hInvStL
    have hRWLogSame : rwLog = rwLog0 := by
      have h := hLogEq.symm.trans hLogSplit0
      rw [List.append_assoc] at h
      exact (List.cons.inj (List.append_cancel_left h)).2
    subst hRWLogSame
    have hInvFinal : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots
        (fold u s v w root.pre log3) := by
      rw [hLogSplit0, fold_append]
      simpa [fold, List.foldl, effect, st2, stL] using hRWPres hBRW
    exact ⟨laneLeaves, [], (fun _ h => nomatch h), .unchanged,
      poolTreeStateInv_of_data_owner_eq hInvFinal hEp⟩

theorem deposit_preserves_tree_inv
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : depositTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, depositTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
      u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    ∃ (nextLeaves : Fin 8 → List Digest12) (newEvents : List InsertedLeafEvent),
      (∀ ev ∈ newEvents, ∃ (inputs : pair_forest.DepositInputsV1) (drv : deposit.DepositRequestV1)
          (a0 : solana_account_info.AccountInfo) (commitment leaf : Digest12) (laneId : U8) (hLt : laneId.val < 8)
          (hComm : aspis_statement.pool_v1.format.pool_v1_note_commitment drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt = .ok commitment)
          (hDepLane : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
            .ok (.Ok (UScalar.ofNatCore laneId.val (by scalar_tac))))
          (hPair : ∃ w, aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok w) ∧
                        aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest w = .ok (.Ok leaf)),
          pair_forest.load_deposit_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
          pair_forest.decode_pair_forest_deposit_instruction_v1 data = .ok (.Ok drv) ∧
          Slice.index_usize accounts 0#usize = .ok a0 ∧ a0.key = master ∧
          ev = .deposit ⟨laneId.val, hLt⟩ drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt commitment leaf hComm hDepLane hPair) ∧
      PoolTreeStateInv pool master masterBytes laneKeys nextLeaves (newEvents ++ events) snapshots root.post := by
  obtain ⟨nextLeaves, newEvents, hEvents, _, hNext⟩ :=
    deposit_preserves_tree_inv_with_lane_step pool token system master masterBytes hMasterBytes
      eqRow bytesRow cellBytes carried builders tokenId hPoolNeSys hPoolNeTok u s v w
      ownerRow zeroAssign writeData writeFrame root hSucc accounts data rent r0 r1 log hSrc
      hFaithful hBounds hEntryOwner hEntryData laneKeys laneLeaves events snapshots hInv
  exact ⟨nextLeaves, newEvents, hEvents, hNext⟩

/-- **Handler 3 (`AS8C` `checkpoint`)**: records a `RecordedForestSnapshot` whose `globalRoot`
equals `forestGlobalRoot poolCompress poolEmptyLeaf laneLeaves` when `accounts[0].key = master`,
or preserves `PoolTreeStateInv` unchanged when targeting another Pool! -/
theorem checkpoint_preserves_tree_inv
    (pool system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (boxFromVec : BoxArrayFromVec8 Lane12)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : checkpointTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, checkpointTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
      u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    ∃ (extraSnaps : List (RecordedForestSnapshot pool master)),
      (∀ snap ∈ extraSnaps, snap.laneLeaves = laneLeaves) ∧
      PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events (extraSnaps ++ snapshots) root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, _⟩ := checkpoint_cpis_foreign builders pool hPoolNeSys
    solana accounts data rent r0 r1 log hSrc
  have hSrc' := hSrc
  unfold checkpointTrace at hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf0, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf0 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf1, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf1 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf2, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf2 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hSrc'
  obtain ⟨aiMa, hAiMa, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨iEnd, hIEnd, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨lanes, hLanes, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨aiCa, hAiCa, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf3, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf3 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hSrc'
  obtain ⟨r4c, hR4c, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf4, hcf4, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf4 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue plan =>
  dsimp only at hSrc'
  have hPlan : pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool aiMa lanes aiCa = .ok (.Ok plan) := by
    rw [← try_branch_continue_inv r4c plan hcf4]; exact hR4c
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf5, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf5 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hSrc'
  obtain ⟨⟨r6c, _⟩, log1, hCreateT, hSrc'⟩ := trace_bind_inv _ _ _ _ hSrc'
  cases r6c with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok _ =>
  dsimp only at hSrc'
  obtain ⟨r7c, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases r7c with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok ckLen =>
  dsimp only at hSrc'
  obtain ⟨r8c, log2, hCW, hSrc'⟩ := trace_bind_inv _ _ _ _ hSrc'
  have ⟨hEnd, hLogEq⟩ := trace_pure_ok_inv _ _ _ _ hSrc'
  have hR8Ok : r8c = .Ok () := (Prod.mk.inj hEnd).1
  subst hR8Ok; subst hLogEq
  unfold create_checkpoint_account_if_needed_v1Trace at hCreateT
  obtain ⟨pre, _, hPreEq⟩ := collect_inv _ Entry.pool [] _ _ _ hCreateT
  simp only [List.nil_append] at hPreEq
  -- Map `lanes[i]` to `accounts[1 + i]`
  have hLaneIdxMap : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
      Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
      ∃ j : Usize, Slice.index_usize accounts j = .ok a := by
    intro i a hIdx
    have h1Eq : pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX = 1#usize := by
      unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX; rfl
    have h8Eq : aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT = 8#usize := by
      unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT; rfl
    have hEnd9 : iEnd = 9#usize := by
      have hI := Result.ok_injective hIEnd; subst hI; rw [h1Eq, h8Eq]
      apply UScalar.val_eq_imp
      have hSz : 9 < UScalar.size .Usize := by simpa [Usize.size] using (9#usize).hSize
      have h1 : (1#usize).val = 1 := rfl; have h8 : (8#usize).val = 8 := rfl
      rw [Usize.wrapping_add_val_eq, h1, h8, Nat.mod_eq_of_lt (by omega)]; rfl
    have hLR := hLanes; rw [h1Eq, hEnd9] at hLR
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hLR
    by_cases hOkR : (1#usize : Usize) ≤ 9#usize ∧ (9#usize).val ≤ accounts.val.length
    · have hEqS : Slice.from (List.slice (1#usize).val (9#usize).val accounts.val) (by
        have := accounts.property; simp [List.slice]; omega) = lanes := by
        rw [if_pos ⟨hOkR.1, by simpa [Slice.len] using hOkR.2⟩] at hLR; exact Result.ok_injective hLR
      have hiLt : i.val < 8 := i.isLt
      let j : Usize := UScalar.ofNatCore (1 + i.val) (by scalar_tac)
      refine ⟨j, ?_⟩; rw [← hEqS] at hIdx
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hIdx ⊢
      simpa [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse, List.slice,
        List.getElem?_take, hiLt, List.getElem?_drop, j, UScalar.ofNatCore_val_eq, Nat.add_comm] using hIdx
    · rw [if_neg (by simpa [Slice.len] using hOkR)] at hLR; exact False.elim (fail_not_ok hLR)
  have hLanesOwn : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
      Slice.index_usize lanes (UScalar.ofNatCore i.val (by scalar_tac)) = .ok a →
      a.owner = (root.pre a.key).copied_owner := fun i a hIdx =>
    let ⟨j, hj⟩ := hLaneIdxMap i a hIdx; hEntryOwner j a hj
  have hLanesData : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
      Slice.index_usize lanes (UScalar.ofNatCore i.val (by scalar_tac)) = .ok a →
      cellBytes a.data = (root.pre a.key).copied_data.deref := fun i a hIdx =>
    let ⟨j, hj⟩ := hLaneIdxMap i a hIdx; hEntryData j a hj
  obtain ⟨ck, rec, hToB, hRecPre, hRecRoot, hRecSeq, hDecImg⟩ :=
    checkpoint_plan_extract eqRow boxFromVec cellBytes carried root.pre pool aiMa aiCa lanes
      hLanesOwn hLanesData plan hPlan
  obtain ⟨hMNz, hM2, prepCk, hFrCk⟩ := checkpoint_plan_magic_and_fresh pool aiMa aiCa lanes plan hPlan
  -- Peel `checkpointWrites`
  unfold checkpointWrites at hCW
  obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  obtain ⟨cfM, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  cases cfM with | Break res => dsimp only at hCW; obtain ⟨rE, hrE, heq⟩ := bind_ok_inv _ _ _ hCW; have hOk : rE = .Ok () := (Prod.mk.inj (Result.ok_injective heq)).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hCW
  obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  obtain ⟨bCk, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  cases bCk with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hCW; obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW; cases (trace_pure_ok_inv _ _ _ _ hCW).1 | true =>
  simp only [↓reduceIte] at hCW
  obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  obtain ⟨bMs, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  cases bMs with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hCW; obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW; cases (trace_pure_ok_inv _ _ _ _ hCW).1 | true =>
  simp only [↓reduceIte] at hCW
  obtain ⟨sCk, hSCk, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  unfold AspisRefine.Pool.Combined30.write at hCW
  obtain ⟨rCkWr, hCkWr, hCW⟩ := trace_emit_inv _ _ _ _ _ hCW
  cases rCkWr with | Err _ => dsimp only at hCW; cases (trace_pure_ok_inv _ _ _ _ hCW).1 | Ok _ =>
  dsimp only at hCW
  obtain ⟨sMs, hSMs, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  obtain ⟨hMsWr, hLogForm⟩ := trace_emit_end _ _ _ _ _ hCW
  rw [hLogForm] at hBounds hPoolCpi
  have hSCkEq : sCk = Array.to_slice plan.checkpoint_image := (Result.ok_injective hSCk).symm
  have hSMsEq : sMs = Array.to_slice plan.next_master_image := (Result.ok_injective hSMs).symm
  subst hSCkEq; subst hSMsEq
  have hCkSub : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES).val -
      (0#usize).val = (Array.to_slice plan.checkpoint_image).val.length := by
    simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
      Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hMsSub : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES).val -
      (0#usize).val = (Array.to_slice plan.next_master_image).val.length := by
    simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
      Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hCkLen192 : (Array.to_slice plan.checkpoint_image).val.length = 192 := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hMsLen384 : (Array.to_slice plan.next_master_image).val.length = 384 := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  -- Step 1: Foreign CPIs `log1 = pre.map Entry.pool` preserve `PoolTreeStateInv`
  simp only [List.append_assoc] at hBounds ⊢
  rw [writeLogInBounds_append] at hBounds
  obtain ⟨_, hBSuf⟩ := hBounds
  have hCpiF : ∀ e ∈ log1, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool := by
    intro e he; rw [hPreEq] at he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact ⟨c, rfl, hPoolCpi c (by simp only [List.append_assoc, List.mem_append, hPreEq]; exact Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))⟩
  let st0 := fold u s v w root.pre log1
  have hInv0 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots st0 :=
    foreign_cpis_preserve_tree_inv pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow zeroAssign writeFrame log1 root.pre hCpiF hInv
  -- `aiCa` is a fresh PDA -> `aiCa.key ≠ master` AND `∀ i, aiCa.key ≠ laneKeys i`!
  have hCaNeM : aiCa.key ≠ master := fun he =>
    fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool aiCa
      (hEntryOwner _ aiCa hAiCa) (hEntryData _ aiCa hAiCa) plan.checkpoint _ prepCk hFrCk (he ▸ hInv.masterPresent)
  have hCaNeL : ∀ i : Fin 8, aiCa.key ≠ laneKeys i := fun i he =>
    fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool aiCa
      (hEntryOwner _ aiCa hAiCa) (hEntryData _ aiCa hAiCa) plan.checkpoint _ prepCk hFrCk (he ▸ poolTreeStateInv_lane_nonzero hInv i)
  -- `aiMa` cannot be any `laneKeys i` (since `aiMa` decodes as master = 384 B, or check via `plan_pair_forest_checkpoint_accounts_v1`!)
  -- Even cleaner: in `hCW`, `aiMa` is written with `next_master_image` (byte 2 = 77 `'M'`) and `aiMa.key` cannot be `laneKeys i` because `decode_master_account` in `plan_pair_forest_checkpoint_accounts_v1` checked `len = 384 ≠ 768`!
  have hMaLen384 : (root.pre aiMa.key).copied_data.deref.val.length = 384 := by
    unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1 at hPlan
    by_cases hLNe : (Slice.len lanes != aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT) = true
    · rw [if_pos hLNe] at hPlan; dsimp only at hPlan; split at hPlan <;> simp at hPlan
    · rw [if_neg hLNe] at hPlan
      obtain ⟨rU, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      obtain ⟨cfU, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      cases cfU with | Break res => exact False.elim (from_residual_not_ok _ _ _ hPlan) | Continue _ =>
      obtain ⟨rDM, hrDM, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      obtain ⟨cfDM, hcfDM, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      cases cfDM with | Break res => exact False.elim (from_residual_not_ok _ _ _ hPlan) | Continue mVal =>
      have hDMBox : pair_forest.decode_checkpoint_master_box_v1 pool aiMa = .ok (.Ok mVal) := by
        rw [← try_branch_continue_inv rDM mVal hcfDM]; exact hrDM
      have hDMOk : pair_forest.decode_master_account pool aiMa true = .ok (.Ok mVal) := by
        unfold pair_forest.decode_checkpoint_master_box_v1 at hDMBox
        obtain ⟨rM0, hrM0, hDMBox⟩ := bind_ok_inv _ _ _ hDMBox
        obtain ⟨cfM0, hcfM0, hDMBox⟩ := bind_ok_inv _ _ _ hDMBox
        cases cfM0 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hDMBox) | Continue v =>
        have hv := core.result.Result.Ok.inj (Result.ok_injective hDMBox); subst hv
        rw [← try_branch_continue_inv rM0 v hcfM0]; exact hrM0
      unfold pair_forest.decode_master_account at hDMOk
      obtain ⟨rO, _, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
      obtain ⟨cfO, _, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
      cases cfO with | Break res => exact False.elim (from_residual_not_ok _ _ _ hDMOk) | Continue _ =>
      by_cases hSig : aiMa.is_signer = true
      · rw [if_pos hSig] at hDMOk; simp at hDMOk
      · rw [if_neg hSig] at hDMOk
        obtain ⟨⟨rB, _⟩, hBor, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
        cases rB with | Err _ => simp at hDMOk | Ok ref =>
        obtain ⟨sl, hDeref, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
        obtain ⟨rDec, hrDec, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
        obtain ⟨rMap, hrMap, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
        obtain ⟨cfD, hcfD, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
        cases cfD with | Break res => exact False.elim (from_residual_not_ok _ _ _ hDMOk) | Continue mv =>
        have hDecM : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 sl = .ok (.Ok mv) := by
          have h1 := try_branch_continue_inv rMap mv hcfD
          have h0 := map_err_ok_inv _ rDec () mv (hrMap.trans (congrArg Result.ok h1))
          rw [← h0]; exact hrDec
        have hSlEq : sl = (root.pre aiMa.key).copied_data.deref :=
          (carried aiMa ref _ sl hBor hDeref).trans (hEntryData _ aiMa hAiMa)
        rw [← hSlEq]
        unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 at hDecM
        by_cases hNe384 : (Slice.len sl != aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES) = true
        · rw [if_pos hNe384] at hDecM; simp at hDecM
        · have hF := Bool.eq_false_iff.mpr hNe384
          have hEq := bne_eq_false_iff_eq.mp hF
          have hv := congrArg UScalar.val hEq
          simpa [Slice.len, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES] using hv
  have hMaNeL : ∀ i : Fin 8, aiMa.key ≠ laneKeys i := fun i he => by
    have := poolTreeStateInv_lane_len hInv i; rw [he, this] at hMaLen384; omega
  let st1 := w aiCa 0#usize aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
    (Array.to_slice plan.checkpoint_image) st0
  let st2 := w aiMa 0#usize aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
    (Array.to_slice plan.next_master_image) st1
  have hFoldEq2 : fold u s v w root.pre log2 = st2 := by
    rw [hLogForm, List.append_assoc, fold_append]; rfl
  have hwdCk := writeData aiCa 0#usize _ (Array.to_slice plan.checkpoint_image) st0 (Nat.zero_le _) hCkSub hBSuf.1 hCkWr
  have hwdMs := writeData aiMa 0#usize _ (Array.to_slice plan.next_master_image) st1 (Nat.zero_le _) hMsSub hBSuf.2.1 hMsWr
  have hwdCks : ∀ k, k ≠ aiCa.key → st1 k = st0 k := fun k hk => hwdCk.2.2.2 k hk
  have hwdMss : ∀ k, k ≠ aiMa.key → st2 k = st1 k := fun k hk => hwdMs.2.2.2 k hk
  have hCkByte67 : (Array.to_slice plan.checkpoint_image).val[2]? = some 67#u8 :=
    decode_checkpoint_byte2_67 _ ck hDecImg
  -- Step 2: Case split on `aiMa.key = master` vs `aiMa.key ≠ master`!
  by_cases hMasterEq : aiMa.key = master
  · subst hMasterEq
    -- Prove `rec.globalRoot = forestGlobalRoot poolCompress poolEmptyLeaf laneLeaves`!
    have hGlobalEq : rec.globalRoot = forestGlobalRoot poolCompress poolEmptyLeaf laneLeaves := by
      have hRootEq := pool_global_root_ok_eq_forestSuperRoot
        (arrayOfFin8 (fun i => (rec.laneStates i).tree.root)) rec.globalRoot rec.globalRootEq
      rw [hRootEq]
      unfold forestGlobalRoot
      congr 1; funext i
      have hLD := rec.lanesHeld i
      rw [hRecPre] at hLD
      obtain ⟨hOwnI, bmpI, hDecInvI⟩ := hLD
      obtain ⟨j, hjId, _, _, hValidJ⟩ :=
        poolTreeStateInv_decode_lane_inv_eq hInv hMasterBytes (rec.laneKeys i)
          (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) bmpI (rec.laneStates i) hOwnI hDecInvI
      have hji : j = i := Fin.ext (by simpa using hjId.symm)
      subst j
      have hAtI : (arrayOfFin8 (fun k => (rec.laneStates k).tree.root)).val[i.val]'(by simp) =
          (rec.laneStates i).tree.root := by
        rcases i with ⟨idx, hIdx⟩; interval_cases idx <;> rfl
      rw [hAtI]
      exact hValidJ.2.2.1
    let newSnap : RecordedForestSnapshot pool aiMa.key := {
      globalRoot := rec.globalRoot
      checkpointSeq := rec.checkpointSeq
      laneLeaves := laneLeaves
      hGlobal := hGlobalEq
      hCap := fun i => by obtain ⟨_, _, hV⟩ := hInv.lanesValid i; exact hV.1 ▸ hV.2.1
    }
    -- Build `PoolTreeStateInv` on `st2` with `newSnap :: snapshots`!
    have hMasterPostLen : (st2 aiMa.key).copied_data.deref.val.length = 384 := by
      have h1Len : (st1 aiMa.key).copied_data.deref.val.length = 384 := by
        rw [hwdCks aiMa.key (Ne.symm hCaNeM)]; exact hInv0.masterLen
      rw [hwdMs.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop, h1Len, hMsLen384]
      simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES]
    have hMasterPostExact : (st2 aiMa.key).copied_data.deref = Array.to_slice plan.next_master_image :=
      write_zero_exact_slice_of_len w writeData aiMa _ (Array.to_slice plan.next_master_image) st1
        (by rw [hMsLen384]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])
        hBSuf.2.1 hMsWr (hMasterPostLen.trans hMsLen384.symm)
    have hInv2 : PoolTreeStateInv pool aiMa.key masterBytes laneKeys laneLeaves events (newSnap :: snapshots) st2 := {
      masterPresent := ⟨hwdMs.1.trans (by rw [hwdCks aiMa.key (Ne.symm hCaNeM)]; exact hInv0.masterPresent.1),
        hMasterPostExact ▸ hMNz⟩
      masterLen := hMasterPostLen
      lanesDistinct := hInv0.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hInv0.lanesValid i
        exact ⟨l, by
          unfold LaneAccountDecodesAs
          rw [hwdMss (laneKeys i) (Ne.symm (hMaNeL i)), hwdCks (laneKeys i) (Ne.symm (hCaNeL i))]
          exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hkM : k = aiMa.key
        · subst hkM
          exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes aiMa _ (Array.to_slice plan.next_master_image)
            st1 (by rw [hMsLen384]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])
            hBSuf.2.1 hMsWr ⟨77#u8, hM2, by decide⟩ hAHdr)
        · rw [hwdMss k hkM] at hAO hAHdr
          by_cases hkC : k = aiCa.key
          · subst hkC
            exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes aiCa _ (Array.to_slice plan.checkpoint_image)
              st0 (by rw [hCkLen192]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES])
              hBSuf.1 hCkWr ⟨67#u8, hCkByte67, by decide⟩ hAHdr)
          · rw [hwdCks k hkC] at hAO hAHdr
            exact hInv0.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hInv0.leavesFromEvents
      eventsCanonical := hInv0.eventsCanonical
      snapshotsValid := by
        intro snap hSnap i x hx
        rcases List.mem_cons.mp hSnap with rfl | hOld
        · exact hInv0.leavesFromEvents i x hx
        · exact hInv0.snapshotsValid snap hOld i x hx
      checkpointsBacked := by
        intro k ck' hCk'
        by_cases hkM : k = aiMa.key
        · subst hkM
          exact False.elim (write_zero_non_checkpoint_byte2_not_checkpoint w writeData aiMa _
            (Array.to_slice plan.next_master_image) st1
            (by rw [hMsLen384]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])
            hBSuf.2.1 hMsWr ⟨77#u8, hM2, by decide⟩ ck' hCk'.2.1)
        · have hS1 := hwdMss k hkM
          have hCk1 : CheckpointAccountDecodes pool masterBytes st1 k ck' := ⟨hS1 ▸ hCk'.1, hS1 ▸ hCk'.2.1, hCk'.2.2⟩
          by_cases hkC : k = aiCa.key
          · subst hkC
            have hLen192 := decode_checkpoint_len_192 _ ck' hCk1.2.1
            have hExact := write_zero_exact_slice_of_len w writeData aiCa _ (Array.to_slice plan.checkpoint_image) st0
              (by rw [hCkLen192]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES])
              hBSuf.1 hCkWr (hLen192.trans hCkLen192.symm)
            have hSameCk : ck' = ck := core.result.Result.Ok.inj (Result.ok_injective ((hExact ▸ hCk1.2.1).symm.trans hDecImg))
            subst hSameCk
            exact ⟨newSnap, List.mem_cons_self, hRecRoot.symm, hRecSeq.symm⟩
          · have hS0 := hwdCks k hkC
            obtain ⟨sn, hSn, h1, h2⟩ := hInv0.checkpointsBacked k ck' ⟨hS0 ▸ hCk1.1, hS0 ▸ hCk1.2.1, hCk1.2.2⟩
            exact ⟨sn, List.mem_cons_of_mem _ hSn, h1, h2⟩
    }
    refine ⟨[newSnap], fun sn h => by simp at h; subst h; rfl,
      poolTreeStateInv_of_data_owner_eq hInv2 (fun k => by rw [← hFoldEq2]; exact hEp k)⟩
  · -- Different Pool (`aiMa.key ≠ master`): `ck.master ≠ masterBytes` via `bytesRow`!
    have hMaNeBytes : ck.master ≠ masterBytes := by
      intro hSame
      have hNew1 := bytesRow.1 aiMa.key ck.master hToB
      have hNew2 := bytesRow.1 master masterBytes hMasterBytes
      rw [hSame] at hNew1
      exact hMasterEq (Result.ok_injective (hNew1.symm.trans hNew2))
    have hInv2 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots st2 := {
      masterPresent := by
        unfold PoolNonzeroAccount
        rw [hwdMss master (Ne.symm hMasterEq), hwdCks master (Ne.symm hCaNeM)]
        exact hInv0.masterPresent
      masterLen := by
        rw [hwdMss master (Ne.symm hMasterEq), hwdCks master (Ne.symm hCaNeM)]
        exact hInv0.masterLen
      lanesDistinct := hInv0.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hInv0.lanesValid i
        exact ⟨l, by
          unfold LaneAccountDecodesAs
          rw [hwdMss (laneKeys i) (Ne.symm (hMaNeL i)), hwdCks (laneKeys i) (Ne.symm (hCaNeL i))]
          exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hkM : k = aiMa.key
        · subst hkM
          exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes aiMa _ (Array.to_slice plan.next_master_image)
            st1 (by rw [hMsLen384]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])
            hBSuf.2.1 hMsWr ⟨77#u8, hM2, by decide⟩ hAHdr)
        · rw [hwdMss k hkM] at hAO hAHdr
          by_cases hkC : k = aiCa.key
          · subst hkC
            exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes aiCa _ (Array.to_slice plan.checkpoint_image)
              st0 (by rw [hCkLen192]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES])
              hBSuf.1 hCkWr ⟨67#u8, hCkByte67, by decide⟩ hAHdr)
          · rw [hwdCks k hkC] at hAO hAHdr
            exact hInv0.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hInv0.leavesFromEvents
      eventsCanonical := hInv0.eventsCanonical
      snapshotsValid := hInv0.snapshotsValid
      checkpointsBacked := by
        intro k ck' hCk'
        by_cases hkM : k = aiMa.key
        · subst hkM
          exact False.elim (write_zero_non_checkpoint_byte2_not_checkpoint w writeData aiMa _
            (Array.to_slice plan.next_master_image) st1
            (by rw [hMsLen384]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])
            hBSuf.2.1 hMsWr ⟨77#u8, hM2, by decide⟩ ck' hCk'.2.1)
        · have hS1 := hwdMss k hkM
          have hCk1 : CheckpointAccountDecodes pool masterBytes st1 k ck' := ⟨hS1 ▸ hCk'.1, hS1 ▸ hCk'.2.1, hCk'.2.2⟩
          by_cases hkC : k = aiCa.key
          · subst hkC
            have hLen192 := decode_checkpoint_len_192 _ ck' hCk1.2.1
            have hExact := write_zero_exact_slice_of_len w writeData aiCa _ (Array.to_slice plan.checkpoint_image) st0
              (by rw [hCkLen192]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES])
              hBSuf.1 hCkWr (hLen192.trans hCkLen192.symm)
            have hSameCk : ck' = ck := core.result.Result.Ok.inj (Result.ok_injective ((hExact ▸ hCk1.2.1).symm.trans hDecImg))
            exact False.elim (hMaNeBytes (hSameCk ▸ hCk1.2.2))
          · have hS0 := hwdCks k hkC
            exact hInv0.checkpointsBacked k ck' ⟨hS0 ▸ hCk1.1, hS0 ▸ hCk1.2.1, hCk1.2.2⟩
    }
    exact ⟨[], (fun _ h => nomatch h), poolTreeStateInv_of_data_owner_eq hInv2 (fun k => by rw [← hFoldEq2]; exact hEp k)⟩

private theorem foreign_settle_spl {R : Type}
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (maSettle : solana_account_info.AccountInfo)
    (start : Usize) (sp : vault.LegacyWithdrawalTransferPlanV1)
    (hTokEq : sp.instruction.program_id = token)
    (r s : R) (post : List (CallRecord R))
    (hSettle : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r, []) accounts maSettle start (some (.Spl sp)) =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
  obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  obtain ⟨⟨r0, _⟩, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective hSettle)).1
  | Ok infos =>
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨⟨r1, ⟨s1, l1⟩⟩, hInv, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    simp only [logged] at hInv
    obtain ⟨⟨r1', s1'⟩, _, hInvEq⟩ := bind_ok_inv _ _ _ hInv
    have hInvP := Prod.mk.inj (Result.ok_injective hInvEq)
    have hL1Eq : l1 = [CallRecord.invoke_signed_copy_two_v1 r s1' sp.instruction _ _ 0#usize 2#usize r1'] :=
      (Prod.mk.inj hInvP.2).2.symm
    obtain ⟨cf1, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    cases cf1 with
    | Break _ =>
      dsimp only at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hPostEq : post = l1 := (Prod.mk.inj hP.2).2.symm
      rw [hPostEq, hL1Eq]
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      simp only [instruction]; rw [hTokEq]; exact hPoolNeTok.symm
    | Continue _ =>
      dsimp only at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hPostEq : post = l1 := (Prod.mk.inj hP.2).2.symm
      rw [hPostEq, hL1Eq]
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      simp only [instruction]; rw [hTokEq]; exact hPoolNeTok.symm

private theorem foreign_settle_withdrawal {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token) (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (maPlan maSettle : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (isNative : Bool) (rent : solana_rent.Rent)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (hPlan : pair_forest.plan_terminal_withdrawal_v1 pool accounts maPlan master req start hints isNative rent = .ok (.Ok plan))
    (r s : R) (post : List (CallRecord R))
    (hSettle : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r, []) accounts maSettle start plan =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  cases plan with
  | none =>
    unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
    have hP := Prod.mk.inj (Result.ok_injective hSettle)
    have hEmpty : post = [] := (Prod.mk.inj hP.2).2.symm
    subst hEmpty; intro _ h; cases h
  | some tw =>
    cases tw with
    | Native np =>
      unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hEmpty : post = [] := (Prod.mk.inj hP.2).2.symm
      subst hEmpty; intro _ h; cases h
    | Spl sp =>
      have hNotNative : isNative = false := by
        cases isNative with
        | false => rfl
        | true =>
          unfold pair_forest.plan_terminal_withdrawal_v1 at hPlan
          cases hp : req.public with
          | PrivateTransfer _ => rw [hp] at hPlan; simp at hPlan
          | Withdrawal _ =>
            rw [hp] at hPlan; simp only [↓reduceIte] at hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨rN, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨cfN, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            cases cfN with
            | Break res => exact False.elim (from_residual_not_ok _ res _ hPlan)
            | Continue _ => dsimp only at hPlan; cases Result.ok_injective hPlan
      subst hNotNative
      obtain ⟨_, _, _, _, _, hTC, _⟩ :=
        AspisRefine.Pool.VaultConfig.Prefix8.terminal_domain8 eqRow metas pool accounts maPlan master req start hints rent sp hPlan
      have hTokEq : sp.instruction.program_id = token := Result.ok_injective (hTC.1.symm.trans tokenId)
      exact foreign_settle_spl pool token hPoolNeTok inst accounts maSettle start sp hTokEq r s post hSettle

private theorem plan_terminal_fee_spl_program_id
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (token : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (ma : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool) (rent : solana_rent.Rent)
    (raw : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 pool accounts ma master req start hints withdrawal false rent =
      .ok (.Ok (.Spl raw))) :
    raw.instruction.program_id = token := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  obtain ⟨⟨feeAmt, payout⟩, _, h⟩ := bind_ok_inv _ _ _ h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf0, _, h⟩ := bind_ok_inv _ _ _ h
  cases cf0 with
  | Break res => exact False.elim (from_residual_not_ok _ res _ h)
  | Continue _ =>
    dsimp only at h
    obtain ⟨s5, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨p, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨vbhv, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv _ _ _ h
    cases cf1 with
    | Break res => exact False.elim (from_residual_not_ok _ res _ h)
    | Continue val =>
      dsimp only at h
      have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
      cases hOk
      have hPlan : vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool ma.key master.identity s5 p feeAmt (some vbhv) =
          .ok (.Ok raw) := by
        rw [← try_branch_continue_inv r1 raw hcf1]; exact hr1
      obtain ⟨_, _, _, _, _, _, _, hTC⟩ :=
        AspisRefine.Pool.VaultConfig.Prefix8.identity_domain8 eqRow metas pool ma.key p master.identity s5 feeAmt (some vbhv) raw hPlan
      exact Result.ok_injective (hTC.1.symm.trans tokenId)

private theorem foreign_settle_fee {R : Type}
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (ma : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool)
    (fp : vault.LegacyWithdrawalTransferPlanV1)
    (hTokProg : fp.instruction.program_id = token)
    (r s : R) (post : List (CallRecord R))
    (hFee : pair_forest.settle_terminal_fee_v1 (logged inst) (r, []) accounts ma start withdrawal (.Spl fp) =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  unfold pair_forest.settle_terminal_fee_v1 at hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨s5, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  exact foreign_settle_spl pool token hPoolNeTok inst s5 ma 0#usize fp hTokProg r s post hFee

private theorem logged_seed_calls_foreign {R : Type} (builders : SystemBuilders12)
    (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (r s : R) (copy : account_write.AccountCopyV1)
    (calls : List (CallRecord R))
    (h : LoggedSeedCalls inst payer account base system seed size owner seeds r copy s calls) :
    ∀ c ∈ calls, (instruction c).program_id ≠ pool := by
  cases h with
  | create _ _ _ ix hB _ =>
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    exact system_built_ne_pool builders pool hPoolNeSys ix (SystemBuilt.createSeed _ _ _ _ _ _ _ hB)
  | allocate _ _ _ ixAl ixAs hAl hAs _ _ =>
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact system_built_ne_pool builders pool hPoolNeSys ixAl (SystemBuilt.allocateSeed _ _ _ _ _ hAl)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAs (SystemBuilt.assignSeed _ _ _ _ hAs)
  | fundAllocate _ _ _ _ _ ixTr ixAl ixAs hTr hAl hAs _ _ _ =>
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact system_built_ne_pool builders pool hPoolNeSys ixTr (SystemBuilt.transfer _ _ _ hTr)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAl (SystemBuilt.allocateSeed _ _ _ _ _ hAl)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAs (SystemBuilt.assignSeed _ _ _ _ hAs)

/-- **Handler 4 (`ASQ8` `terminal`, PrivateTransfer & Withdrawal, SPL & native)**:
(A) Every accepted terminal anchor root targeting `master` equals `snap.globalRoot` of an earlier
    `snap ∈ snapshots` (whose leaves all came from earlier deposit/terminal events in `events`), AND
(B) Advances `PoolTreeStateInv` by appending `terminalOutputPairDigest inputs.request` to
    `laneLeaves output_lane` (and recording `.terminalTransfer` or `.terminalWithdrawal`) when
    targeting `master`, or preserves `PoolTreeStateInv` unchanged when targeting another Pool! -/
theorem terminal_preserves_tree_inv_with_lane_step
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (env : InvocationSyscalls7)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (hRootEq : root = .call ix infos sg b a ok body)
    (hProg : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (clock : solana_clock.Clock) (slot : U64) (rent : solana_rent.Rent)
    (hClock : env.clock = .ok (.Ok clock))
    (hRent : env.rent = .ok (.Ok rent))
    (hAccEq : accounts = infos) (hDataEq : data = ix.data.slice) (hSlotEq : slot = clock.slot)
    (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulTerminal solana pool accounts data slot rent r0 u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (hAppendSound : TerminalRootAppendSound env pool masterBytes root)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    (∀ inputs,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      ∃ snap ∈ snapshots,
        snap.globalRoot = terminalAnchorRoot inputs.request ∧
        snap.checkpointSeq = terminalAnchorSeq inputs.request) ∧
    ∃ (nextLeaves : Fin 8 → List Digest12) (newEvents : List InsertedLeafEvent),
      (∀ ev ∈ newEvents, ∃ (inputs : pair_forest.TerminalInputsV1) (hLt : inputs.output_lane.val < 8),
          pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
          terminalPoolBytes inputs.request = masterBytes ∧
          ((∃ pub, inputs.request.public = .PrivateTransfer pub ∧
              ev = .terminalTransfer ⟨inputs.output_lane.val, hLt⟩ pub
                (poolCompress pub.recipient_commitment pub.change_commitment) rfl) ∨
           (∃ pub, inputs.request.public = .Withdrawal pub ∧
              ev = .terminalWithdrawal ⟨inputs.output_lane.val, hLt⟩ pub
                (poolCompress pub.change_commitment zeroDigest) rfl))) ∧
      LaneHistoryStep laneLeaves nextLeaves newEvents ∧
      PoolTreeStateInv pool master masterBytes laneKeys nextLeaves (newEvents ++ events) snapshots root.post := by
  -- Part A: Anchor-root lookup in `snapshots`
  have hAnchor : ∀ inputs,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      ∃ snap ∈ snapshots,
        snap.globalRoot = terminalAnchorRoot inputs.request ∧
        snap.checkpointSeq = terminalAnchorSeq inputs.request := by
    intro inputs hLoad hTarget
    obtain ⟨_, ca, _, _, _, hCkDec, hRootEq, hSeqEq⟩ :=
      terminal_load_anchor_extract eqRow cellBytes carried root pool accounts data hEntryOwner hEntryData inputs hLoad
    rw [hTarget] at hCkDec
    obtain ⟨snap, hMem, hR, hS⟩ := hInv.checkpointsBacked ca.key inputs.checkpoint hCkDec
    exact ⟨snap, hMem, hR.symm.trans hRootEq, hS.symm.trans hSeqEq⟩
  refine ⟨hAnchor, ?_⟩
  -- Part B: Unpack `terminal_source_stages`
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  have hSrc0 := hSrc
  unfold run at hSrc
  obtain ⟨⟨⟨ans, sOut, hostOut⟩, lOut⟩, hTerm, hSrc⟩ := bind_ok_inv _ _ _ hSrc
  have hP := Prod.mk.inj (Result.ok_injective hSrc)
  have hAnsOk : ans = .Ok () := (Prod.mk.inj hP.1).1
  have hLogEq : lOut = log := hP.2
  subst hAnsOk; subst lOut
  obtain ⟨inputs, layout, marker, plan, feePlan, created, rt1, rt2, verified, host1, settleMaster, markerImg,
    l1, l2, l3, l4, hload, hp, hv, hs, hf, hw⟩ :=
    AspisRefine.Pool.VaultConfig.Write6.terminal_source_stages solana pool accounts data slot rent r0 sOut hostOut log hTerm
  -- Stages 1–4: foreign CPIs + read-only `verifier_fold` preserve `PoolTreeStateInv`!
  have hp0 := hp
  unfold prepareTrace at hp
  obtain ⟨pre, hprep, hl1⟩ := collect_inv _ Entry.pool [] l1 _ rt1 hp
  simp only [List.nil_append] at hl1
  obtain ⟨mstAcc, isNative, mkAcc, payerAcc, sysAcc, plannedMk, _, _, hMkIdx, _, _, hPlanW, hMakeMk⟩ :=
    prepare_terminal_creation_exact (logged solana) pool accounts inputs rent (r0, []) (rt1, pre)
      layout marker plan feePlan created hprep
  have hPreF : ∀ e ∈ l1, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool := by
    rw [hl1]; intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    refine ⟨c, rfl, ?_⟩
    obtain ⟨_, hNoCreate | ⟨seed, copy, hSeedCall, _⟩⟩ :=
      marker_creation_result (logged solana) (r0, []) (rt1, pre) pool mstAcc mkAcc payerAcc sysAcc
        (terminalMarkerSeeds inputs) plannedMk marker rent created hMakeMk
    · have hEmpty : pre = [] := (Prod.mk.inj hNoCreate.2).2; subst hEmpty; cases hc
    · obtain ⟨calls, hPreEqCalls, hLogged⟩ :=
        seed_creation_log solana clone payerAcc mkAcc mstAcc sysAcc seed
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          pool (terminalMarkerSeeds inputs) rent (r0, []) (rt1, pre) copy hSeedCall
      simp only [List.nil_append] at hPreEqCalls
      rw [hPreEqCalls] at hc
      exact logged_seed_calls_foreign builders pool hPoolNeSys solana payerAcc mkAcc mstAcc sysAcc
        seed aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        pool (terminalMarkerSeeds inputs) r0 rt1 copy calls hLogged c hc
  have hInv1 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots (fold u s v w root.pre l1) :=
    foreign_cpis_preserve_tree_inv pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow zeroAssign writeFrame l1 root.pre hPreF hInv
  have hVerEq : fold u s v w root.pre l2 = fold u s v w root.pre l1 :=
    AspisRefine.State.MarkerFold33.verifier_fold metas invoke verifierBoundary u s v w verifierFrame
      root.pre pool accounts inputs layout slot () host1 verified l1 l2 hv
  have hInv2 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots (fold u s v w root.pre l2) := by
    rw [hVerEq]; exact hInv1
  unfold settleTrace at hs
  obtain ⟨post, hSettle, hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
  have hPostF : ∀ e ∈ (post.map Entry.pool), ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool := by
    intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact ⟨c, rfl, foreign_settle_withdrawal eqRow metas pool token hPoolNeTok tokenId solana accounts mstAcc settleMaster inputs.master
      inputs.request layout.token_start inputs.hints isNative rent plan hPlanW rt1 rt2 post hSettle c hc⟩
  have hInv3 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots (fold u s v w root.pre l3) := by
    rw [hl3, fold_append]
    exact foreign_cpis_preserve_tree_inv pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow zeroAssign writeFrame (post.map Entry.pool) _ hPostF hInv2
  obtain ⟨post2, hl4, hPost2F⟩ : ∃ post2 : List (CallRecord Unit),
      l4 = l3 ++ post2.map Entry.pool ∧ ∀ e ∈ (post2.map Entry.pool), ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool := by
    cases hfp : feePlan with
    | none => rw [hfp] at hf; exact ⟨[], by simp [hf.2], fun _ h => nomatch h⟩
    | some ftp =>
      cases ftp with
      | Native nfp =>
        rw [hfp] at hf; unfold feeTrace at hf
        obtain ⟨post2, hfs, h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
        have hp2 : post2 = [] := congrArg Prod.snd (fee_settlement_native_log solana _ _ [] post2 accounts settleMaster
          layout.token_start inputs.withdrawal nfp hfs)
        subst hp2; exact ⟨[], h4, fun _ h => nomatch h⟩
      | Spl fp =>
        rw [hfp] at hf hprep
        have hn : inputs.has_fee = true := by
          by_contra hne; have hz : inputs.has_fee = false := by simpa using hne
          exact False.elim (by
            have := AspisRefine.Pool.FeeV2.zero_fee_preparation (logged solana) pool accounts inputs rent
              (r0, []) (rt1, pre) layout marker plan (some (.Spl fp)) created hz hprep
            cases this)
        obtain ⟨_, raw, _, hraw, hins, _, _⟩ :=
          AspisRefine.State.MarkerFold33.FeeV3.prepared_fee_plan_source eqRow (logged solana) pool
            accounts inputs rent (r0, []) (rt1, pre) layout marker plan fp created hn hprep
        have hTokProg : fp.instruction.program_id = token := by
          rw [hins]
          exact plan_terminal_fee_spl_program_id eqRow metas token tokenId pool accounts _ inputs.master
            inputs.request layout.token_start inputs.hints inputs.withdrawal rent raw hraw
        unfold feeTrace at hf
        obtain ⟨post2, hfs, h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
        refine ⟨post2, h4, fun e he => ?_⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
        exact ⟨c, rfl, foreign_settle_fee pool token hPoolNeTok solana accounts
          settleMaster layout.token_start inputs.withdrawal fp hTokProg rt2 sOut post2 hfs c hc⟩
  let st4 := fold u s v w root.pre l4
  have hInv4 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots st4 := by
    rw [show st4 = fold u s v w root.pre l4 from rfl, hl4, fold_append]
    exact foreign_cpis_preserve_tree_inv pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow zeroAssign writeFrame (post2.map Entry.pool) _ hPost2F hInv3
  -- Pool-owned accounts at `root.pre` keep their exact `(owner, data)` across `l4`!
  have hPoolKeyStable4 : ∀ k, (root.pre k).copied_owner = pool →
      (st4 k).copied_owner = pool ∧ (st4 k).copied_data = (root.pre k).copied_data := by
    intro k hkO
    have hStepList : ∀ (es : List (Entry Unit)) (st : PhysicalAccountState),
        (∀ e ∈ es, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool) →
        (st k).copied_owner = pool →
        (fold u s v w st es k).copied_owner = pool ∧ (fold u s v w st es k).copied_data = (st k).copied_data :=
      fun es st hF hO => (fold_preserves_unwritten_pool_key pool u s v w ownerRow zeroAssign writeFrame st es k
        (fun e he => by obtain ⟨c, rfl, hNe⟩ := hF e he; exact hNe)).1 hO
    have h1 := hStepList l1 root.pre hPreF hkO
    have h2 : (fold u s v w root.pre l2 k).copied_owner = pool ∧ (fold u s v w root.pre l2 k).copied_data = (root.pre k).copied_data := by
      rw [hVerEq]; exact h1
    have h3 : (fold u s v w root.pre l3 k).copied_owner = pool ∧ (fold u s v w root.pre l3 k).copied_data = (root.pre k).copied_data := by
      rw [hl3, fold_append]
      have p3 := hStepList (post.map Entry.pool) _ hPostF h2.1
      exact ⟨p3.1, p3.2.trans h2.2⟩
    rw [show st4 = fold u s v w root.pre l4 from rfl, hl4, fold_append]
    have p4 := hStepList (post2.map Entry.pool) _ hPost2F h3.1
    exact ⟨p4.1, p4.2.trans h3.2⟩
  -- Stage 5: Extract lane, layout page, marker safety, and `terminalWrites`!
  obtain ⟨a0, a1, a2, maBytes, hA0, hA1, hA2, hToB, hOutLt, hLaneDec, hLaneHdr, hPoolBytesEq⟩ :=
    terminal_load_lane_extract eqRow cellBytes carried root pool accounts data hEntryOwner hEntryData inputs hload
  obtain ⟨result, nextLane, hResAuth, hNextLane, hEncAuth⟩ :=
    verifyTrace_extract_authenticated pool accounts inputs layout slot verified host1 l1 l2 hv
  obtain ⟨isNat', _, hLayout⟩ :=
    prepare_layout_call (logged solana) pool accounts inputs rent (r0, []) (rt1, pre)
      layout marker plan feePlan created hprep
  obtain ⟨hLayoutGen, hLayoutSame, hLayoutRoll⟩ :=
    spend_layout_page_owner_and_len eqRow cellBytes carried root.pre pool accounts inputs.lane
      inputs.withdrawal inputs.has_fee isNat' inputs.hints layout hEntryOwner hEntryData hLayout
  -- Peel `terminalWrites`
  unfold terminalWrites at hw
  obtain ⟨aiLane, hAiLane, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨⟨pageIdx, pageWrite, pageErr⟩, hPageWrite, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨aiPage, hAiPage, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨aiMk, hAiMk, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨rL0, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases rL0 with | Err _ => dsimp only at hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | Ok len0 =>
  dsimp only at hw
  obtain ⟨rL1, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases rL1 with | Err _ => dsimp only at hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | Ok len1 =>
  dsimp only at hw
  obtain ⟨rL2, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases rL2 with | Err _ => dsimp only at hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | Ok len2 =>
  dsimp only at hw
  obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨laneLen, hLaneLen, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨b0, _, hw⟩ := trace_lift_inv _ _ _ _ hw
  cases b0 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | true =>
  simp only [↓reduceIte] at hw
  obtain ⟨b1, hFits1, hw⟩ := trace_lift_inv _ _ _ _ hw
  cases b1 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | true =>
  simp only [↓reduceIte] at hw
  obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨b2, _, hw⟩ := trace_lift_inv _ _ _ _ hw
  cases b2 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | true =>
  simp only [↓reduceIte] at hw
  obtain ⟨sLane, hSLane, hw⟩ := trace_lift_inv _ _ _ _ hw
  unfold AspisRefine.Pool.Combined30.write at hw
  obtain ⟨rLaneWr, hLaneWr, hw⟩ := trace_emit_inv _ _ _ _ _ hw
  cases rLaneWr with | Err _ => dsimp only at hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | Ok _ =>
  dsimp only at hw
  obtain ⟨rPageWr, lAfterPage, hRW, hw⟩ := trace_bind_inv _ _ _ _ hw
  cases rPageWr with | Err _ => dsimp only at hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | Ok _ =>
  dsimp only at hw
  obtain ⟨sMk, hSMk, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨hMkWr, hLogForm⟩ := trace_emit_end _ _ _ _ _ hw
  have hL768 : laneLen = 768#usize := Result.ok_injective (hLaneLen.symm.trans LeafTreeCore.lane_bytes_const_768)
  have hSLaneEq : sLane = Array.to_slice verified.next_lane_image := (Result.ok_injective hSLane).symm
  have hSMkEq : sMk = Array.to_slice markerImg := (Result.ok_injective hSMk).symm
  have hAiLaneEq : aiLane = a2 := Result.ok_injective (hAiLane.symm.trans hA2)
  subst hL768; subst hSLaneEq; subst hSMkEq; subst aiLane
  -- Marker safety & byte 2 = 78 (`'N'`)!
  have hMarkerSliceEq : Array.to_slice markerImg = Array.to_slice marker.encoded_marker := by
    have hLastOfTW : ∀ {img' : Array U8 208#usize} {base : List (Entry Unit)},
        terminalWrites accounts layout inputs.lane verified img' created base = .ok (.Ok (), log) →
        ∃ pref', log = pref' ++ [Entry.WRITE aiMk 0#usize
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          (Array.to_slice img') (.Ok ())] := by
      intro img' base htw'
      unfold terminalWrites at htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨⟨_, _, _⟩, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨aiMk', hAiMk', htw'⟩ := trace_lift_inv _ _ _ _ htw'
      have hSameMk : aiMk' = aiMk := Result.ok_injective (hAiMk'.symm.trans hAiMk); subst aiMk'
      obtain ⟨rL0, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases rL0 with | Err _ => dsimp only at htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | Ok _ =>
      dsimp only at htw'
      obtain ⟨rL1, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases rL1 with | Err _ => dsimp only at htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | Ok _ =>
      dsimp only at htw'
      obtain ⟨rL2, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases rL2 with | Err _ => dsimp only at htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | Ok _ =>
      dsimp only at htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨b0, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      cases b0 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at htw'; obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | true =>
      simp only [↓reduceIte] at htw'
      obtain ⟨b1, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      cases b1 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at htw'; obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | true =>
      simp only [↓reduceIte] at htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨b2, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      cases b2 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at htw'; obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | true =>
      simp only [↓reduceIte] at htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      unfold AspisRefine.Pool.Combined30.write at htw'
      obtain ⟨rLW, _, htw'⟩ := trace_emit_inv _ _ _ _ _ htw'
      cases rLW with | Err _ => dsimp only at htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | Ok _ =>
      dsimp only at htw'
      obtain ⟨rPW, lAP', _, htw'⟩ := trace_bind_inv _ _ _ _ htw'
      cases rPW with | Err _ => dsimp only at htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | Ok _ =>
      dsimp only at htw'
      obtain ⟨sMk', hSMk', htw'⟩ := trace_lift_inv _ _ _ _ htw'
      have hSMk'Eq : sMk' = Array.to_slice img' := (Result.ok_injective hSMk').symm; subst sMk'
      obtain ⟨_, hLog'⟩ := trace_emit_end _ _ _ _ _ htw'
      exact ⟨lAP', hLog'⟩
    have hTWReal : ∃ base, terminalWrites accounts layout inputs.lane verified marker.encoded_marker created base = .ok (.Ok (), log) := by
      unfold terminalTrace at hTerm
      obtain ⟨rLd', hrLd', hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
      have hLdSame : rLd' = .Ok inputs := Result.ok_injective (hrLd'.symm.trans hload)
      subst hLdSame; dsimp only at hTerm
      obtain ⟨⟨r1', rt1'⟩, l1', hp', hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
      have hpEq := Prod.mk.inj (Result.ok_injective (hp'.symm.trans (by unfold prepareTrace; exact hp)))
      have hP1Eq := (Prod.mk.inj hpEq.1).1
      subst hP1Eq; dsimp only at hTerm
      obtain ⟨⟨r2', h1'⟩, l2', hv', hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
      have hvEq := Prod.mk.inj (Result.ok_injective (hv'.symm.trans (by rw [hpEq.2]; exact hv)))
      have hV1Eq := (Prod.mk.inj hvEq.1).1
      subst hV1Eq; dsimp only at hTerm
      obtain ⟨_, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
      obtain ⟨⟨r3', rt2'⟩, l3', _, hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
      cases r3' with | Err _ => dsimp only at hTerm; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hTerm).1).1 | Ok _ =>
      dsimp only at hTerm
      cases feePlan with
      | none =>
        dsimp only at hTerm
        obtain ⟨img', hImg', hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
        have hImgEq : img' = marker.encoded_marker := (Result.ok_injective hImg').symm; subst img'
        obtain ⟨rW', lW', hTW', hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
        cases rW' with | Err _ => dsimp only at hTerm; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hTerm).1).1 | Ok _ =>
        dsimp only at hTerm
        obtain ⟨_, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
        obtain ⟨_, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
        have hLWEq := (trace_pure_ok_inv _ _ _ _ hTerm).2
        rw [hLWEq] at hTW'
        exact ⟨l3', hTW'⟩
      | some _ =>
        dsimp only at hTerm
        obtain ⟨⟨rF', rt3'⟩, l4', _, hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
        obtain ⟨cfF, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
        cases cfF with
        | Break _ =>
          dsimp only at hTerm
          obtain ⟨rFR, hFR, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
          have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hTerm).1).1
          rw [hOk] at hFR
          exact False.elim (from_residual_not_ok _ _ _ hFR)
        | Continue _ =>
          dsimp only at hTerm
          obtain ⟨img', hImg', hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
          have hImgEq : img' = marker.encoded_marker := (Result.ok_injective hImg').symm; subst img'
          obtain ⟨rW', lW', hTW', hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
          cases rW' with | Err _ => dsimp only at hTerm; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hTerm).1).1 | Ok _ =>
          dsimp only at hTerm
          obtain ⟨_, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
          obtain ⟨_, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
          have hLWEq := (trace_pure_ok_inv _ _ _ _ hTerm).2
          rw [hLWEq] at hTW'
          exact ⟨l4', hTW'⟩
    obtain ⟨base, hTWReal⟩ := hTWReal
    obtain ⟨pref', hLog2⟩ := hLastOfTW hTWReal
    have hEqApp : lAfterPage ++ [Entry.WRITE aiMk 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImg) (.Ok ())] =
      pref' ++ [Entry.WRITE aiMk 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice marker.encoded_marker) (.Ok ())] := by
      rw [← hLogForm, hLog2]
    have hLastEq := List.append_inj_right' hEqApp rfl
    have hEntryEq := List.cons.inj hLastEq |>.1
    injection hEntryEq
  obtain ⟨hMkNe, hMkByte78⟩ :=
    prepare_terminal_marker_safe eqRow cellBytes carried (logged solana) pool master masterBytes
      laneKeys laneLeaves events snapshots root.pre hInv accounts inputs rent (r0, []) (rt1, pre)
      layout marker plan feePlan created aiMk hEntryOwner hEntryData hprep hAiMk
  rw [← hMarkerSliceEq] at hMkByte78
  -- Page safety in ALL 3 `layout.page` branches!
  have hA2PreLen : (root.pre a2.key).copied_data.deref.val.length = 768 := hLaneHdr.1
  have hA2PreNz : HasNonzeroByte (root.pre a2.key).copied_data.deref.val :=
    hasMasterLaneHeader_nonzero maBytes _ hLaneHdr
  have hPageOL : (root.pre aiPage.key).copied_owner = pool ∧
      (aiPage.key ≠ master ∧ ∀ i : Fin 8, aiPage.key ≠ laneKeys i) ∧
      aiPage.key ≠ a2.key ∧
      (∀ app, pageWrite = .AppendOne app → (root.pre aiPage.key).copied_data.deref.val.length = 8256) ∧
      (∀ pref, pageWrite = .OneRootPrefix pref → (Array.to_slice pref).val[2]? = some 80#u8) ∧
      (∀ pref, pageWrite = .TwoRootPrefix pref → (Array.to_slice pref).val[2]? = some 80#u8) := by
    cases hLP : layout.page with
    | Genesis =>
      rw [hLP] at hPageWrite; unfold pair_forest.terminal_page_write_v1 at hPageWrite
      obtain ⟨pref, hPref, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨hPI, hRest⟩
      rcases Prod.mk.inj hRest with ⟨hPW, _⟩; subst hPI; subst hPW
      obtain ⟨pg, hPgIdx, hPgO, hPgZ⟩ := hLayoutGen hLP
      have hEqP : aiPage = pg := Result.ok_injective (hAiPage.symm.trans hPgIdx); subst hEqP
      refine ⟨hPgO,
        ⟨fun he => let ⟨x, hxM, hxN⟩ := hInv.masterPresent.2; hxN (hPgZ x (he ▸ hxM)),
         fun i he => let ⟨x, hxM, hxN⟩ := (poolTreeStateInv_lane_nonzero hInv i).2; hxN (hPgZ x (he ▸ hxM))⟩,
        (fun he => let ⟨x, hxM, hxN⟩ := hA2PreNz; hxN (hPgZ x (he ▸ hxM))),
        (fun _ h => by cases h),
        (fun _ h => by cases h),
        (fun pref' h => by cases h; simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using prefix_two_byte2_80 _ _ _ pref hPref)⟩
    | SamePage hdr =>
      rw [hLP] at hPageWrite; unfold pair_forest.terminal_page_write_v1 at hPageWrite
      obtain ⟨rpa, _, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨hPI, hRest⟩
      rcases Prod.mk.inj hRest with ⟨hPW, _⟩; subst hPI; subst hPW
      obtain ⟨pg, hPgIdx, hPgO, hPgL⟩ := hLayoutSame hdr hLP
      have hEqP : aiPage = pg := Result.ok_injective (hAiPage.symm.trans hPgIdx); subst hEqP
      refine ⟨hPgO,
        ⟨fun he => by rw [he, hInv.masterLen] at hPgL; omega,
         fun i he => by have := poolTreeStateInv_lane_len hInv i; rw [he, this] at hPgL; omega⟩,
        (fun he => by rw [he, hA2PreLen] at hPgL; omega),
        (fun _ _ => hPgL),
        (fun _ h => by cases h),
        (fun _ h => by cases h)⟩
    | Rollover nextIdx pn =>
      rw [hLP] at hPageWrite; unfold pair_forest.terminal_page_write_v1 at hPageWrite
      obtain ⟨pref, hPref, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨hPI, hRest⟩
      rcases Prod.mk.inj hRest with ⟨hPW, _⟩; subst hPI; subst hPW
      obtain ⟨pg, hPgIdx, hPgO, hPgZ⟩ := hLayoutRoll nextIdx pn hLP
      have hEqP : aiPage = pg := Result.ok_injective (hAiPage.symm.trans hPgIdx); subst hEqP
      refine ⟨hPgO,
        ⟨fun he => let ⟨x, hxM, hxN⟩ := hInv.masterPresent.2; hxN (hPgZ x (he ▸ hxM)),
         fun i he => let ⟨x, hxM, hxN⟩ := (poolTreeStateInv_lane_nonzero hInv i).2; hxN (hPgZ x (he ▸ hxM))⟩,
        (fun he => let ⟨x, hxM, hxN⟩ := hA2PreNz; hxN (hPgZ x (he ▸ hxM))),
        (fun _ h => by cases h),
        (fun pref' h => by cases h; simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using prefix_one_byte2_80 _ _ _ _ pref hPref),
        (fun _ h => by cases h)⟩
  have hPageNe : aiPage.key ≠ master ∧ ∀ i : Fin 8, aiPage.key ≠ laneKeys i := hPageOL.2.1
  have hPageNeA2 : aiPage.key ≠ a2.key := hPageOL.2.2.1
  -- Extract `a2` stability across `l4`
  have hA2St4 := hPoolKeyStable4 a2.key hLaneDec.1
  have hA2NeM : a2.key ≠ master := fun he => by rw [he, hInv.masterLen] at hA2PreLen; omega
  -- Step-wise bounds splitting across `l4`, lane write, `rwLog`, and marker write!
  -- First extract `rwLog` from `hRW`
  have hRWLogEx : ∃ rwLog, lAfterPage = (l4 ++ [Entry.WRITE a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) (.Ok ())]) ++ rwLog := by
    cases pageWrite with
    | AppendOne _ =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW; try dsimp only at hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨r1, _, hRW⟩ := trace_emit_inv _ _ _ _ _ hRW
      cases r1 with | Err _ => dsimp only at hRW; cases (trace_pure_ok_inv _ _ _ _ hRW).1 | Ok _ =>
      dsimp only at hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hRW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
    | OneRootPrefix _ =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW; try dsimp only at hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hRW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
    | TwoRootPrefix _ =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW; try dsimp only at hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hRW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
  obtain ⟨rwLog0, hAfterPageEq⟩ := hRWLogEx
  have hLogTotal : log = l4 ++ ([Entry.WRITE a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) (.Ok ())] ++
      rwLog0 ++ [Entry.WRITE aiMk 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImg) (.Ok ())]) := by
    rw [hLogForm, hAfterPageEq]; simp only [List.append_assoc]
  rw [hLogTotal] at hBounds
  obtain ⟨_, hBSuf1⟩ := (writeLogInBounds_append u s v w root.pre l4 _).mp hBounds
  obtain ⟨hBLane, hBSuf2⟩ := hBSuf1
  obtain ⟨hBRW, hBMkAll⟩ := (writeLogInBounds_append u s v w _ rwLog0 _).mp hBSuf2
  obtain ⟨hBMk, _⟩ := hBMkAll
  have hLSub : (768#usize).val - (0#usize).val = (Array.to_slice verified.next_lane_image).val.length := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hL768Len : (Array.to_slice verified.next_lane_image).val.length = (768#usize).val := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  let stL := w a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) st4
  have hwdL := writeData a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) st4 (by scalar_tac) hLSub hBLane hLaneWr
  have hwdLs : ∀ k, k ≠ a2.key → stL k = st4 k := fun k hk => hwdL.2.2.2 k hk
  have hStLA2Data : (stL a2.key).copied_data.deref = Array.to_slice verified.next_lane_image :=
    write_zero_exact_slice_of_len w writeData a2 768#usize (Array.to_slice verified.next_lane_image) st4
      hL768Len.symm hBLane hLaneWr
      (by rw [hwdL.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop, hA2St4.2, hA2PreLen]; simp)
  have hStLA2Own : (stL a2.key).copied_owner = pool := hwdL.1.trans hA2St4.1
  have hPageLenStL : ∀ app, pageWrite = .AppendOne app → (stL aiPage.key).copied_data.deref.val.length = 8256 := by
    intro app hApp
    have hPSt4 := hPoolKeyStable4 aiPage.key hPageOL.1
    rw [hwdLs aiPage.key hPageNeA2, hPSt4.2]; exact hPageOL.2.2.2.1 app hApp
  -- Reusable marker-write preservation helper for any `(nextLeaves, nextEvents)`
  have hMkPres : ∀ (nLeaves : Fin 8 → List Digest12) (nEvents : List InsertedLeafEvent) (stP : PhysicalAccountState),
      (aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES).val ≤
        (stP aiMk.key).copied_data.deref.val.length →
      PoolTreeStateInv pool master masterBytes laneKeys nLeaves nEvents snapshots stP →
      PoolTreeStateInv pool master masterBytes laneKeys nLeaves nEvents snapshots
        (w aiMk 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          (Array.to_slice markerImg) stP) := by
    intro nLeaves nEvents stP hInBMk hIP
    have hMkLen208 : (Array.to_slice markerImg).val.length =
        (aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES).val := by
      simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
        Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
    have hMkSub : (aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES).val -
        (0#usize).val = (Array.to_slice markerImg).val.length := by simpa using hMkLen208.symm
    have hwdM := writeData aiMk 0#usize _ (Array.to_slice markerImg) stP (Nat.zero_le _) hMkSub hInBMk hMkWr
    exact {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwdM.2.2.2 master (Ne.symm hMkNe.1)]; exact hIP.masterPresent
      masterLen := by rw [hwdM.2.2.2 master (Ne.symm hMkNe.1)]; exact hIP.masterLen
      lanesDistinct := hIP.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hIP.lanesValid i
        exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwdM.2.2.2 (laneKeys i) (Ne.symm (hMkNe.2 i))]; exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = aiMk.key
        · subst hk
          exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes aiMk _ (Array.to_slice markerImg)
            stP hMkLen208.symm hInBMk hMkWr ⟨78#u8, hMkByte78, by decide⟩ hAHdr)
        · rw [hwdM.2.2.2 k hk] at hAO hAHdr; exact hIP.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hIP.leavesFromEvents
      eventsCanonical := hIP.eventsCanonical
      snapshotsValid := hIP.snapshotsValid
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = aiMk.key
        · subst hk
          exact False.elim (write_zero_non_checkpoint_byte2_not_checkpoint w writeData aiMk _ (Array.to_slice markerImg)
            stP hMkLen208.symm hInBMk hMkWr ⟨78#u8, hMkByte78, by decide⟩ ck hCk.2.1)
        · have hS := hwdM.2.2.2 k hk; exact hIP.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
  -- Extract `nextLane` fields and non-zero `next_leaf_index`
  obtain ⟨hNextLaneEq, hNextIdxEq⟩ := next_pair_forest_lane_v1_extract inputs.lane result nextLane hNextLane
  have hNonzeroIdx : nextLane.tree.next_leaf_index ≠ 0#u64 := by
    intro h0; have hv : nextLane.tree.next_leaf_index.val = 0 := by rw [h0]; rfl
    rw [hNextLaneEq] at hv; simp at hv; omega
  obtain ⟨hImgExact, _, _, _⟩ :=
    encode_lane_from_authenticated_eq_laneBytes3 nextLane verified.next_lane_image hNonzeroIdx hEncAuth
  -- Case split on `a0.key = master` vs `a0.key ≠ master`!
  by_cases hTarget : a0.key = master
  · subst hTarget
    have hMaBytesEq : maBytes = masterBytes := Result.ok_injective (hToB.symm.trans hMasterBytes)
    subst hMaBytesEq
    obtain ⟨hA2Own, bmpA2, hA2DecInv⟩ := hLaneDec
    obtain ⟨i', hIdEq, hKeyEq, hOldDec, hOldValid⟩ :=
      poolTreeStateInv_decode_lane_inv_eq hInv hMasterBytes a2.key inputs.output_lane bmpA2 inputs.lane hA2Own hA2DecInv
    have hIVal : i'.val = inputs.output_lane.val := hIdEq.symm
    have hA2IsLane : a2.key = laneKeys i' := hKeyEq
    -- Apply retied `hAppendSound` on `root`'s own forward run (`ix`, `infos`, `clock`, `rent`, `hp0`, `hv`, `hResAuth`)!
    have hAppVer : TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate := by
      subst hRootEq; subst hAccEq; subst hDataEq; subst hSlotEq
      cases r0
      exact hAppendSound hProg clock rent inputs layout marker plan feePlan created rt1 l1
        verified host1 l2 result hClock hRent hload hPoolBytesEq hp0 hv hResAuth
    -- Advance `IncrTreeValid` via `E2EMerkleForestModel.incrTreeValid_of_terminal_append`!
    let pairLeaf := terminalOutputPairDigest inputs.request
    have hNextValid : IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree nextLane.tree) (laneLeaves i' ++ [pairLeaf]) := by
      have hToNext : toIncrTree nextLane.tree =
          { nextIdx := result.verified_afterstate.next_pair_index.val
            root := result.verified_afterstate.next_root
            frontier := frontierAt result.verified_afterstate.next_frontier } := by
        rw [hNextLaneEq]; rfl
      rw [hToNext]
      exact (incrTreeValid_of_terminal_append poolCompress poolEmptyLeaf
        (toIncrTree inputs.lane.tree)
        { nextIdx := result.verified_afterstate.next_pair_index.val
          root := result.verified_afterstate.next_root
          frontier := frontierAt result.verified_afterstate.next_frontier }
        (laneLeaves i') pairLeaf
        hOldValid hAppVer.1 hAppVer.2.2.1 hAppVer.2.2.2.1 hAppVer.2.2.2.2.1 hAppVer.2.2.2.2.2).2
    have hLeavesCanon' : ∀ x ∈ laneLeaves i' ++ [pairLeaf], CanonicalWords11 x := by
      intro x hx; rcases List.mem_append.mp hx with hO | hN
      · obtain ⟨ev, hev, _, rfl⟩ := hInv.leavesFromEvents i' x hO; exact hInv.eventsCanonical ev hev
      · simp at hN; subst hN; exact hAppVer.2.1
    have hNextDec := encode_lane_authenticated_decode_roundtrip nextLane verified.next_lane_image
      (laneLeaves i' ++ [pairLeaf]) hNonzeroIdx hNextValid hLeavesCanon' hEncAuth
    let evNew : InsertedLeafEvent :=
      match inputs.request.public with
      | .PrivateTransfer pub =>
        .terminalTransfer i' pub (poolCompress pub.recipient_commitment pub.change_commitment) rfl
      | .Withdrawal pub =>
        .terminalWithdrawal i' pub (poolCompress pub.change_commitment zeroDigest) rfl
    have hEvPair : evNew.pairLeaf = pairLeaf := by
      cases hPub : inputs.request.public <;> simp [evNew, hPub, InsertedLeafEvent.pairLeaf, pairLeaf, terminalOutputPairDigest]
    have hEvLane : evNew.lane = i' := by
      cases hPub : inputs.request.public <;> simp [evNew, hPub, InsertedLeafEvent.lane]
    let nextLeaves : Fin 8 → List Digest12 := fun i => if i = i' then laneLeaves i' ++ [pairLeaf] else laneLeaves i
    have hIValLt : i'.val < 2 ^ UScalarTy.U8.numBits := by
      have := i'.isLt; change i'.val < 2 ^ 8; omega
    have hNextMasterEq : nextLane.master = maBytes := by rw [hNextLaneEq]; exact hOldDec.2.2.1
    have hNextLidEq : nextLane.lane_id = UScalar.ofNatCore i'.val hIValLt := by rw [hNextLaneEq]; exact hOldDec.2.2.2.1
    have hInvStL : PoolTreeStateInv pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots stL := {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwdLs a0.key (Ne.symm hA2NeM)]; exact hInv4.masterPresent
      masterLen := by rw [hwdLs a0.key (Ne.symm hA2NeM)]; exact hInv4.masterLen
      lanesDistinct := hInv4.lanesDistinct
      lanesValid := fun i => by
        by_cases hi : i = i'
        · subst hi
          refine ⟨nextLane, ?_, by simp only [nextLeaves, ↓reduceIte]; exact hNextValid⟩
          refine ⟨hA2IsLane ▸ hStLA2Own, ?_, hNextMasterEq, hNextLidEq, ?_, hOldDec.2.2.2.2.2.1, hOldDec.2.2.2.2.2.2⟩
          · rw [← hA2IsLane, hStLA2Data]; exact hNextDec
          · rw [← hA2IsLane, hStLA2Data, hImgExact, hNextMasterEq, hNextLidEq]
        · have hNeKey : laneKeys i ≠ a2.key := fun he => hi (hInv4.lanesDistinct.1 i i' (he.trans hA2IsLane))
          obtain ⟨l, hD, hV⟩ := hInv4.lanesValid i
          exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwdLs (laneKeys i) hNeKey]; exact hD, by simpa [nextLeaves, hi] using hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = a2.key
        · subst hk; exact ⟨i', hA2IsLane⟩
        · rw [hwdLs k hk] at hAO hAHdr; exact hInv4.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := by
        intro i x hx
        by_cases hi : i = i'
        · subst hi; simp only [nextLeaves, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
          rcases hx with hOld | rfl
          · obtain ⟨ev, hev, h1, h2⟩ := hInv4.leavesFromEvents i x hOld
            exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
          · exact ⟨evNew, List.mem_cons_self, hEvLane, hEvPair⟩
        · simp only [nextLeaves, hi, ↓reduceIte] at hx
          obtain ⟨ev, hev, h1, h2⟩ := hInv4.leavesFromEvents i x hx
          exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
      eventsCanonical := by
        intro ev hev; rcases List.mem_cons.mp hev with rfl | hOld
        · rw [hEvPair]; exact hAppVer.2.1
        · exact hInv4.eventsCanonical ev hOld
      snapshotsValid := by
        intro snap hSnap i x hx
        obtain ⟨ev, hev, h1, h2⟩ := hInv4.snapshotsValid snap hSnap i x hx
        exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = a2.key
        · subst hk; have h192 := decode_checkpoint_len_192 _ ck hCk.2.1
          rw [hStLA2Data] at h192
          simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] at h192
        · have hS := hwdLs k hk; exact hInv4.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
    obtain ⟨rwLog, hLogEqP, hRWPres⟩ :=
      rootWrites_preserves_tree_inv u s v w writeData pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots
        aiPage pageWrite len1 (l4 ++ [Entry.WRITE a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) (.Ok ())])
        lAfterPage stL hFits1 hRW ⟨hPageNe, hPageLenStL, hPageOL.2.2.2.2.1, hPageOL.2.2.2.2.2⟩ hInvStL
    have hRWLogSame : rwLog = rwLog0 := List.append_cancel_left (hLogEqP.symm.trans hAfterPageEq)
    subst hRWLogSame
    have hInvP := hRWPres hBRW
    have hInvMk := hMkPres nextLeaves (evNew :: events) (fold u s v w stL rwLog) hBMk hInvP
    have hInvFinal : PoolTreeStateInv pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots
        (fold u s v w root.pre log) := by
      rw [hLogTotal, fold_append, fold_append, fold_append]
      simpa [fold, List.foldl, effect, st4, stL] using hInvMk
    have hStep : LaneHistoryStep laneLeaves nextLeaves [evNew] := by
      simpa only [nextLeaves, hEvLane, hEvPair] using LaneHistoryStep.append (before := laneLeaves) evNew
    refine ⟨nextLeaves, [evNew], ?_, hStep, poolTreeStateInv_of_data_owner_eq hInvFinal hEp⟩
    intro ev hev; simp only [List.mem_singleton] at hev; subst hev
    have hIFinEq : i' = ⟨inputs.output_lane.val, hOutLt⟩ := Fin.ext hIVal
    refine ⟨inputs, hOutLt, hload, hPoolBytesEq, ?_⟩
    cases hPub : inputs.request.public with
    | PrivateTransfer pub =>
      exact Or.inl ⟨pub, rfl, by simp [evNew, hPub, hIFinEq]⟩
    | Withdrawal pub =>
      exact Or.inr ⟨pub, rfl, by simp [evNew, hPub, hIFinEq]⟩
  · -- Different Pool (`a0.key ≠ master`): `maBytes ≠ masterBytes` via adopted `SdkTypeModels.poolPubkeyBytes`!
    have hMaNe : maBytes ≠ masterBytes := by
      intro hSame
      have hNew1 := bytesRow.1 a0.key maBytes hToB
      have hNew2 := bytesRow.1 master masterBytes hMasterBytes
      rw [hSame] at hNew1
      exact hTarget (Result.ok_injective (hNew1.symm.trans hNew2))
    have hA2NeLane : ∀ i : Fin 8, a2.key ≠ laneKeys i := by
      intro i he
      obtain ⟨l, hD, _⟩ := hInv.lanesValid i
      have hM1 := hLaneHdr.2.2
      rw [he, hD.2.2.2.2.1] at hM1
      have hM2 := (lane_parts3 masterBytes (UScalar.ofNatCore i.val (by scalar_tac)) l.bump l.tree).2.2.2.2.2.2.1
      have hSlEq := Result.ok_injective (hM1.symm.trans hM2)
      apply hMaNe
      apply Aeneas.Std.Array.ext
      have := congrArg Slice.val hSlEq
      simpa [Array.to_slice] using this
    have hNextMasterMa : nextLane.master = maBytes := by
      rw [hNextLaneEq]
      obtain ⟨_, bmpA2, hDecInvA2⟩ := hLaneDec
      have hD := hDecInvA2
      unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at hD
      have hIteErr : ∀ {α : Type} {c : Prop} [Decidable c] {e : error.PoolV1ProgramError}
          {t : Result (core.result.Result α solana_program_error.ProgramError)} {x : α},
          (if c then do
            let pe ← core.convert.IntoFrom.into
              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError e
            Result.ok (core.result.Result.Err pe)
          else t) = .ok (.Ok x) → ¬ c ∧ t = .ok (.Ok x) := by
        intro α c _ e t x h
        by_cases hc : c
        · rw [if_pos hc] at h; obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h; simp at h
        · rw [if_neg hc] at h; exact ⟨hc, h⟩
      dsimp only at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨b, _, hD⟩ := bind_ok_inv _ _ _ hD; cases b with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      try simp only [lift, bind_ok] at hD
      obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      try simp only [lift, bind_ok] at hD
      obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      try simp only [lift, bind_ok] at hD
      obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨b1, _, hD⟩ := bind_ok_inv _ _ _ hD
      cases b1 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨b2, _, hD⟩ := bind_ok_inv _ _ _ hD
      cases b2 with | false => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | true =>
      simp only [↓reduceIte] at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨encM, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨b3, _, hD⟩ := bind_ok_inv _ _ _ hD
      cases b3 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      obtain ⟨a2m, ha2m, hD⟩ := bind_ok_inv _ _ _ hD
      have ha2Eq : a2m = maBytes := Result.ok_injective (ha2m.symm.trans hToB); subst a2m
      obtain ⟨b4, hb4, hD⟩ := bind_ok_inv _ _ _ hD
      cases b4 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      have hEncEq : encM = maBytes := by
        unfold core.array.equality.PartialEqArray.ne at hb4
        rw [AspisRefine.PoolHash3.byte_array_eq3] at hb4
        simp only [bind_tc_eq, bind_ok] at hb4
        have hF := Result.ok_injective hb4
        simp only [decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hF
        apply Aeneas.Std.Array.ext; exact hF
      subst encM
      obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨b5, _, hD⟩ := bind_ok_inv _ _ _ hD
      cases b5 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      try simp only [lift, bind_ok] at hD
      obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; try simp only [lift, bind_ok] at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨r3, _, hD⟩ := bind_ok_inv _ _ _ hD
      cases r3 with | Err _ => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | Ok _ =>
      obtain ⟨⟨_, _⟩, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨_, hD⟩ := hIteErr hD; obtain ⟨_, hD⟩ := hIteErr hD
      split at hD
      · obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
        obtain ⟨b6, _, hD⟩ := bind_ok_inv _ _ _ hD
        cases b6 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hD
        obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
        have he := core.result.Result.Ok.inj (Result.ok_injective hD); rw [← he]
      · obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
        have he := core.result.Result.Ok.inj (Result.ok_injective hD); rw [← he]
    have hNextNotHdr : ¬ HasMasterLaneHeader masterBytes (Array.to_slice verified.next_lane_image) := by
      rw [hImgExact, hNextMasterMa]
      exact not_hasMasterLaneHeader_of_laneBytes3_ne masterBytes maBytes nextLane.lane_id nextLane.bump nextLane.tree hMaNe
    have hInvStL : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots stL := {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwdLs master (Ne.symm hA2NeM)]; exact hInv4.masterPresent
      masterLen := by rw [hwdLs master (Ne.symm hA2NeM)]; exact hInv4.masterLen
      lanesDistinct := hInv4.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hInv4.lanesValid i
        exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwdLs (laneKeys i) (Ne.symm (hA2NeLane i))]; exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = a2.key
        · subst hk; rw [hStLA2Data] at hAHdr; exact False.elim (hNextNotHdr hAHdr)
        · rw [hwdLs k hk] at hAO hAHdr; exact hInv4.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hInv4.leavesFromEvents
      eventsCanonical := hInv4.eventsCanonical
      snapshotsValid := hInv4.snapshotsValid
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = a2.key
        · subst hk; have h192 := decode_checkpoint_len_192 _ ck hCk.2.1
          rw [hStLA2Data] at h192
          simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] at h192
        · have hS := hwdLs k hk; exact hInv4.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
    obtain ⟨rwLog, hLogEqP, hRWPres⟩ :=
      rootWrites_preserves_tree_inv u s v w writeData pool master masterBytes laneKeys laneLeaves events snapshots
        aiPage pageWrite len1 (l4 ++ [Entry.WRITE a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) (.Ok ())])
        lAfterPage stL hFits1 hRW ⟨hPageNe, hPageLenStL, hPageOL.2.2.2.2.1, hPageOL.2.2.2.2.2⟩ hInvStL
    have hRWLogSame : rwLog = rwLog0 := List.append_cancel_left (hLogEqP.symm.trans hAfterPageEq)
    subst hRWLogSame
    have hInvP := hRWPres hBRW
    have hInvMk := hMkPres laneLeaves events (fold u s v w stL rwLog) hBMk hInvP
    have hInvFinal : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots
        (fold u s v w root.pre log) := by
      rw [hLogTotal, fold_append, fold_append, fold_append]
      simpa [fold, List.foldl, effect, st4, stL] using hInvMk
    exact ⟨laneLeaves, [], (fun _ h => nomatch h), .unchanged,
      poolTreeStateInv_of_data_owner_eq hInvFinal hEp⟩

theorem terminal_preserves_tree_inv
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (env : InvocationSyscalls7)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (hRootEq : root = .call ix infos sg b a ok body)
    (hProg : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (clock : solana_clock.Clock) (slot : U64) (rent : solana_rent.Rent)
    (hClock : env.clock = .ok (.Ok clock))
    (hRent : env.rent = .ok (.Ok rent))
    (hAccEq : accounts = infos) (hDataEq : data = ix.data.slice) (hSlotEq : slot = clock.slot)
    (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulTerminal solana pool accounts data slot rent r0 u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (hAppendSound : TerminalRootAppendSound env pool masterBytes root)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    (∀ inputs,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      ∃ snap ∈ snapshots,
        snap.globalRoot = terminalAnchorRoot inputs.request ∧
        snap.checkpointSeq = terminalAnchorSeq inputs.request) ∧
    ∃ (nextLeaves : Fin 8 → List Digest12) (newEvents : List InsertedLeafEvent),
      (∀ ev ∈ newEvents, ∃ (inputs : pair_forest.TerminalInputsV1) (hLt : inputs.output_lane.val < 8),
          pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
          terminalPoolBytes inputs.request = masterBytes ∧
          ((∃ pub, inputs.request.public = .PrivateTransfer pub ∧
              ev = .terminalTransfer ⟨inputs.output_lane.val, hLt⟩ pub
                (poolCompress pub.recipient_commitment pub.change_commitment) rfl) ∨
           (∃ pub, inputs.request.public = .Withdrawal pub ∧
              ev = .terminalWithdrawal ⟨inputs.output_lane.val, hLt⟩ pub
                (poolCompress pub.change_commitment zeroDigest) rfl))) ∧
      PoolTreeStateInv pool master masterBytes laneKeys nextLeaves (newEvents ++ events) snapshots root.post := by
  obtain ⟨hAnchor, nextLeaves, newEvents, hEvents, _, hNext⟩ :=
    terminal_preserves_tree_inv_with_lane_step pool token system master masterBytes hMasterBytes
      eqRow bytesRow clone metas invoke verifierBoundary cellBytes carried builders tokenId
      hPoolNeSys hPoolNeTok u s v w ownerRow zeroAssign verifierFrame writeData writeFrame
      root hSucc env ix infos sg b a ok body hRootEq hProg accounts data clock slot rent
      hClock hRent hAccEq hDataEq hSlotEq r0 r1 log hSrc hFaithful hBounds hEntryOwner hEntryData
      hAppendSound laneKeys laneLeaves events snapshots hInv
  exact ⟨hAnchor, nextLeaves, newEvents, hEvents, hNext⟩

/-- **Handler 5 (Non-Pool root, adopted per-invocation `RuntimePoolNestedOutcome15At7` + `ForeignZeroAssignAtom`)**:
preserves `PoolTreeStateInv` UNCHANGED! -/
theorem nonPool_preserves_tree_inv
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (hNe : ix.program_id ≠ pool)
    (hAll : AllCallsSucceeded (.call ix infos sg b a ok body))
    (hEp : TreeEndpoints (.call ix infos sg b a ok body))
    (hAtom : AtomPoolOwnerWrite pool ix.program_id body)
    (hZero : ForeignZeroAssignAtom pool ix.program_id body)
    (hGate : NestedPoolGate pool body)
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots b) :
    PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots a := by
  have hIff := nonPool_root_pool_nonzero_iff pool ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate
  refine {
    masterPresent := by
      obtain ⟨hO, hD⟩ := (hIff master).1 hInv.masterPresent.1
      exact ⟨hO, hD ▸ hInv.masterPresent.2⟩
    masterLen := by
      obtain ⟨_, hD⟩ := (hIff master).1 hInv.masterPresent.1
      rw [hD]; exact hInv.masterLen
    lanesDistinct := hInv.lanesDistinct
    lanesValid := fun i => by
      obtain ⟨l, ⟨hLO, hLD, hLM, hLI, hLB, hMNz, hLLt⟩, hV⟩ := hInv.lanesValid i
      obtain ⟨hO, hD⟩ := (hIff (laneKeys i)).1 hLO
      exact ⟨l, ⟨hO, hD ▸ hLD, hLM, hLI, hD ▸ hLB, hMNz, hLLt⟩, hV⟩
    noOtherMasterLanes := by
      intro k hAO hAHdr
      have hNz : PoolNonzeroAccount pool a k := ⟨hAO, hasMasterLaneHeader_nonzero masterBytes _ hAHdr⟩
      obtain ⟨hBO, hD⟩ := (hIff k).2 hNz
      exact hInv.noOtherMasterLanes k hBO (hD ▸ hAHdr)
    leavesFromEvents := hInv.leavesFromEvents
    eventsCanonical := hInv.eventsCanonical
    snapshotsValid := hInv.snapshotsValid
    checkpointsBacked := by
      intro k ck hCk
      have hNz : PoolNonzeroAccount pool a k := ⟨hCk.1, decode_checkpoint_nonzero _ ck hCk.2.1⟩
      obtain ⟨hBO, hD⟩ := (hIff k).2 hNz
      exact hInv.checkpointsBacked k ck ⟨hBO, hD ▸ hCk.2.1, hCk.2.2⟩
  }

/-- **Preprocess preservation (`preprocess13`)**: preserves `PoolTreeStateInv` UNCHANGED (`t.before → t.entry`)! -/
theorem preprocess_preserves_tree_inv
    (pool system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hPoolNeSys : pool ≠ system)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (t : Transaction21)
    (hPre : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots t.before) :
    PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots t.entry := by
  have hPoolEq : ∀ k, (t.before k).copied_owner = pool →
      (t.entry k).copied_owner = pool ∧ (t.entry k).copied_data = (t.before k).copied_data := by
    intro k hBO
    obtain ⟨hOwn, hData | hSys⟩ := hPre.2 k
    · exact ⟨hOwn.trans hBO, hData⟩
    · exact False.elim (hPoolNeSys (hBO.symm.trans hSys))
  have hPoolRev : ∀ k, (t.entry k).copied_owner = pool →
      (t.before k).copied_owner = pool ∧ (t.entry k).copied_data = (t.before k).copied_data := by
    intro k hEO
    obtain ⟨hOwn, hData | hSys⟩ := hPre.2 k
    · exact ⟨hOwn.symm.trans hEO, hData⟩
    · exact False.elim (hPoolNeSys ((hOwn.symm.trans hEO).symm.trans hSys))
  refine {
    masterPresent := by
      obtain ⟨hO, hD⟩ := hPoolEq master hInv.masterPresent.1
      exact ⟨hO, hD ▸ hInv.masterPresent.2⟩
    masterLen := by
      obtain ⟨_, hD⟩ := hPoolEq master hInv.masterPresent.1
      rw [hD]; exact hInv.masterLen
    lanesDistinct := hInv.lanesDistinct
    lanesValid := fun i => by
      obtain ⟨l, ⟨hLO, hLD, hLM, hLI, hLB, hMNz, hLLt⟩, hV⟩ := hInv.lanesValid i
      obtain ⟨hO, hD⟩ := hPoolEq (laneKeys i) hLO
      exact ⟨l, ⟨hO, hD ▸ hLD, hLM, hLI, hD ▸ hLB, hMNz, hLLt⟩, hV⟩
    noOtherMasterLanes := by
      intro k hAO hAHdr
      obtain ⟨hBO, hD⟩ := hPoolRev k hAO
      exact hInv.noOtherMasterLanes k hBO (hD ▸ hAHdr)
    leavesFromEvents := hInv.leavesFromEvents
    eventsCanonical := hInv.eventsCanonical
    snapshotsValid := hInv.snapshotsValid
    checkpointsBacked := by
      intro k ck hCk
      obtain ⟨hBO, hD⟩ := hPoolRev k hCk.1
      exact hInv.checkpointsBacked k ck ⟨hBO, hD ▸ hCk.2.1, hCk.2.2⟩
  }

/-- **Preprocess preservation of `PreInitClean`**: preserves `PreInitClean` (`t.before → t.entry`)! -/
theorem preprocess_preserves_preInitClean
    (pool system : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hPoolNeSys : pool ≠ system)
    (t : Transaction21)
    (hPre : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
    (hClean : PreInitClean pool masterBytes t.before) :
    PreInitClean pool masterBytes t.entry := by
  refine ⟨?_, ?_⟩
  · intro k ck hDec
    obtain ⟨hOwn, hData | hSys⟩ := hPre.2 k
    · exact hClean.1 k ck ⟨hOwn.symm.trans hDec.1, hData ▸ hDec.2.1, hDec.2.2⟩
    · exact False.elim (hPoolNeSys ((hOwn.symm.trans hDec.1).symm.trans hSys))
  · intro k hAO hAHdr
    obtain ⟨hOwn, hData | hSys⟩ := hPre.2 k
    · exact hClean.2 k (hOwn.symm.trans hAO) (hData ▸ hAHdr)
    · exact False.elim (hPoolNeSys ((hOwn.symm.trans hAO).symm.trans hSys))

/-- **Failed transaction preservation (`FailedTransactionRow43`)**: preserves `PoolTreeStateInv` UNCHANGED
(`t.before → t.rolledBack`)! -/
theorem failed_preserves_tree_inv
    (pool system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hPoolNeSys : pool ≠ system)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (t : Transaction21) (hRow : FailedTransactionRow43 system t)
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots t.before) :
    PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots t.rolledBack := by
  have ⟨_, _, _, _, hOwners, _, _, _⟩ := hRow
  have hPoolEq : ∀ k, (t.before k).copied_owner = pool →
      (t.rolledBack k).copied_owner = pool ∧ (t.rolledBack k).copied_data = (t.before k).copied_data := by
    intro k hBO
    have hNotSys : (t.before k).copied_owner ≠ system := by rw [hBO]; exact hPoolNeSys
    exact ⟨(hOwners k).trans hBO, failed_vault_data43 system k t hRow hNotSys⟩
  have hPoolRev : ∀ k, (t.rolledBack k).copied_owner = pool →
      (t.before k).copied_owner = pool ∧ (t.rolledBack k).copied_data = (t.before k).copied_data := by
    intro k hRO
    have hBO : (t.before k).copied_owner = pool := (hOwners k).symm.trans hRO
    exact ⟨hBO, (hPoolEq k hBO).2⟩
  refine {
    masterPresent := by
      obtain ⟨hO, hD⟩ := hPoolEq master hInv.masterPresent.1
      exact ⟨hO, hD ▸ hInv.masterPresent.2⟩
    masterLen := by
      obtain ⟨_, hD⟩ := hPoolEq master hInv.masterPresent.1
      rw [hD]; exact hInv.masterLen
    lanesDistinct := hInv.lanesDistinct
    lanesValid := fun i => by
      obtain ⟨l, ⟨hLO, hLD, hLM, hLI, hLB, hMNz, hLLt⟩, hV⟩ := hInv.lanesValid i
      obtain ⟨hO, hD⟩ := hPoolEq (laneKeys i) hLO
      exact ⟨l, ⟨hO, hD ▸ hLD, hLM, hLI, hD ▸ hLB, hMNz, hLLt⟩, hV⟩
    noOtherMasterLanes := by
      intro k hAO hAHdr
      obtain ⟨hBO, hD⟩ := hPoolRev k hAO
      exact hInv.noOtherMasterLanes k hBO (hD ▸ hAHdr)
    leavesFromEvents := hInv.leavesFromEvents
    eventsCanonical := hInv.eventsCanonical
    snapshotsValid := hInv.snapshotsValid
    checkpointsBacked := by
      intro k ck hCk
      obtain ⟨hBO, hD⟩ := hPoolRev k hCk.1
      exact hInv.checkpointsBacked k ck ⟨hBO, hD ▸ hCk.2.1, hCk.2.2⟩
  }

/-! ## 3. Sequence Induction (`thread21_leaf_provenance_invariant`) and HEADLINES 2 & 3 -/

/-- Witness that leaf insertion event `ev` was actually produced by a successful Pool deposit
(`AS8D`, SPL or native) or successful Pool terminal output (`ASQ8`, PrivateTransfer or Withdrawal,
SPL or native) root `r` targeting `master`! -/
def LeafEventFromRoot (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (r : Execution21) (ev : InsertedLeafEvent) : Prop :=
  r.RootSuccess ∧
  match ev with
  | .deposit lane ownerKey amount assetId salt commitment leaf _ _ _ =>
    ∃ (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
      (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
      (inputs : pair_forest.DepositInputsV1) (drv : deposit.DepositRequestV1)
      (a0 : solana_account_info.AccountInfo),
      depositTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log) ∧
      pair_forest.load_deposit_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok a0 ∧ a0.key = master ∧
      drv.owner_key = ownerKey ∧ drv.amount = amount ∧
      inputs.master.identity.asset_id = assetId ∧ drv.salt = salt ∧
      aspis_statement.pool_v1.format.pool_v1_note_commitment drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt = .ok commitment ∧
      aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
        .ok (.Ok (UScalar.ofNatCore lane.val (by scalar_tac))) ∧
      (∃ w, aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok w) ∧
            aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest w = .ok (.Ok leaf))
  | .terminalTransfer lane pub _ _ =>
    ∃ (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
      (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
      (inputs : pair_forest.TerminalInputsV1),
      run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) ∧
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      terminalPoolBytes inputs.request = masterBytes ∧
      inputs.request.public = .PrivateTransfer pub ∧
      inputs.output_lane.val = lane.val
  | .terminalWithdrawal lane pub _ _ =>
    ∃ (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
      (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
      (inputs : pair_forest.TerminalInputsV1),
      run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) ∧
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      terminalPoolBytes inputs.request = masterBytes ∧
      inputs.request.public = .Withdrawal pub ∧
      inputs.output_lane.val = lane.val

/-- Provenance witness for a committed leaf insertion event at exact `(txIdx, rootIdx)` in `ts`. -/
structure LeafEventProvenance (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ts : List ObservedTransaction13) where
  txIdx : Nat
  rootIdx : Nat
  txLt : txIdx < ts.length
  txCommitted : (ts[txIdx]'txLt).1.committed = true
  rootLt : rootIdx < (ts[txIdx]'txLt).1.instructions.length
  ev : InsertedLeafEvent
  hFromRoot : LeafEventFromRoot pool master masterBytes ((ts[txIdx]'txLt).1.instructions[rootIdx]'rootLt) ev

private def LeafEventProvenance.weakenPrefix {pool master : solana_pubkey.Pubkey}
    {masterBytes : Array U8 32#usize} {ts1 ts2 : List ObservedTransaction13}
    (p : LeafEventProvenance pool master masterBytes ts1) :
    LeafEventProvenance pool master masterBytes (ts1 ++ ts2) where
  txIdx := p.txIdx
  rootIdx := p.rootIdx
  txLt := Nat.lt_of_lt_of_le p.txLt (by simp)
  txCommitted := by simpa [List.getElem_append_left p.txLt] using p.txCommitted
  rootLt := by simpa [List.getElem_append_left p.txLt] using p.rootLt
  ev := p.ev
  hFromRoot := by simpa [List.getElem_append_left p.txLt] using p.hFromRoot

/-- Full provenance record for a Pool checkpoint snapshot created at exact `(txIdx, rootIdx)` in `ts`:
1. `snap.globalRoot = forestGlobalRoot poolCompress poolEmptyLeaf snap.laneLeaves` (real 8-lane depth-20 forest);
2. Every leaf `leaf ∈ snap.laneLeaves i` was inserted by a committed deposit (`AS8D`, SPL or native) or
   committed terminal output (`ASQ8`, PrivateTransfer or Withdrawal, SPL or native) at a **strictly earlier**
   `(evProv.txIdx, evProv.rootIdx)` (`evProv.txIdx < txIdx ∨ (evProv.txIdx = txIdx ∧ evProv.rootIdx < rootIdx)`)! -/
structure LeafProvenanceSnapshot (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ts : List ObservedTransaction13) where
  txIdx : Nat
  rootIdx : Nat
  txLt : txIdx < ts.length
  txCommitted : (ts[txIdx]'txLt).1.committed = true
  rootLt : rootIdx < (ts[txIdx]'txLt).1.instructions.length
  snap : RecordedForestSnapshot pool master
  hLeavesProvenance : ∀ (i : Fin 8) (leaf : Digest12), leaf ∈ snap.laneLeaves i →
    ∃ (evProv : LeafEventProvenance pool master masterBytes ts),
      (evProv.txIdx < txIdx ∨ (evProv.txIdx = txIdx ∧ evProv.rootIdx < rootIdx)) ∧
      evProv.ev.lane = i ∧ evProv.ev.pairLeaf = leaf

private def LeafProvenanceSnapshot.weakenPrefix {pool master : solana_pubkey.Pubkey}
    {masterBytes : Array U8 32#usize} {ts1 ts2 : List ObservedTransaction13}
    (p : LeafProvenanceSnapshot pool master masterBytes ts1) :
    LeafProvenanceSnapshot pool master masterBytes (ts1 ++ ts2) where
  txIdx := p.txIdx
  rootIdx := p.rootIdx
  txLt := Nat.lt_of_lt_of_le p.txLt (by simp)
  txCommitted := by simpa [List.getElem_append_left p.txLt] using p.txCommitted
  rootLt := by simpa [List.getElem_append_left p.txLt] using p.rootLt
  snap := p.snap
  hLeavesProvenance := fun i leaf hMem => by
    obtain ⟨evP, hOrd, hLane, hPair⟩ := p.hLeavesProvenance i leaf hMem
    exact ⟨evP.weakenPrefix, hOrd, hLane, hPair⟩

/-- Inner root-sequence induction (`Thread21`) for a single committed transaction, carrying
`PoolTreeStateInv` together with strictly-ordered `(rootIdx, ev)` and `(rootIdx, snap)` witnesses! -/
theorem thread21_leaf_provenance_invariant_with_lane_prefix
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (boxFromVec : BoxArrayFromVec8 Lane12)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (rs : List Execution21) (entrySt afterSt : PhysicalAccountState)
    (hThread : Thread21 rs entrySt afterSt)
    (hRoots : ∀ r ∈ rs,
      RootClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
        pool cellBytes cellLamports u s v w lamportPost r)
    (laneLeaves0 : Fin 8 → List Digest12) (events0 : List InsertedLeafEvent)
    (snapshots0 : List (RecordedForestSnapshot pool master))
    (hInv0 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves0 events0 snapshots0 entrySt) :
    ∃ (laneLeaves1 : Fin 8 → List Digest12)
      (addedEvs : List (Nat × InsertedLeafEvent))
      (addedSnaps : List (Nat × RecordedForestSnapshot pool master)),
      (∀ p ∈ addedEvs, ∃ hlt : p.1 < rs.length, LeafEventFromRoot pool master masterBytes (rs[p.1]'hlt) p.2) ∧
      (∀ q ∈ addedSnaps, q.1 < rs.length ∧
        ∀ (i : Fin 8) (leaf : Digest12), leaf ∈ q.2.laneLeaves i →
          (∃ ev ∈ events0, ev.lane = i ∧ ev.pairLeaf = leaf) ∨
          (∃ p ∈ addedEvs, p.1 < q.1 ∧ p.2.lane = i ∧ p.2.pairLeaf = leaf)) ∧
      PoolTreeStateInv pool master masterBytes laneKeys laneLeaves1
        (addedEvs.map Prod.snd ++ events0) (addedSnaps.map Prod.snd ++ snapshots0) afterSt ∧
      (∀ i, ∃ suffix, laneLeaves1 i = laneLeaves0 i ++ suffix) ∧
      (∀ (j : Nat) (hj : j < rs.length)
        (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
        (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        (rs[j]'hj).RootSuccess →
        run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
        EntryOwner8 accounts (rs[j]'hj).pre →
        AspisContracts.EntryData cellBytes accounts (rs[j]'hj) →
        pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        (∃ snap ∈ snapshots0,
          snap.globalRoot = terminalAnchorRoot inputs.request ∧
          snap.checkpointSeq = terminalAnchorSeq inputs.request) ∨
        (∃ q ∈ addedSnaps, q.1 < j ∧
          q.2.globalRoot = terminalAnchorRoot inputs.request ∧
          q.2.checkpointSeq = terminalAnchorSeq inputs.request)) := by
  induction hThread generalizing laneLeaves0 events0 snapshots0 with
  | nil st =>
    refine ⟨laneLeaves0, [], [], (fun _ h => nomatch h), (fun _ h => nomatch h), hInv0, fun _ => ⟨[], by simp⟩, ?_⟩
    intro j hj; simp at hj
  | cons r rest b a link hTail ih =>
    have hInvR : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves0 events0 snapshots0 r.pre := by
      rw [link]; exact hInv0
    have hClassR := hRoots r List.mem_cons_self
    -- Step across single root `r`
    have hStepR : ∃ (lMid : Fin 8 → List Digest12) (evR : List InsertedLeafEvent)
        (snR : List (RecordedForestSnapshot pool master)),
        (∀ ev ∈ evR, LeafEventFromRoot pool master masterBytes r ev) ∧
        (∀ sn ∈ snR, ∀ (i : Fin 8) (leaf : Digest12), leaf ∈ sn.laneLeaves i →
          ∃ ev ∈ events0, ev.lane = i ∧ ev.pairLeaf = leaf) ∧
        LaneHistoryStep laneLeaves0 lMid evR ∧
        PoolTreeStateInv pool master masterBytes laneKeys lMid (evR ++ events0) (snR ++ snapshots0) r.post := by
      cases hClassR with
      | nonPoolRoot ix infos sg b' a' ok body hNe hAll hEp hAtom hZero hGate =>
        exact ⟨laneLeaves0, [], [], (fun _ h => nomatch h), (fun _ h => nomatch h), .unchanged,
          by simpa only [Execution21.post, List.nil_append, hAll.1, ↓reduceIte] using
            nonPool_preserves_tree_inv pool master masterBytes laneKeys laneLeaves0 events0 snapshots0
              ix infos sg b' a' ok body hNe hAll hEp hAtom hZero hGate hInvR⟩
      | poolRoot env _ hSucc hEp hAppR =>
        have hSrc := poolRootSourceF16_of_entrypoint env pool eqRow clone metas createExecute createBoundary
          createMeta allocateMeta assignMeta transferMeta invoke verifierBoundary
          u s v w lamportPost unsignedFrame signedFrame createFrame verifierFrame
          writeData lamportBoundary cellBytes cellLamports lamportsCarried r hEp
        cases hSrc with
        | «initialize» ix infos _ _ _ _ _ _ _ rent _ r0 r1 log hT hF hB hEO hED =>
          exact ⟨laneLeaves0, [], [], (fun _ h => nomatch h), (fun _ h => nomatch h), .unchanged,
            initialize_later_preserves_tree_inv pool token system master masterBytes hMasterBytes
              eqRow bytesRow cellBytes carried builders tokenId hPoolNeSys hPoolNeTok u s v w
              ownerRow zeroAssign writeData writeFrame r hSucc infos ix.data.slice rent r0 r1 log hT hF hB hEO hED
              laneKeys laneLeaves0 events0 snapshots0 hInvR⟩
        | deposit ix infos _ _ _ _ _ _ _ rent _ r0 r1 log hT hF hB hEO hED =>
          obtain ⟨lMid, evR, hEvSpec, hLaneStep, hInvPost⟩ :=
            deposit_preserves_tree_inv_with_lane_step pool token system master masterBytes hMasterBytes
              eqRow bytesRow cellBytes carried builders tokenId hPoolNeSys hPoolNeTok u s v w
              ownerRow zeroAssign writeData writeFrame r hSucc infos ix.data.slice rent r0 r1 log hT hF hB hEO hED
              laneKeys laneLeaves0 events0 snapshots0 hInvR
          refine ⟨lMid, evR, [], ?_, (fun _ h => nomatch h), hLaneStep, hInvPost⟩
          intro ev hev
          obtain ⟨inputs, drv, a0, comm, leaf, lid, hLt, hC, hDL, hPair, hLd, _, hA0, hA0M, rfl⟩ := hEvSpec ev hev
          exact ⟨hSucc, infos, ix.data.slice, rent, r0, r1, log, inputs, drv, a0, hT, hLd, hA0, hA0M, rfl, rfl, rfl, rfl, hC, hDL, hPair⟩
        | checkpoint ix infos _ _ _ _ _ _ _ rent _ r0 r1 log hT hF hB hEO hED =>
          obtain ⟨snR, hSnLeaves, hInvPost⟩ :=
            checkpoint_preserves_tree_inv pool system master masterBytes hMasterBytes
              eqRow bytesRow boxFromVec cellBytes carried builders hPoolNeSys u s v w
              ownerRow zeroAssign writeData writeFrame r hSucc infos ix.data.slice rent r0 r1 log hT hF hB hEO hED
              laneKeys laneLeaves0 events0 snapshots0 hInvR
          refine ⟨laneLeaves0, [], snR, (fun _ h => nomatch h), ?_, .unchanged, hInvPost⟩
          intro sn hsn i leaf hMem
          rw [hSnLeaves sn hsn] at hMem
          exact hInvR.leavesFromEvents i leaf hMem
        | terminal ix infos sg b' a' ok body hEq hProg clock rent hClock hRent r0 r1 log hT hF hB hEO hED =>
          obtain ⟨_, lMid, evR, hEvSpec, hLaneStep, hInvPost⟩ :=
            terminal_preserves_tree_inv_with_lane_step pool token system master masterBytes hMasterBytes
              eqRow bytesRow clone metas invoke verifierBoundary cellBytes carried builders
              tokenId hPoolNeSys hPoolNeTok u s v w ownerRow zeroAssign verifierFrame writeData writeFrame
              r hSucc env ix infos sg b' a' ok body hEq hProg infos ix.data.slice clock clock.slot rent
              hClock hRent rfl rfl rfl r0 r1 log hT hF hB hEO hED hAppR
              laneKeys laneLeaves0 events0 snapshots0 hInvR
          refine ⟨lMid, evR, [], ?_, (fun _ h => nomatch h), hLaneStep, hInvPost⟩
          intro ev hev
          obtain ⟨inputs, hLt, hLd, hPB, hCase⟩ := hEvSpec ev hev
          rcases hCase with ⟨pub, hPub, rfl⟩ | ⟨pub, hPub, rfl⟩
          · exact ⟨hSucc, infos, ix.data.slice, clock.slot, rent, r0, r1, log, inputs, hT, hLd, hPB, hPub, rfl⟩
          · exact ⟨hSucc, infos, ix.data.slice, clock.slot, rent, r0, r1, log, inputs, hT, hLd, hPB, hPub, rfl⟩
    obtain ⟨lMid, evR, snR, hEvR, hSnR, hLaneStep, hInvMid⟩ := hStepR
    obtain ⟨lEnd, evTail, snTail, hEvTail, hSnTail, hInvEnd, hTailPrefix, hTermTail⟩ :=
      ih (fun x hx => hRoots x (List.mem_cons_of_mem r hx)) lMid (evR ++ events0) (snR ++ snapshots0) hInvMid
    let addedEvs : List (Nat × InsertedLeafEvent) :=
      evTail.map (fun p => (p.1 + 1, p.2)) ++ evR.map (fun ev => (0, ev))
    let addedSnaps : List (Nat × RecordedForestSnapshot pool master) :=
      snTail.map (fun q => (q.1 + 1, q.2)) ++ snR.map (fun sn => (0, sn))
    refine ⟨lEnd, addedEvs, addedSnaps, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [addedEvs, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨ev, hev, rfl⟩
      · obtain ⟨hlt, hFr⟩ := hEvTail q hq
        exact ⟨Nat.succ_lt_succ hlt, by simpa using hFr⟩
      · exact ⟨Nat.zero_lt_succ _, by simpa using hEvR ev hev⟩
    · intro q hq
      simp only [addedSnaps, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q', hq', rfl⟩ | ⟨sn, hsn, rfl⟩
      · obtain ⟨hlt, hL⟩ := hSnTail q' hq'
        refine ⟨Nat.succ_lt_succ hlt, fun i leaf hMem => ?_⟩
        rcases hL i leaf hMem with ⟨ev, hev, h1, h2⟩ | ⟨p, hp, hpLt, h1, h2⟩
        · rcases List.mem_append.mp hev with hInR | hOld
          · exact Or.inr ⟨(0, ev), List.mem_append_right _ (List.mem_map.mpr ⟨ev, hInR, rfl⟩),
              Nat.zero_lt_succ _, h1, h2⟩
          · exact Or.inl ⟨ev, hOld, h1, h2⟩
        · exact Or.inr ⟨(p.1 + 1, p.2), List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩),
            Nat.succ_lt_succ hpLt, h1, h2⟩
      · exact ⟨Nat.zero_lt_succ _, fun i leaf hMem => Or.inl (hSnR sn hsn i leaf hMem)⟩
    · have hEvMap : addedEvs.map Prod.snd ++ events0 = evTail.map Prod.snd ++ (evR ++ events0) := by
        simp [addedEvs, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
      have hSnMap : addedSnaps.map Prod.snd ++ snapshots0 = snTail.map Prod.snd ++ (snR ++ snapshots0) := by
        simp [addedSnaps, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
      rw [hEvMap, hSnMap]; exact hInvEnd
    · intro i
      obtain ⟨s1, h1⟩ := hLaneStep.prefix i
      obtain ⟨s2, h2⟩ := hTailPrefix i
      exact ⟨s1 ++ s2, by rw [h2, h1, List.append_assoc]⟩
    · intro j hj accounts data slot rent r0 r1 log inputs hSuccR hRunR hEO hED hLoad hTarget
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hEO hED
        obtain ⟨_, ca, _, _, _, hCkDec, hRootEq, hSeqEq⟩ :=
          terminal_load_anchor_extract eqRow cellBytes carried r pool accounts data hEO hED inputs hLoad
        rw [hTarget] at hCkDec
        obtain ⟨sn, hSn, hR, hS⟩ := hInvR.checkpointsBacked ca.key inputs.checkpoint hCkDec
        exact Or.inl ⟨sn, hSn, hR.symm.trans hRootEq, hS.symm.trans hSeqEq⟩
      | succ j' =>
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        simp only [List.getElem_cons_succ] at hSuccR hEO hED
        rcases hTermTail j' hj' accounts data slot rent r0 r1 log inputs hSuccR hRunR hEO hED hLoad hTarget with
          ⟨sn, hSn, hR, hS⟩ | ⟨q, hq, hqLt, hR, hS⟩
        · rcases List.mem_append.mp hSn with hInR | hOld
          · exact Or.inr ⟨(0, sn), List.mem_append_right _ (List.mem_map.mpr ⟨sn, hInR, rfl⟩),
              Nat.zero_lt_succ j', hR, hS⟩
          · exact Or.inl ⟨sn, hOld, hR, hS⟩
        · exact Or.inr ⟨(q.1 + 1, q.2), List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩),
            Nat.succ_lt_succ hqLt, hR, hS⟩

theorem thread21_leaf_provenance_invariant
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (boxFromVec : BoxArrayFromVec8 Lane12)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (rs : List Execution21) (entrySt afterSt : PhysicalAccountState)
    (hThread : Thread21 rs entrySt afterSt)
    (hRoots : ∀ r ∈ rs,
      RootClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
        pool cellBytes cellLamports u s v w lamportPost r)
    (laneLeaves0 : Fin 8 → List Digest12) (events0 : List InsertedLeafEvent)
    (snapshots0 : List (RecordedForestSnapshot pool master))
    (hInv0 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves0 events0 snapshots0 entrySt) :
    ∃ (laneLeaves1 : Fin 8 → List Digest12)
      (addedEvs : List (Nat × InsertedLeafEvent))
      (addedSnaps : List (Nat × RecordedForestSnapshot pool master)),
      (∀ p ∈ addedEvs, ∃ hlt : p.1 < rs.length, LeafEventFromRoot pool master masterBytes (rs[p.1]'hlt) p.2) ∧
      (∀ q ∈ addedSnaps, q.1 < rs.length ∧
        ∀ (i : Fin 8) (leaf : Digest12), leaf ∈ q.2.laneLeaves i →
          (∃ ev ∈ events0, ev.lane = i ∧ ev.pairLeaf = leaf) ∨
          (∃ p ∈ addedEvs, p.1 < q.1 ∧ p.2.lane = i ∧ p.2.pairLeaf = leaf)) ∧
      PoolTreeStateInv pool master masterBytes laneKeys laneLeaves1
        (addedEvs.map Prod.snd ++ events0) (addedSnaps.map Prod.snd ++ snapshots0) afterSt ∧
      (∀ (j : Nat) (hj : j < rs.length)
        (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
        (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        (rs[j]'hj).RootSuccess →
        run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
        EntryOwner8 accounts (rs[j]'hj).pre →
        AspisContracts.EntryData cellBytes accounts (rs[j]'hj) →
        pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        (∃ snap ∈ snapshots0,
          snap.globalRoot = terminalAnchorRoot inputs.request ∧
          snap.checkpointSeq = terminalAnchorSeq inputs.request) ∨
        (∃ q ∈ addedSnaps, q.1 < j ∧
          q.2.globalRoot = terminalAnchorRoot inputs.request ∧
          q.2.checkpointSeq = terminalAnchorSeq inputs.request)) := by
  obtain ⟨laneLeaves1, addedEvs, addedSnaps, hEvents, hSnapshots, hNext, _, hAnchors⟩ :=
    thread21_leaf_provenance_invariant_with_lane_prefix pool token system master masterBytes hMasterBytes
      eqRow bytesRow boxFromVec clone metas createExecute createBoundary
      createMeta allocateMeta assignMeta transferMeta invoke verifierBoundary cellBytes carried
      cellLamports lamportsCarried builders systemId tokenId hPoolNeSys hPoolNeTok u s v w lamportPost
      ownerRow zeroAssign unsignedFrame signedFrame createFrame verifierFrame writeData writeFrame
      lamportBoundary laneKeys rs entrySt afterSt hThread hRoots laneLeaves0 events0 snapshots0 hInv0
  exact ⟨laneLeaves1, addedEvs, addedSnaps, hEvents, hSnapshots, hNext, hAnchors⟩

/-- **HEADLINE 2 (`checkpoint_tree_sequence_invariant`) — Full M-F1-6 Combined Invariant (ROOTS + LEAVES + CR Dichotomy + Depth-24 Path)**:
Over ANY committed transaction sequence `Transactions13 (initTx :: rest) before after` starting from a
pre-initialization clean state `PreInitClean pool masterBytes before`, where:
- `initTx` is a committed transaction whose first root `initRoot` initializes `master` (`AS8I`, SPL or native)
  under `InitializeCreatedCopyFaithful`, followed by zero or more `RootClassF16` + `TerminalRootAppendSound` roots;
- every subsequent transaction `t ∈ rest` satisfies `TxClassF16` (covering `AS8I`, `AS8C`, `AS8D`, `ASQ8` for
  BOTH `PrivateTransfer` and `Withdrawal` and BOTH SPL and native SOL, arbitrary non-Pool roots under adopted
  `RuntimePoolNestedOutcome15At7`, and failed/rolled-back transactions under `FailedTransactionRow43`) together
  with per-Pool-root `TerminalRootAppendSound env` bound to the same per-invocation `env` as `RuntimeFaithfulPool33`:

For EVERY committed transaction index `i < (initTx :: rest).length` and EVERY successful Pool terminal root
at `(i, j)` targeting `masterBytes`:
1. **(Part 1 — ROOTS)**: There is a strictly earlier committed `AS8C` checkpoint snapshot `snap` at
   `(snap.txIdx, snap.rootIdx)` (`snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)`) whose
   `(globalRoot, checkpointSeq)` equals `(terminalAnchorRoot inputs.request, terminalAnchorSeq inputs.request)`.
2. **(Part 2 — LEAVES)**: `snap.snap.globalRoot = forestGlobalRoot poolCompress poolEmptyLeaf snap.snap.laneLeaves`
   (the exact 8-lane depth-20 Merkle forest root of the Pool's commitment tree), AND every leaf
   `leaf ∈ snap.snap.laneLeaves lane` was inserted by a strictly earlier committed deposit (`AS8D`, SPL/native)
   or committed terminal output (`ASQ8`, PrivateTransfer/Withdrawal, SPL/native) at `(evProv.txIdx, evProv.rootIdx)`
   with `evProv.txIdx < snap.txIdx ∨ (evProv.txIdx = snap.txIdx ∧ evProv.rootIdx < snap.rootIdx)`.
3. **(Deterministic CR Multiset-Binding Dichotomy)**: For ANY alternative 8-lane forest `altLeaves` matching
   the accepted anchor root (`forestGlobalRoot poolCompress poolEmptyLeaf altLeaves = terminalAnchorRoot inputs.request`),
   EITHER `forestNonEmptyLeafMultiset poolEmptyLeaf altLeaves = forestNonEmptyLeafMultiset poolEmptyLeaf snap.snap.laneLeaves`
   (uniquely determining the multiset of non-empty leaves under the anchor root), OR `HasCompressionCollision poolCompress`.
4. **(Depth-24 Note Inclusion Path Corollary)**: For ANY note commitment `note` and depth-24 Merkle path `path`
   verifying to `terminalAnchorRoot inputs.request`, EITHER `note` is the left or right child of a pair leaf
   `(snap.snap.laneLeaves lane).getD idx poolEmptyLeaf` (`idx < 2^20`), OR `HasCompressionCollision poolCompress`! -/
theorem checkpoint_tree_sequence_invariant
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (boxFromVec : BoxArrayFromVec8 Lane12)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (initTx : ObservedTransaction13) (rest : List ObservedTransaction13)
    (before after : PhysicalAccountState)
    (hSeq : Transactions13 (initTx :: rest) before after)
    (hClean : PreInitClean pool masterBytes before)
    (initRoot : Execution21) (initTail : List Execution21)
    (hInitCommitted : initTx.1.committed = true)
    (hInitPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system initTx.1)
    (hInitInsts : initTx.1.instructions = initRoot :: initTail)
    (hInitThread : Thread21 initTx.1.instructions initTx.1.entry initTx.1.after)
    (initEnv : InvocationSyscalls7)
    (initIx : solana_instruction.Instruction) (initInfos : Slice solana_account_info.AccountInfo)
    (initSg : List solana_pubkey.Pubkey) (initB initA : PhysicalAccountState)
    (initOk : Bool) (initBody : Execution21)
    (hInitEq : initRoot = .call initIx initInfos initSg initB initA initOk initBody)
    (hInitProg : initIx.program_id = pool)
    (hInitSucc : initRoot.RootSuccess)
    (hInitProc : processAt7 initEnv pool initInfos initIx.data.slice = .ok (.Ok ()))
    (hInitFaith : AspisContracts.RuntimeFaithfulPool33 initEnv pool initInfos initIx.data.slice u s v w lamportPost initRoot)
    (hInitBounds : ∀ log, processTraceAt7 initEnv pool initInfos initIx.data.slice [] = .ok (.Ok (), log) →
      WriteLogInBounds32 u s v w lamportPost initRoot.pre log)
    (hInitMagic : initIx.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8])
    (hInitCopy : ∀ rent log,
      initEnv.rent = .ok (.Ok rent) →
      initializeTrace solana pool initInfos initIx.data.slice rent () [] = .ok ((.Ok (), ()), log) →
      InitializeCreatedCopyFaithful pool u s v w initInfos initIx.data.slice rent () () log initRoot.pre)
    (hInitMasterKey : ∃ a0, Slice.index_usize initInfos 0#usize = .ok a0 ∧ a0.key = master)
    (hInitTailRoots : ∀ r ∈ initTail,
      RootClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
        pool cellBytes cellLamports u s v w lamportPost r)
    (hRestClass : ∀ t ∈ rest,
      TxClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
        pool system cellBytes cellLamports u s v w lamportPost t) :
    ∀ (i : Nat) (hi : i < (initTx :: rest).length),
      ((initTx :: rest)[i]'hi).1.committed = true →
      ∀ (j : Nat) (hj : j < ((initTx :: rest)[i]'hi).1.instructions.length)
        (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
        (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        (((initTx :: rest)[i]'hi).1.instructions[j]'hj).RootSuccess →
        run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
        EntryOwner8 accounts (((initTx :: rest)[i]'hi).1.instructions[j]'hj).pre →
        AspisContracts.EntryData cellBytes accounts (((initTx :: rest)[i]'hi).1.instructions[j]'hj) →
        pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        ∃ (snap : LeafProvenanceSnapshot pool master masterBytes (initTx :: rest)),
          (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
          snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
          snap.snap.checkpointSeq = terminalAnchorSeq inputs.request ∧
          (∀ altLeaves : Fin 8 → List Digest12,
            forestGlobalRoot poolCompress poolEmptyLeaf altLeaves = terminalAnchorRoot inputs.request →
            forestNonEmptyLeafMultiset poolEmptyLeaf altLeaves =
              forestNonEmptyLeafMultiset poolEmptyLeaf snap.snap.laneLeaves ∨
            HasCompressionCollision poolCompress) ∧
          (∀ (note : Digest12) (path : Fin 24 → Bool × Digest12),
            merklePathFold poolCompress note 24 path = terminalAnchorRoot inputs.request →
            (∃ (lane : Fin 8) (idx : Nat), idx < 2 ^ 20 ∧
              ∃ sib, poolCompress note sib = (snap.snap.laneLeaves lane).getD idx poolEmptyLeaf ∨
                     poolCompress sib note = (snap.snap.laneLeaves lane).getD idx poolEmptyLeaf) ∨
            HasCompressionCollision poolCompress) := by
  have hPoolNeSys0 : pool ≠ system := hPoolNeSys system systemId
  -- Step 1: Discharge `initRoot` via `initialize_of_entrypoint_magic`, establish `PoolTreeStateInv`, and thread across `initTail`!
  obtain ⟨initRent, initLog, hInitRent, hInitTrace, hInitFaithful, hInitBounds30⟩ :=
    initialize_of_entrypoint_magic initEnv pool u s v w lamportPost initRoot initIx initInfos
      hInitProc hInitFaith hInitBounds hInitMagic
  simp only [Transactions13] at hSeq
  obtain ⟨hInitBefore, hRestSeq⟩ := hSeq
  rw [hInitInsts] at hInitThread
  cases hInitThread with
  | cons _ _ _ _ hInitLink hInitTailThread =>
    have hCleanEntry : PreInitClean pool masterBytes initTx.1.entry :=
      preprocess_preserves_preInitClean pool system masterBytes hPoolNeSys0 initTx.1 hInitPreprocess
        (hInitBefore ▸ hClean)
    have hCleanRoot : PreInitClean pool masterBytes initRoot.pre := hInitLink ▸ hCleanEntry
    obtain ⟨laneKeys, _, hInvAfterInitRoot⟩ :=
      initialize_establishes_tree_inv pool token system master masterBytes hMasterBytes eqRow builders tokenId
        hPoolNeSys hPoolNeTok u s v w ownerRow zeroAssign writeData writeFrame initRoot hInitSucc
        initInfos initIx.data.slice initRent () () initLog hInitTrace hInitFaithful hInitBounds30
        (hInitCopy initRent initLog hInitRent hInitTrace) hInitMasterKey hCleanRoot
    obtain ⟨lInitEnd, evInitTail, snInitTail, hEvInitTail, hSnInitTail, hInvInitAfter, hTermInitTail⟩ :=
      thread21_leaf_provenance_invariant pool token system master masterBytes hMasterBytes
        eqRow bytesRow boxFromVec clone metas createExecute createBoundary
        createMeta allocateMeta assignMeta transferMeta invoke verifierBoundary
        cellBytes carried cellLamports lamportsCarried builders
        systemId tokenId hPoolNeSys hPoolNeTok u s v w lamportPost ownerRow zeroAssign
        unsignedFrame signedFrame createFrame verifierFrame writeData writeFrame lamportBoundary
        laneKeys initTail initRoot.post initTx.1.after hInitTailThread hInitTailRoots
        (fun _ => []) [] [] hInvAfterInitRoot
    -- Pack `[initTx]` provenance lists
    let evProvs0 : List (LeafEventProvenance pool master masterBytes [initTx]) :=
      evInitTail.attach.map (fun ⟨p, hp⟩ =>
        let hlt := (hEvInitTail p hp).1
        { txIdx := 0, rootIdx := p.1 + 1, txLt := by simp, txCommitted := by simp [hInitCommitted]
          rootLt := by simp [hInitInsts, hlt]
          ev := p.2
          hFromRoot := by simpa [hInitInsts] using (hEvInitTail p hp).2 })
    let snProvs0 : List (LeafProvenanceSnapshot pool master masterBytes [initTx]) :=
      snInitTail.attach.map (fun ⟨q, hq⟩ =>
        let hqSpec := hSnInitTail q hq
        { txIdx := 0, rootIdx := q.1 + 1, txLt := by simp, txCommitted := by simp [hInitCommitted]
          rootLt := by simp [hInitInsts, hqSpec.1]
          snap := q.2
          hLeavesProvenance := fun lane leaf hMem => by
            rcases hqSpec.2 lane leaf hMem with ⟨_, hNil, _⟩ | ⟨p, hp, hpLt, h1, h2⟩
            · exact False.elim (List.not_mem_nil hNil)
            · exact ⟨{ txIdx := 0, rootIdx := p.1 + 1, txLt := by simp, txCommitted := by simp [hInitCommitted]
                       rootLt := by simp [hInitInsts, (hEvInitTail p hp).1]
                       ev := p.2
                       hFromRoot := by simpa [hInitInsts] using (hEvInitTail p hp).2 },
                Or.inr ⟨rfl, Nat.succ_lt_succ hpLt⟩, h1, h2⟩ })
    have hEvMap0 : evProvs0.map LeafEventProvenance.ev = evInitTail.map Prod.snd := by
      simp only [evProvs0, List.map_map, Function.comp_def]
      have : ∀ l : List (Nat × InsertedLeafEvent), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
        intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
      exact this evInitTail
    have hSnMap0 : snProvs0.map LeafProvenanceSnapshot.snap = snInitTail.map Prod.snd := by
      simp only [snProvs0, List.map_map, Function.comp_def]
      have : ∀ l : List (Nat × RecordedForestSnapshot pool master), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
        intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
      exact this snInitTail
    have hInvBase : PoolTreeStateInv pool master masterBytes laneKeys lInitEnd
        (evProvs0.map LeafEventProvenance.ev) (snProvs0.map LeafProvenanceSnapshot.snap) initTx.1.after := by
      rw [hEvMap0, hSnMap0]; simpa using hInvInitAfter
    -- Base terminal anchor property for `[initTx]`
    have hBaseTerm : ∀ (i : Nat) (hi : i < [initTx].length),
        ([initTx][i]'hi).1.committed = true →
        ∀ (j : Nat) (hj : j < ([initTx][i]'hi).1.instructions.length)
          (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
          (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
          (inputs : pair_forest.TerminalInputsV1),
          (([initTx][i]'hi).1.instructions[j]'hj).RootSuccess →
          run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
          EntryOwner8 accounts (([initTx][i]'hi).1.instructions[j]'hj).pre →
          AspisContracts.EntryData cellBytes accounts (([initTx][i]'hi).1.instructions[j]'hj) →
          pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
          terminalPoolBytes inputs.request = masterBytes →
          ∃ (snap : LeafProvenanceSnapshot pool master masterBytes [initTx]),
            (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
            snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
            snap.snap.checkpointSeq = terminalAnchorSeq inputs.request := by
      intro i hi _ j hj accounts data slot rent r0 r1 log inputs hSuccR hRunR hEO hED hLoad hTgt
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_zero] at hSuccR hEO hED hj
      cases j with
      | zero =>
        -- `initRoot.pre` satisfies `PreInitClean`, so NO Pool-owned `ASC8` checkpoint for `masterBytes` exists!
        have hEO0 : EntryOwner8 accounts initRoot.pre := by simpa [hInitInsts] using hEO
        have hED0 : AspisContracts.EntryData cellBytes accounts initRoot := by simpa [hInitInsts] using hED
        obtain ⟨_, ca, _, _, _, hCkDec, _, _⟩ :=
          terminal_load_anchor_extract eqRow cellBytes carried initRoot pool accounts data hEO0 hED0 inputs hLoad
        rw [hTgt] at hCkDec
        exact False.elim (hCleanRoot.1 ca.key inputs.checkpoint hCkDec)
      | succ j' =>
        have hj' : j' < initTail.length := by simp [hInitInsts] at hj; omega
        have hSucc' : (initTail[j']'hj').RootSuccess := by simpa [hInitInsts] using hSuccR
        have hEO' : EntryOwner8 accounts (initTail[j']'hj').pre := by simpa [hInitInsts] using hEO
        have hED' : AspisContracts.EntryData cellBytes accounts (initTail[j']'hj') := by simpa [hInitInsts] using hED
        rcases hTermInitTail j' hj' accounts data slot rent r0 r1 log inputs hSucc' hRunR hEO' hED' hLoad hTgt with
          ⟨_, hNil, _⟩ | ⟨q, hq, hqLt, hR, hS⟩
        · exact False.elim (List.not_mem_nil hNil)
        · have hqSpec := hSnInitTail q hq
          refine ⟨{ txIdx := 0, rootIdx := q.1 + 1, txLt := by simp, txCommitted := by simp [hInitCommitted]
                    rootLt := by simp [hInitInsts, hqSpec.1]
                    snap := q.2
                    hLeavesProvenance := fun lane leaf hMem => by
                      rcases hqSpec.2 lane leaf hMem with ⟨_, hNil, _⟩ | ⟨p, hp, hpLt, h1, h2⟩
                      · exact False.elim (List.not_mem_nil hNil)
                      · exact ⟨{ txIdx := 0, rootIdx := p.1 + 1, txLt := by simp, txCommitted := by simp [hInitCommitted]
                                 rootLt := by simp [hInitInsts, (hEvInitTail p hp).1]
                                 ev := p.2
                                 hFromRoot := by simpa [hInitInsts] using (hEvInitTail p hp).2 },
                          Or.inr ⟨rfl, Nat.succ_lt_succ hpLt⟩, h1, h2⟩ },
            Or.inr ⟨rfl, Nat.succ_lt_succ hqLt⟩, hR, hS⟩
    -- Step 2: Induct over `rest` from the back (`List.reverseRecOn`) so prefix indices stay invariant!
    have hInd : ∀ (rs' : List ObservedTransaction13) (endSt : PhysicalAccountState),
        Transactions13 rs' initTx.1.after endSt →
        (∀ t ∈ rs', TxClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
          pool system cellBytes cellLamports u s v w lamportPost t) →
        ∃ (lCur : Fin 8 → List Digest12)
          (evProvs : List (LeafEventProvenance pool master masterBytes (initTx :: rs')))
          (snProvs : List (LeafProvenanceSnapshot pool master masterBytes (initTx :: rs'))),
          PoolTreeStateInv pool master masterBytes laneKeys lCur
            (evProvs.map LeafEventProvenance.ev) (snProvs.map LeafProvenanceSnapshot.snap) endSt ∧
          (∀ (i : Nat) (hi : i < (initTx :: rs').length),
            ((initTx :: rs')[i]'hi).1.committed = true →
            ∀ (j : Nat) (hj : j < ((initTx :: rs')[i]'hi).1.instructions.length)
              (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
              (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
              (inputs : pair_forest.TerminalInputsV1),
              (((initTx :: rs')[i]'hi).1.instructions[j]'hj).RootSuccess →
              run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
              EntryOwner8 accounts (((initTx :: rs')[i]'hi).1.instructions[j]'hj).pre →
              AspisContracts.EntryData cellBytes accounts (((initTx :: rs')[i]'hi).1.instructions[j]'hj) →
              pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
              terminalPoolBytes inputs.request = masterBytes →
              ∃ (snap : LeafProvenanceSnapshot pool master masterBytes (initTx :: rs')),
                (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
                snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
                snap.snap.checkpointSeq = terminalAnchorSeq inputs.request) := by
      intro rs' endSt hRS hRC
      induction rs' using List.reverseRecOn generalizing endSt with
      | nil =>
        have hEq : initTx.1.after = endSt := hRS
        subst hEq
        exact ⟨lInitEnd, evProvs0, snProvs0, hInvBase, hBaseTerm⟩
      | append_singleton pref tx ih =>
        have hSplit : ∃ mid, Transactions13 pref initTx.1.after mid ∧ tx.1.before = mid ∧ tx.1.after = endSt := by
          clear ih hRC
          have : ∀ (l : List ObservedTransaction13) (b0 : PhysicalAccountState),
              Transactions13 (l ++ [tx]) b0 endSt →
              ∃ mid, Transactions13 l b0 mid ∧ tx.1.before = mid ∧ tx.1.after = endSt := by
            intro l; induction l with
            | nil => intro b0 h; simp only [List.nil_append, Transactions13] at h ⊢; exact ⟨b0, rfl, h.1, h.2⟩
            | cons x xs ihL =>
              intro b0 h; simp only [List.cons_append, Transactions13] at h ⊢
              obtain ⟨mid, h1, h2, h3⟩ := ihL x.1.after h.2
              exact ⟨mid, ⟨h.1, h1⟩, h2, h3⟩
          exact this pref initTx.1.after hRS
        obtain ⟨mid, hPrefSeq, hTxBefore, hTxAfter⟩ := hSplit
        obtain ⟨lMid, evPref, snPref, hInvMid, hPrefTerm⟩ := ih mid hPrefSeq
          (fun t ht => hRC t (List.mem_append_left _ ht))
        have hConsEq : initTx :: (pref ++ [tx]) = (initTx :: pref) ++ [tx] := rfl
        have hTxClass := hRC tx (List.mem_append_right _ List.mem_cons_self)
        cases hTxClass with
        | failed hFailed hRow =>
          have hOutEq : tx.1.after = tx.1.rolledBack := by simp [Transaction21.after, hFailed]
          have hInvEnd : PoolTreeStateInv pool master masterBytes laneKeys lMid
              (evPref.map LeafEventProvenance.ev) (snPref.map LeafProvenanceSnapshot.snap) endSt := by
            rw [← hTxAfter, hOutEq]
            exact failed_preserves_tree_inv pool system master masterBytes hPoolNeSys0 laneKeys lMid _ _
              tx.1 hRow (hTxBefore ▸ hInvMid)
          refine ⟨lMid, evPref.map LeafEventProvenance.weakenPrefix, snPref.map LeafProvenanceSnapshot.weakenPrefix, ?_, ?_⟩
          · simpa [List.map_map, Function.comp_def, LeafEventProvenance.weakenPrefix,
              LeafProvenanceSnapshot.weakenPrefix] using hInvEnd
          · intro i hi hComm j hj accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt
            have hi' : i < ((initTx :: pref) ++ [tx]).length := hi
            change ((initTx :: pref) ++ [tx])[i].1.committed = true at hComm
            change j < ((initTx :: pref) ++ [tx])[i].1.instructions.length at hj
            change ((initTx :: pref) ++ [tx])[i].1.instructions[j].RootSuccess at hSucc
            change EntryOwner8 accounts ((initTx :: pref) ++ [tx])[i].1.instructions[j].pre at hEO
            change AspisContracts.EntryData cellBytes accounts ((initTx :: pref) ++ [tx])[i].1.instructions[j] at hED
            by_cases hLt : i < (initTx :: pref).length
            · simp only [List.getElem_append_left hLt] at hComm hj hSucc hEO hED
              obtain ⟨sn, hOrd, hR, hS⟩ :=
                hPrefTerm i hLt hComm j hj accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt
              exact ⟨sn.weakenPrefix, hOrd, hR, hS⟩
            · have hEqI : i = (initTx :: pref).length := by
                simp only [List.length_append, List.length_singleton] at hi'; omega
              subst hEqI
              simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hComm
              exact False.elim (Bool.noConfusion (hFailed.symm.trans hComm))
        | committed hCommitted hPreprocess hThread hRoots =>
          have hInvEntry := preprocess_preserves_tree_inv pool system master masterBytes hPoolNeSys0
            laneKeys lMid _ _ tx.1 hPreprocess (hTxBefore ▸ hInvMid)
          obtain ⟨lAfter, addedEvs, addedSnaps, hAddedEvs, hAddedSnaps, hInvAfter, hTxTerm⟩ :=
            thread21_leaf_provenance_invariant pool token system master masterBytes hMasterBytes
              eqRow bytesRow boxFromVec clone metas createExecute createBoundary
              createMeta allocateMeta assignMeta transferMeta invoke verifierBoundary
              cellBytes carried cellLamports lamportsCarried builders
              systemId tokenId hPoolNeSys hPoolNeTok u s v w lamportPost ownerRow zeroAssign
              unsignedFrame signedFrame createFrame verifierFrame writeData writeFrame lamportBoundary
              laneKeys tx.1.instructions tx.1.entry tx.1.after hThread
              hRoots lMid
              (evPref.map LeafEventProvenance.ev) (snPref.map LeafProvenanceSnapshot.snap) hInvEntry
          let txIdxNow := (initTx :: pref).length
          let newEvProvs : List (LeafEventProvenance pool master masterBytes ((initTx :: pref) ++ [tx])) :=
            addedEvs.attach.map (fun ⟨p, hp⟩ =>
              let hlt := (hAddedEvs p hp).1
              { txIdx := txIdxNow, rootIdx := p.1
                txLt := by simp [txIdxNow]
                txCommitted := by simp [txIdxNow, hCommitted]
                rootLt := by simpa [txIdxNow] using hlt
                ev := p.2
                hFromRoot := by simpa [txIdxNow] using (hAddedEvs p hp).2 })
          let newSnProvs : List (LeafProvenanceSnapshot pool master masterBytes ((initTx :: pref) ++ [tx])) :=
            addedSnaps.attach.map (fun ⟨q, hq⟩ =>
              let hqSpec := hAddedSnaps q hq
              { txIdx := txIdxNow, rootIdx := q.1
                txLt := by simp [txIdxNow]
                txCommitted := by simp [txIdxNow, hCommitted]
                rootLt := by simpa [txIdxNow] using hqSpec.1
                snap := q.2
                hLeavesProvenance := fun lane leaf hMem => by
                  rcases hqSpec.2 lane leaf hMem with ⟨ev, hev, h1, h2⟩ | ⟨p, hp, hpLt, h1, h2⟩
                  · obtain ⟨evP, _, rfl⟩ := List.mem_map.mp hev
                    exact ⟨evP.weakenPrefix, Or.inl evP.txLt, h1, h2⟩
                  · exact ⟨{ txIdx := txIdxNow, rootIdx := p.1
                             txLt := by simp [txIdxNow]
                             txCommitted := by simp [txIdxNow, hCommitted]
                             rootLt := by simpa [txIdxNow] using (hAddedEvs p hp).1
                             ev := p.2
                             hFromRoot := by simpa [txIdxNow] using (hAddedEvs p hp).2 },
                      Or.inr ⟨rfl, hpLt⟩, h1, h2⟩ })
          refine ⟨lAfter, newEvProvs ++ evPref.map LeafEventProvenance.weakenPrefix,
            newSnProvs ++ snPref.map LeafProvenanceSnapshot.weakenPrefix, ?_, ?_⟩
          · have hEM : (newEvProvs ++ evPref.map LeafEventProvenance.weakenPrefix).map LeafEventProvenance.ev =
                addedEvs.map Prod.snd ++ evPref.map LeafEventProvenance.ev := by
              simp only [List.map_append, newEvProvs, List.map_map, Function.comp_def, LeafEventProvenance.weakenPrefix]
              congr 1
              have : ∀ l : List (Nat × InsertedLeafEvent), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
                intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
              exact this addedEvs
            have hSM : (newSnProvs ++ snPref.map LeafProvenanceSnapshot.weakenPrefix).map LeafProvenanceSnapshot.snap =
                addedSnaps.map Prod.snd ++ snPref.map LeafProvenanceSnapshot.snap := by
              simp only [List.map_append, newSnProvs, List.map_map, Function.comp_def, LeafProvenanceSnapshot.weakenPrefix]
              congr 1
              have : ∀ l : List (Nat × RecordedForestSnapshot pool master), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
                intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
              exact this addedSnaps
            change PoolTreeStateInv pool master masterBytes laneKeys lAfter
              ((newEvProvs ++ evPref.map LeafEventProvenance.weakenPrefix).map LeafEventProvenance.ev)
              ((newSnProvs ++ snPref.map LeafProvenanceSnapshot.weakenPrefix).map LeafProvenanceSnapshot.snap) endSt
            rw [hEM, hSM, ← hTxAfter]
            exact hInvAfter
          · intro i hi hComm j hj accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt
            have hi' : i < ((initTx :: pref) ++ [tx]).length := hi
            change ((initTx :: pref) ++ [tx])[i].1.committed = true at hComm
            change j < ((initTx :: pref) ++ [tx])[i].1.instructions.length at hj
            change ((initTx :: pref) ++ [tx])[i].1.instructions[j].RootSuccess at hSucc
            change EntryOwner8 accounts ((initTx :: pref) ++ [tx])[i].1.instructions[j].pre at hEO
            change AspisContracts.EntryData cellBytes accounts ((initTx :: pref) ++ [tx])[i].1.instructions[j] at hED
            by_cases hLt : i < (initTx :: pref).length
            · simp only [List.getElem_append_left hLt] at hComm hj hSucc hEO hED
              obtain ⟨sn, hOrd, hR, hS⟩ :=
                hPrefTerm i hLt hComm j hj accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt
              exact ⟨sn.weakenPrefix, hOrd, hR, hS⟩
            · have hEqI : i = txIdxNow := by
                simp only [txIdxNow, List.length_append, List.length_singleton] at hi' ⊢; omega
              subst hEqI
              simp only [txIdxNow, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hj hSucc hEO hED
              rcases hTxTerm j hj accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt with
                ⟨sn, hSnMem, hR, hS⟩ | ⟨q, hq, hqLt, hR, hS⟩
              · obtain ⟨snP, _, rfl⟩ := List.mem_map.mp hSnMem
                exact ⟨snP.weakenPrefix, Or.inl snP.txLt, hR, hS⟩
              · have hqSpec := hAddedSnaps q hq
                refine ⟨{ txIdx := txIdxNow, rootIdx := q.1
                          txLt := by simp [txIdxNow]
                          txCommitted := by simp [txIdxNow, hCommitted]
                          rootLt := by simpa [txIdxNow] using hqSpec.1
                          snap := q.2
                          hLeavesProvenance := fun lane leaf hMem => by
                            rcases hqSpec.2 lane leaf hMem with ⟨ev, hev, h1, h2⟩ | ⟨p, hp, hpLt, h1, h2⟩
                            · obtain ⟨evP, _, rfl⟩ := List.mem_map.mp hev
                              exact ⟨evP.weakenPrefix, Or.inl evP.txLt, h1, h2⟩
                            · exact ⟨{ txIdx := txIdxNow, rootIdx := p.1
                                       txLt := by simp [txIdxNow]
                                       txCommitted := by simp [txIdxNow, hCommitted]
                                       rootLt := by simpa [txIdxNow] using (hAddedEvs p hp).1
                                       ev := p.2
                                       hFromRoot := by simpa [txIdxNow] using (hAddedEvs p hp).2 },
                                Or.inr ⟨rfl, hpLt⟩, h1, h2⟩ },
                  Or.inr ⟨rfl, hqLt⟩, hR, hS⟩
    -- Step 3: Instantiate `hInd` and attach the deterministic CR multiset-binding + depth-24 path corollaries!
    obtain ⟨_, _, _, _, hGoal⟩ := hInd rest after hRestSeq hRestClass
    intro i hi hComm j hj accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt
    obtain ⟨snap, hOrd, hRoot, hSeqEq⟩ := hGoal i hi hComm j hj accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt
    refine ⟨snap, hOrd, hRoot, hSeqEq, ?_, ?_⟩
    · -- Deterministic CR multiset-binding dichotomy (`E2EMerkleForestModel.forest_root_determines_leaves_or_collision`)
      intro altLeaves hAltRoot
      have hEqForest : forestGlobalRoot poolCompress poolEmptyLeaf altLeaves =
          forestGlobalRoot poolCompress poolEmptyLeaf snap.snap.laneLeaves := by
        rw [hAltRoot, ← hRoot, snap.snap.hGlobal]
      rcases forest_root_determines_leaves_or_collision poolCompress poolEmptyLeaf altLeaves snap.snap.laneLeaves hEqForest with
        ⟨_, hMultisetEq⟩ | hColl
      · exact Or.inl hMultisetEq
      · exact Or.inr hColl
    · -- Depth-24 note inclusion path corollary (`E2EMerkleForestModel.merkle_path_24_in_forest_or_collision`)
      intro note path hPathRoot
      have hZ0 : chain3 0 = zeroDigest := by
        rw [chain_at_00_3]
        apply Aeneas.Std.Array.ext
        unfold chain_00 zeroDigest aspis_core.field.M31.ZERO
        decide
      have hEmptyEq : poolEmptyLeaf = poolCompress zeroDigest zeroDigest := by
        unfold poolEmptyLeaf
        rw [← hZ0]
        exact (poolCompress_eq_of_ok (checked_chain_nat3 0 (by omega))).symm
      have hPathForest : merklePathFold poolCompress note 24 path =
          forestGlobalRoot poolCompress (poolCompress zeroDigest zeroDigest) snap.snap.laneLeaves := by
        rw [hPathRoot, ← hRoot, snap.snap.hGlobal, hEmptyEq]
      simpa only [← hEmptyEq] using
        merkle_path_24_in_forest_or_collision poolCompress zeroDigest snap.snap.laneLeaves note path hPathForest

/-- **HEADLINE 3 (`checkpoint_tree_sequence_invariant_with_p2cr`) — Computational Multiset-Binding Bound under Adopted Poseidon2 Collision Resistance (9 Dec 2026)**:
In any probability-mass experiment `(Ω, prob)` with query budget `Q_P` Poseidon2 compression evaluations
satisfying the **adopted** computational Poseidon2 collision-resistance assumption
`Poseidon2CRBound prob poolCompress Q_P poseidon2BirthdayBound collFound`:
whenever an adversary produces a committed sequence `initTx ω :: rest ω` (satisfying Headline 2), an
accepted terminal anchor root `terminalAnchorRoot (inputs ω).request` at `(i ω, j ω)`, AND an alternative
8-lane leaf forest `altLeaves ω` matching that anchor root whose non-empty leaf multiset differs from the
real on-chain checkpoint snapshot `snap.snap.laneLeaves` (whose leaves all came from earlier committed
deposits and terminal outputs in `initTx ω :: rest ω`), the event probability satisfies:
1. `prob BadMultisetEvent ≤ poseidon2BirthdayBound Q_P` (`= Q_P^2 / (2 * (2^31 - 1)^8)`)
2. `prob BadMultisetEvent ≤ (Q_P : ℚ)^2 / 2^248`
3. When `Q_P ≤ 2^100`, `prob BadMultisetEvent ≤ (Q_P : ℚ) / 2^148`! -/
theorem checkpoint_tree_sequence_invariant_with_p2cr
    {Ω : Type}
    (prob : (Ω → Prop) → ℚ) (Q_P : Nat)
    (collFound : Ω → Prop)
    (hCR : Poseidon2CRBound prob poolCompress Q_P poseidon2BirthdayBound collFound)
    (BadMultisetEvent : Ω → Prop)
    (hBadImpliesColl : ∀ ω, BadMultisetEvent ω →
      ∃ (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
        (ts : List ObservedTransaction13)
        (snap : LeafProvenanceSnapshot pool master masterBytes ts)
        (altLeaves : Fin 8 → List Digest12),
        forestGlobalRoot poolCompress poolEmptyLeaf altLeaves = snap.snap.globalRoot ∧
        forestNonEmptyLeafMultiset poolEmptyLeaf altLeaves ≠
          forestNonEmptyLeafMultiset poolEmptyLeaf snap.snap.laneLeaves ∧
        collFound ω) :
    prob BadMultisetEvent ≤ poseidon2BirthdayBound Q_P ∧
    prob BadMultisetEvent ≤ ((Q_P : ℚ) ^ 2) / (2 : ℚ) ^ 248 ∧
    (Q_P ≤ 2 ^ 100 → prob BadMultisetEvent ≤ (Q_P : ℚ) / (2 : ℚ) ^ 148) := by
  have hSub : ∀ ω, BadMultisetEvent ω → collFound ω := by
    intro ω hBad
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hC⟩ := hBadImpliesColl ω hBad
    exact hC
  have hBound1 : prob BadMultisetEvent ≤ poseidon2BirthdayBound Q_P :=
    le_trans (hCR.1 BadMultisetEvent collFound hSub) hCR.2.2
  exact ⟨hBound1,
    le_trans hBound1 (poseidon2BirthdayBound_le_pow248 Q_P),
    fun hQ => le_trans hBound1 (poseidon2BirthdayBound_le_linear_148 Q_P hQ)⟩

#print axioms initialize_establishes_tree_inv
#print axioms initialize_later_preserves_tree_inv
#print axioms deposit_preserves_tree_inv
#print axioms deposit_preserves_tree_inv_with_lane_step
#print axioms checkpoint_preserves_tree_inv
#print axioms terminal_preserves_tree_inv
#print axioms terminal_preserves_tree_inv_with_lane_step
#print axioms nonPool_preserves_tree_inv
#print axioms preprocess_preserves_tree_inv
#print axioms failed_preserves_tree_inv
#print axioms thread21_leaf_provenance_invariant
#print axioms thread21_leaf_provenance_invariant_with_lane_prefix
#print axioms checkpoint_tree_sequence_invariant
#print axioms checkpoint_tree_sequence_invariant_with_p2cr

end AspisE2E.LeafProvenance
end
