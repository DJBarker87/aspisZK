import E2ECheckpointRootInvariant
import AspisPoolHashLaneDecode3
import AspisPoolHashMasterDecode3
import AspisPoolHashAppendCoherent3
import AspisPoolHashAuthenticatedWriteStep4
import AspisPoolHashInvariantFrontier4

/-!
# E2ELeafProvenanceInvariant — M-F1-6 Part (2) + Combined Headlines 2 & 3

Proves Part (2) and the combined theorem of `docs/end-to-end/E2E-SCOPE.md` row **M-F1-6
(`checkpoint_tree_sequence_invariant`)** on the real `AspisX2` state layout (`SELECTION-PIN-NEXT.tsv`),
extending `E2ECheckpointRootInvariant.lean` (Part 1 — ROOTS) with full commitment-tree leaf
provenance and Poseidon2 collision-resistance multiset binding:

1. **Exact `AspisX2` tree & codec bridges (100% symbolic, zero kernel Poseidon2 evaluation)**:
   - `genesis_lane_state_incrTreeValid`: `AS8I` (`initialize`, SPL and native) initializes all 8
     lanes to empty trees (`IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree lane.tree) []`).
   - `append_one_to_validated_eq_depositAppendTree`: `AS8D` (`deposit`, SPL and native)
     `IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots` equals
     `E2EMerkleForestModel.depositAppendTree poolCompress poolEmptyLeaf` and preserves
     `IncrTreeValid` with `laneLeaves l ++ [depositPairLeaf]`.
   - `encode_lane_from_authenticated_eq_laneBytes3` + `next_pair_forest_lane_v1_extract`:
     `ASQ8` (`terminal`, PrivateTransfer and Withdrawal, SPL and native) writes the exact
     `laneBytes3` encoding of `nextLane`, which decodes via `lane_decode3` to `nextLane` with
     `IncrTreeValid` for `laneLeaves l ++ [terminalOutputPairDigest req]` under the per-terminal-root
     `TerminalAppendVerified` (`SpendRelation.AppendBinding` + `AppendSemantics.NonCarryShape`,
     supplied by M-F1-2 `E2EVerifierSoundness`).
   - `checkpoint_preserves_tree_inv`: `AS8C` (`checkpoint`) hashes the 8 live lane roots via
     `pool_v1_pair_forest_global_root_v1` = `forestGlobalRoot poolCompress poolEmptyLeaf laneLeaves`
     and records a snapshot whose leaves all came from earlier deposits/terminals.
   - **Cross-pool / lane-set isolation without any PDA-uniqueness axiom**: once `initTx` creates
     `master` (384 B `ASM8`) and `laneKeys 0..7` (768 B `ASL8`), `master` and `laneKeys 0..7` are
     permanently `PoolNonzeroAccount`, so no subsequent `AS8I` can overwrite them (`plan_fresh_program_pda`
     rejects nonzero Pool accounts) or create another `ASL8` with `lane.master = masterBytes`
     (via adopted `SdkTypeModels.poolPubkeyBytes`).

2. **Headlines**:
   - **HEADLINE 2 (`checkpoint_tree_sequence_invariant`)**: deterministic combined Part (1) +
     Part (2) over `Transactions13 (initTx :: rest)` + CR dichotomy (`forest_root_determines_leaves_or_collision`)
     + depth-24 Merkle inclusion path corollary (`merkle_path_24_in_forest_or_collision`).
   - **HEADLINE 3 (`checkpoint_tree_sequence_invariant_with_p2cr`)**: computational multiset-binding
     bound under adopted query-bounded **Poseidon2 Collision Resistance** (`Poseidon2CRBound`,
     adopted 9 Dec 2026) with explicit numeric birthday term
     `poseidon2BirthdayBound Q_P = Q_P^2 / (2 * (2^31 - 1)^8) ≤ Q_P^2 / 2^248`
     (and `≤ Q_P / 2^148` for `Q_P ≤ 2^100`).

Zero `sorry`, zero `native_decide`, zero `maxHeartbeats` raises, zero new axioms,
NO single-snapshot all-states quantifier anywhere.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.LeafTreeCore

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

abbrev EmptyTable : EmptyRoots12 := constructedEmpty3 chain3

/-! ## 1. Small Helper Lemmas for `Trace`, `Try.branch`, `Result`, and `Usize`/`U8`/`U64` -/

theorem trace_lift_inv {R A B : Type} (m : Result A) (f : A → Trace R B)
    (l : List (Entry R)) (res : B × List (Entry R))
    (h : (do let a ← liftM m; f a) l = .ok res) :
    ∃ a, m = .ok a ∧ f a l = .ok res := by
  obtain ⟨⟨a, l'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a0, ha0, heq⟩ := bind_ok_inv _ _ _ hm
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨a0, ha0, hf⟩

theorem trace_bind_inv {R A B : Type} (m : Trace R A) (f : A → Trace R B)
    (l : List (Entry R)) (res : B × List (Entry R))
    (h : (do let a ← m; f a) l = .ok res) :
    ∃ a l', m l = .ok (a, l') ∧ f a l' = .ok res := by
  obtain ⟨⟨a, l'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  exact ⟨a, l', hm, hf⟩

theorem trace_emit_inv {R A B : Type} (x : Result A) (record : A → Entry R)
    (f : A → Trace R B) (l : List (Entry R)) (res : B × List (Entry R))
    (h : (do let a ← emit x record; f a) l = .ok res) :
    ∃ a, x = .ok a ∧ f a (l ++ [record a]) = .ok res := by
  obtain ⟨⟨a, l'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  unfold emit at hm
  obtain ⟨a0, ha0, heq⟩ := bind_ok_inv _ _ _ hm
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨a0, ha0, hf⟩

theorem trace_emit_end {R A : Type} (x : Result A) (record : A → Entry R)
    (l l' : List (Entry R)) (y : A)
    (h : emit x record l = .ok (y, l')) :
    x = .ok y ∧ l' = l ++ [record y] := by
  unfold emit at h
  obtain ⟨a0, ha0, heq⟩ := bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨ha0, rfl⟩

theorem trace_pure_ok_inv {R A : Type} (x : A) (l l' : List (Entry R)) (y : A)
    (h : (liftM (Result.ok x) : Trace R A) l = .ok (y, l')) :
    x = y ∧ l = l' := by
  obtain ⟨a, ha, heq⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective ha
  exact Prod.mk.inj (Result.ok_injective heq)

theorem try_branch_continue_inv {T E : Type} (r : core.result.Result T E)
    (v : T) (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) :
    r = .Ok v := by
  cases r with
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq,
      core.ops.control_flow.ControlFlow.Continue.injEq] at h
    subst h; rfl
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at h

theorem from_residual_not_ok {T E1 E2 : Type}
    (inst : core.convert.From E2 E1) (res : core.result.Result Never E1) (v : T)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst res = .ok (.Ok v)) :
    False := by
  cases res with
  | Ok x => cases x
  | Err _ =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    dsimp only at h
    obtain ⟨_, _, h2⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h2

theorem map_err_ok_inv {T E1 E2 F : Type} (inst : core.ops.function.FnOnce F E1 E2)
    (r : core.result.Result T E1) (f : F) (v : T)
    (h : core.result.Result.map_err inst r f = .ok (.Ok v)) :
    r = .Ok v := by
  cases r with
  | Ok w =>
    simp only [core.result.Result.map_err, Result.ok.injEq, core.result.Result.Ok.injEq] at h
    subst h; rfl
  | Err _ =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, h2⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h2

theorem lane_bytes_const_768 :
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok 768#usize := by
  exact AspisRefine.BorrowFix12.lane_size12

theorem decode_master_byte2_77
    (bytes : Slice U8)
    (m : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 bytes = .ok (.Ok m)) :
    bytes.val[2]? = some 77#u8 := by
  have hLen := decode_master_len_384 bytes m h
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 at h
  dsimp only at h
  have hLenEq : (Slice.len bytes !=
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES) = false := by
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simpa [Slice.len,
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES] using hLen
  rw [hLenEq] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨s, hs, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true => simp at h
  | false =>
    have hTake := slice_eq_magic_take4 bytes s s1
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC hs hs1 hb
    have hAt2 : (bytes.val.take 4)[2]? = some 77#u8 := by
      rw [hTake]
      simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC]
    simpa [List.getElem?_take] using hAt2

theorem decode_lane_byte2_76
    (bytes : Slice U8) (empty : EmptyRoots12) (lane : Lane12)
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 bytes empty = .ok (.Ok lane)) :
    bytes.val[2]? = some 76#u8 := by
  have hLen := decode_lane_len_768 bytes empty lane h
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 at h
  dsimp only at h
  obtain ⟨iLen, hiLen, h⟩ := bind_ok_inv _ _ _ h
  have hiLen768 : iLen = 768#usize := Result.ok_injective (hiLen.symm.trans lane_bytes_const_768)
  subst hiLen768
  have hLenEq : (Slice.len bytes != 768#usize) = false := by
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hLen
  rw [hLenEq] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨s, hs, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true => simp at h
  | false =>
    have hTake := slice_eq_magic_take4 bytes s s1
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC hs hs1 hb
    have hAt2 : (bytes.val.take 4)[2]? = some 76#u8 := by
      rw [hTake]
      simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC]
    simpa [List.getElem?_take] using hAt2

theorem decode_lane_field_bounds
    (bytes : Slice U8) (empty : EmptyRoots12) (lane : Lane12)
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 bytes empty = .ok (.Ok lane)) :
    lane.lane_id.val < 8 ∧ lane.master.val ≠ List.replicate 32 (0#u8) ∧
    lane.tree.next_leaf_index.val ≤ 2 ^ 20 := by
  have hLen := decode_lane_len_768 bytes empty lane h
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 at h
  dsimp only at h
  obtain ⟨iLen, hiLen, h⟩ := bind_ok_inv _ _ _ h
  have hiLen768 : iLen = 768#usize := Result.ok_injective (hiLen.symm.trans lane_bytes_const_768)
  subst hiLen768
  have hLenEq : (Slice.len bytes != 768#usize) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simpa [Slice.len] using hLen
  rw [hLenEq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨s, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨v4, _, h⟩ := bind_ok_inv _ _ _ h
    split at h; · simp at h
    obtain ⟨lid, _, h⟩ := bind_ok_inv _ _ _ h
    simp only [lift, bind_ok] at h
    split at h
    · simp at h
    · rename_i hLidLt
      obtain ⟨lc, _, h⟩ := bind_ok_inv _ _ _ h
      split at h; · simp at h
      obtain ⟨td, _, h⟩ := bind_ok_inv _ _ _ h
      split at h; · simp at h
      obtain ⟨fmt, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨fb, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨fs, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨bf, _, h⟩ := bind_ok_inv _ _ _ h
      cases bf with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨ms, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨ma, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨mb, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨bz, hbz, h⟩ := bind_ok_inv _ _ _ h
        cases bz with
        | true => simp at h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨rs, _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨br, _, h⟩ := bind_ok_inv _ _ _ h
          cases br with
          | true => simp at h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨ts, _, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨rt, _, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨cft, hcft, h⟩ := bind_ok_inv _ _ _ h
            cases cft with
            | Break res => exact False.elim (from_residual_not_ok _ _ _ h)
            | Continue tr =>
              obtain ⟨cap, hcap, h⟩ := bind_ok_inv _ _ _ h
              have hcapEq : cap = 1048576#u64 := Result.ok_injective (hcap.symm.trans pair_capacity_value3)
              subst hcapEq
              split at h
              · simp at h
              · rename_i hIdxLe
                obtain ⟨bmp, _, h⟩ := bind_ok_inv _ _ _ h
                have he := core.result.Result.Ok.inj (Result.ok_injective h)
                subst he
                refine ⟨?_, ?_, ?_⟩
                · unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT at hLidLt
                  have hCast : (core.convert.num.FromUsizeU8.from lid).val = lid.val := by
                    simp [core.convert.num.FromUsizeU8.from_val_eq]
                  simp only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq, hCast] at hLidLt
                  dsimp only; omega
                · intro hZero
                  have hEqArr : mb = Array.repeat 32#usize 0#u8 := by
                    apply Aeneas.Std.Array.ext
                    simpa [Array.repeat] using hZero
                  rw [hEqArr] at hbz
                  have hTrue := AspisRefine.PoolHash3.byte_array_eq3 (Array.repeat 32#usize 0#u8) (Array.repeat 32#usize 0#u8)
                  simp at hTrue
                  rw [hTrue] at hbz
                  simp at hbz
                · simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq] at hIdxLe
                  dsimp only; omega

/-! ## 2. Exact `AspisX2` Tree Conversion, Canonicality, and Deposit Append Equivalence -/

/-- Convert an `AspisX2` `IncrementalMerkleTreeV1` (`Tree12`) to the algebraic `IncrTree Digest12 20`. -/
def toIncrTree (t : Tree12) : IncrTree Digest12 20 where
  nextIdx := t.next_leaf_index.val
  root := t.root
  frontier := frontierAt t.frontier

theorem canonical_poolEmptyLeaf : CanonicalWords11 poolEmptyLeaf := by
  simpa [poolEmptyLeaf] using chain_canonical3 1

theorem canonical_emptyNode (k : Nat) :
    CanonicalWords11 (emptyNode poolCompress poolEmptyLeaf k) := by
  induction k with
  | zero => exact canonical_poolEmptyLeaf
  | succ k ih => exact (poolCompress_spec _ _ ih ih).2

theorem canonical_subtreeAt (h start : Nat) (leaves : List Digest12)
    (hLeaves : ∀ x ∈ leaves, CanonicalWords11 x) :
    CanonicalWords11 (subtreeAt poolCompress poolEmptyLeaf h start leaves) := by
  induction h generalizing start with
  | zero =>
    unfold subtreeAt
    rw [List.getD_eq_getElem?_getD]
    cases hget : leaves[start]? with
    | none => simpa using canonical_poolEmptyLeaf
    | some x => simpa using hLeaves x (List.mem_of_getElem? hget)
  | succ h ih =>
    unfold subtreeAt
    exact (poolCompress_spec _ _ (ih start) (ih (start + 2 ^ h))).2

theorem canonical_of_incrTreeValid (t : Tree12) (leaves : List Digest12)
    (hValid : IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree t) leaves)
    (hLeaves : ∀ x ∈ leaves, CanonicalWords11 x) :
    CanonicalWords11 t.root ∧ CanonicalNodes12 t.frontier := by
  rcases hValid with ⟨_, _, hRoot, hFront⟩
  refine ⟨?_, ?_⟩
  · change CanonicalWords11 (toIncrTree t).root
    rw [hRoot]
    exact canonical_subtreeAt 20 0 leaves hLeaves
  · intro node hMem
    obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp hMem
    have hj20 : j < 20 := by simpa using hjLt
    have hf := hFront ⟨j, hj20⟩
    change t.frontier.val[j]'hjLt = _ at hf
    rw [hf]
    split
    · exact canonical_subtreeAt j _ leaves hLeaves
    · exact canonical_emptyNode j

theorem frontierShape12_of_incrTreeValid (t : Tree12) (leaves : List Digest12)
    (hValid : IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree t) leaves) :
    FrontierShape12 t.next_leaf_index t.frontier EmptyTable := by
  obtain ⟨empty, hEmptyOk, _, hEmptyAt⟩ := emptyNode_pool_eq_emptyAt3
  have hSame : empty = EmptyTable := Result.ok_injective (hEmptyOk.symm.trans pair_table_image3)
  subst hSame
  rcases hValid with ⟨_, _, _, hFront⟩
  intro j hZero
  have hj20 : j.val < 20 := j.isLt
  have hBit : bitAt (toIncrTree t).nextIdx j.val = false := by
    rw [bitAt_eq_mod, decide_eq_false_iff_not]
    change (t.next_leaf_index.val / 2 ^ j.val) % 2 ≠ 1
    omega
  have hf := hFront j
  simp only [hBit, Bool.false_eq_true, ↓reduceIte] at hf
  change frontierAt t.frontier j = emptyNode poolCompress poolEmptyLeaf j.val at hf
  have h1 : t.frontier.val[j.val]? = some (frontierAt t.frontier j) := by
    simp [frontierAt, hj20]
  have h2 : EmptyTable.val[j.val]? = some (emptyAt3 EmptyTable j.val) := by
    simp [emptyAt3, show j.val < 21 by omega]
  rw [h1, h2, hf, hEmptyAt j.val (by omega)]

/-- Helper: bit test `(n >>> cast(l)) &&& 1` equals `1#u64` iff `bitAt n.val l.val = true`. -/
private theorem u64_shr_and_one_eq_bitAt (n : U64) (l : Usize) (hl : l.val < 20) :
    ((Std.U64.wrapping_shr n (UScalar.cast .U32 l) &&& 1#u64) = 1#u64 ↔ bitAt n.val l.val = true) ∧
    ((Std.U64.wrapping_shr n (UScalar.cast .U32 l) &&& 1#u64) = 0#u64 ↔ bitAt n.val l.val = false) := by
  have hMod : (Std.U64.wrapping_shr n (UScalar.cast .U32 l) &&& 1#u64).val = bitNat3 n.val l.val := by
    have h1 := AspisRefine.PoolHash3.tree_bit3 n l hl
    simpa [bitNat3] using h1
  have hLt2 : bitNat3 n.val l.val < 2 := Nat.mod_lt _ (by decide)
  constructor
  · constructor
    · intro hEq
      have hv : bitNat3 n.val l.val = 1 := by
        rw [← hMod, hEq]; rfl
      rw [bitAt_eq_mod, decide_eq_true_eq]
      exact hv
    · intro hBt
      rw [bitAt_eq_mod, decide_eq_true_eq] at hBt
      apply UScalar.eq_of_val_eq
      rw [hMod]
      exact hBt
  · constructor
    · intro hEq
      have hv : bitNat3 n.val l.val = 0 := by
        rw [← hMod, hEq]; rfl
      rw [bitAt_eq_mod, decide_eq_false_iff_not]
      change bitNat3 n.val l.val ≠ 1
      omega
    · intro hBf
      rw [bitAt_eq_mod, decide_eq_false_iff_not] at hBf
      change bitNat3 n.val l.val ≠ 1 at hBf
      apply UScalar.eq_of_val_eq
      rw [hMod]
      change bitNat3 n.val l.val = 0
      omega

/-- Exact equivalence between `AspisX2`'s `append_one_core_v1_loop` and
`E2EMerkleForestModel.depositCarryLoop` on `EmptyTable`. -/
theorem append_one_core_v1_loop_eq_depositCarryLoop
    (n : U64) (f : Frontier12) (c : Digest12) (l : Usize) (hl : l.val ≤ 20)
    (outF : Frontier12) (outC : Digest12) (outL : Usize)
    (hLoop : aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop
      n EmptyTable f c l = .ok (outF, outC, outL)) :
    (frontierAt outF, outC, outL.val) =
      depositCarryLoop poolCompress poolEmptyLeaf n.val (frontierAt f) c l.val := by
  obtain ⟨empty, hEmptyOk, _, hEmptyAt⟩ := emptyNode_pool_eq_emptyAt3
  have hSame : empty = EmptyTable := Result.ok_injective (hEmptyOk.symm.trans pair_table_image3)
  subst hSame
  unfold aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop at hLoop
  rw [loop.eq_1] at hLoop
  obtain ⟨cfStep, hBody, hCont⟩ := bind_ok_inv _ _ _ hLoop
  unfold aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH at hBody
  by_cases hlt : l.val < 20
  · have hltU : l < 20#usize := by scalar_tac
    simp only [hltU, ↓reduceIte, lift, bind_ok] at hBody
    have hBitIff := (u64_shr_and_one_eq_bitAt n l hlt).1
    by_cases hBit : bitAt n.val l.val = true
    · have hOne : (Std.U64.wrapping_shr n (UScalar.cast .U32 l) &&& 1#u64) = 1#u64 := hBitIff.mpr hBit
      simp only [hOne, ↓reduceIte] at hBody
      have hReadF : Array.index_usize f l = .ok (frontierAt f ⟨l.val, hlt⟩) := by
        simp [Array.index_usize, frontierAt, hlt]
      rw [hReadF, bind_ok] at hBody
      obtain ⟨c1, hc1, hBody⟩ := bind_ok_inv _ _ _ hBody
      have hc1Eq : c1 = poolCompress (frontierAt f ⟨l.val, hlt⟩) c := (poolCompress_eq_of_ok hc1).symm
      subst hc1Eq
      have hReadE : Array.index_usize EmptyTable l = .ok (emptyAt3 EmptyTable l.val) :=
        AspisRefine.PoolHash3.empty_read_level3 EmptyTable l (by omega)
      rw [hReadE, bind_ok] at hBody
      have hUpd : Array.update f l (emptyAt3 EmptyTable l.val) = .ok (Aeneas.Std.Array.set f l (emptyAt3 EmptyTable l.val)) := by
        obtain ⟨_, hu, rfl⟩ := spec_result (Array.update_spec f l (emptyAt3 EmptyTable l.val) (by scalar_tac))
        exact hu
      rw [hUpd, bind_ok] at hBody
      have hStepEq := Result.ok_injective hBody
      subst hStepEq
      have hNextVal : (Std.Usize.wrapping_add l 1#usize).val = l.val + 1 := carry_next_val3 l hlt
      have ih := append_one_core_v1_loop_eq_depositCarryLoop n
        (Aeneas.Std.Array.set f l (emptyAt3 EmptyTable l.val))
        (poolCompress (frontierAt f ⟨l.val, hlt⟩) c)
        (Std.Usize.wrapping_add l 1#usize) (by omega) outF outC outL hCont
      rw [ih, hNextVal]
      conv_rhs => unfold depositCarryLoop
      rw [dif_pos hlt, if_pos hBit]
      have hFSet : frontierAt (Aeneas.Std.Array.set f l (emptyAt3 EmptyTable l.val)) =
          (fun j : Fin 20 => if j.val = l.val then emptyNode poolCompress poolEmptyLeaf l.val else frontierAt f j) := by
        funext j
        unfold frontierAt
        by_cases he : j.val = l.val
        · rw [if_pos he]
          have hset : (Aeneas.Std.Array.set f l (emptyAt3 EmptyTable l.val)).val[j.val]'(by rw [Array.length_eq]; exact j.isLt) =
              emptyAt3 EmptyTable l.val := by
            have := Array.getElem!_Nat_set_eq f l j.val (emptyAt3 EmptyTable l.val) ⟨he.symm, by simp [Array.length]⟩
            simpa [Array.getElem!_Nat_eq, getElem!_pos, j.isLt] using this
          rw [hset, hEmptyAt l.val (by omega)]
        · rw [if_neg he]
          have hset : (Aeneas.Std.Array.set f l (emptyAt3 EmptyTable l.val)).val[j.val]'(by rw [Array.length_eq]; exact j.isLt) =
              f.val[j.val]'(by rw [Array.length_eq]; exact j.isLt) := by
            have := Array.getElem!_Nat_set_ne f l j.val (emptyAt3 EmptyTable l.val) (Ne.symm he)
            simpa [Array.getElem!_Nat_eq, getElem!_pos, j.isLt] using this
          exact hset
      rw [hFSet]
    · have hNotOne : (Std.U64.wrapping_shr n (UScalar.cast .U32 l) &&& 1#u64) ≠ 1#u64 :=
        fun hEq => hBit (hBitIff.mp hEq)
      simp only [hNotOne, ↓reduceIte] at hBody
      have hStepEq := Result.ok_injective hBody
      subst hStepEq
      have he := Result.ok_injective hCont
      cases he
      conv_rhs => unfold depositCarryLoop
      rw [dif_pos hlt, if_neg hBit]
  · have hNotLtU : ¬ l < 20#usize := by scalar_tac
    simp only [hNotLtU, ↓reduceIte] at hBody
    have hStepEq := Result.ok_injective hBody
    subst hStepEq
    have he := Result.ok_injective hCont
    cases he
    conv_rhs => unfold depositCarryLoop
    rw [dif_neg hlt]
termination_by 20 - l.val
decreasing_by
  have := carry_next_val3 l hlt
  omega

/-- Exact equivalence between `AspisX2`'s `reconstruct_nonfull_root_from_level_loop` and
`E2EMerkleForestModel.depositReconstructLoop` on `EmptyTable`. -/
theorem reconstruct_loop_eq_depositReconstructLoop
    (nextIdx : U64) (f : Frontier12) (start : Usize) (hs : start.val ≤ 20)
    (node root : Digest12)
    (hLoop : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
      { start := start, «end» := 20#usize } nextIdx f EmptyTable node = .ok root) :
    root = depositReconstructLoop poolCompress poolEmptyLeaf nextIdx.val (frontierAt f) start.val node := by
  obtain ⟨empty, hEmptyOk, _, hEmptyAt⟩ := emptyNode_pool_eq_emptyAt3
  have hSame : empty = EmptyTable := Result.ok_injective (hEmptyOk.symm.trans pair_table_image3)
  subst hSame
  unfold aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop at hLoop
  rw [loop.eq_1] at hLoop
  obtain ⟨cfStep, hBody, hCont⟩ := bind_ok_inv _ _ _ hLoop
  unfold aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body at hBody
  obtain ⟨⟨opt, iter1⟩, hNext, hBody⟩ := bind_ok_inv _ _ _ hBody
  have hNSpec : core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({ start := start, «end» := 20#usize } : core.ops.range.Range Usize)
      ⦃ fun (o, next) =>
          (if start.val < (20#usize).val then o = some start ∧ next.start.val = start.val + 1
           else o = none ∧ next.start = start) ∧ next.«end» = 20#usize ⦄ :=
    core.iter.range.IteratorRange.next_UScalar_spec (fun _ => rfl) (fun _ _ => rfl) _
  obtain ⟨⟨opt', iter1'⟩, hNextSpecEq, ⟨hNextSpec, hEndEq⟩⟩ := spec_result hNSpec
  have hPairSame : (opt', iter1') = (opt, iter1) := Result.ok_injective (hNextSpecEq.symm.trans hNext)
  cases hPairSame
  by_cases hlt : start.val < 20
  · have hlt' : start.val < (20#usize).val := by simpa using hlt
    rw [if_pos hlt'] at hNextSpec
    rcases hNextSpec with ⟨rfl, hStart1⟩
    have hIter1 : iter1 = { start := Std.Usize.wrapping_add start 1#usize, «end» := 20#usize } := by
      cases iter1 with | mk s e =>
        dsimp only at hStart1 hEndEq
        have hAdd : s = Std.Usize.wrapping_add start 1#usize := by
          apply UScalar.eq_of_val_eq
          rw [hStart1, carry_next_val3 start hlt]
        subst hAdd; subst hEndEq; rfl
    subst hIter1
    simp only [lift, bind_ok] at hBody
    change (if (Std.U64.wrapping_shr nextIdx (UScalar.cast .U32 start) &&& 1#u64) = 0#u64 then _ else _) = _ at hBody
    have hBit0 := (u64_shr_and_one_eq_bitAt nextIdx start hlt).2
    have hNextVal : (Std.Usize.wrapping_add start 1#usize).val = start.val + 1 := carry_next_val3 start hlt
    by_cases hBit : bitAt nextIdx.val start.val = true
    · have hNe0 : (Std.U64.wrapping_shr nextIdx (UScalar.cast .U32 start) &&& 1#u64) ≠ 0#u64 := by
        intro h0
        have := hBit0.mp h0
        rw [hBit] at this; exact Bool.noConfusion this
      rw [if_neg hNe0] at hBody
      have hReadF : Array.index_usize f start = .ok (frontierAt f ⟨start.val, hlt⟩) := by
        simp [Array.index_usize, frontierAt, hlt]
      rw [hReadF, bind_ok] at hBody
      obtain ⟨node1, hPar, hBody⟩ := bind_ok_inv _ _ _ hBody
      have hNode1 : node1 = poolCompress (frontierAt f ⟨start.val, hlt⟩) node := (poolCompress_eq_of_ok hPar).symm
      subst hNode1
      have hStepEq := Result.ok_injective hBody
      subst hStepEq
      have ih := reconstruct_loop_eq_depositReconstructLoop nextIdx f
        (Std.Usize.wrapping_add start 1#usize) (by omega) _ root hCont
      rw [ih, hNextVal]
      conv_rhs => unfold depositReconstructLoop
      rw [dif_pos hlt, if_pos hBit]
    · have hFalse : bitAt nextIdx.val start.val = false := Bool.eq_false_iff.mpr hBit
      have hEq0 : (Std.U64.wrapping_shr nextIdx (UScalar.cast .U32 start) &&& 1#u64) = 0#u64 := hBit0.mpr hFalse
      rw [if_pos hEq0] at hBody
      have hReadE : Array.index_usize EmptyTable start = .ok (emptyAt3 EmptyTable start.val) :=
        AspisRefine.PoolHash3.empty_read_level3 EmptyTable start (by omega)
      rw [hReadE, bind_ok] at hBody
      obtain ⟨node1, hPar, hBody⟩ := bind_ok_inv _ _ _ hBody
      have hNode1 : node1 = poolCompress node (emptyNode poolCompress poolEmptyLeaf start.val) := by
        rw [hEmptyAt start.val (by omega)]
        exact (poolCompress_eq_of_ok hPar).symm
      subst hNode1
      have hStepEq := Result.ok_injective hBody
      subst hStepEq
      have ih := reconstruct_loop_eq_depositReconstructLoop nextIdx f
        (Std.Usize.wrapping_add start 1#usize) (by omega) _ root hCont
      rw [ih, hNextVal]
      conv_rhs => unfold depositReconstructLoop
      rw [dif_pos hlt, if_neg hBit]
  · have hNotLt' : ¬ start.val < (20#usize).val := by simpa using hlt
    rw [if_neg hNotLt'] at hNextSpec
    rcases hNextSpec with ⟨rfl, _⟩
    have hStepEq := Result.ok_injective hBody
    subst hStepEq
    have he := Result.ok_injective hCont
    subst he
    conv_rhs => unfold depositReconstructLoop
    rw [dif_neg hlt]
termination_by 20 - start.val
decreasing_by
  all_goals (have := carry_next_val3 start hlt; omega)

/-- Exact equivalence between `AspisX2`'s `append_one_to_validated_with_empty_roots` on `EmptyTable`
and `E2EMerkleForestModel.depositAppendTree poolCompress poolEmptyLeaf`! -/
theorem append_one_to_validated_eq_depositAppendTree
    (tree next : Tree12) (leaf : Digest12)
    (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1)
    (hCap : tree.next_leaf_index.val < 2 ^ 20)
    (hApp : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
      tree leaf EmptyTable = .ok (.Ok (next, append))) :
    toIncrTree next = depositAppendTree poolCompress poolEmptyLeaf (toIncrTree tree) leaf := by
  obtain ⟨empty, hEmptyOk, _, hEmptyAt⟩ := emptyNode_pool_eq_emptyAt3
  have hSame : empty = EmptyTable := Result.ok_injective (hEmptyOk.symm.trans pair_table_image3)
  subst hSame
  unfold aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
    aspis_statement.pool_v1.incremental_merkle.append_one_core_v1 at hApp
  obtain ⟨cap, hCapOk, hCapVal⟩ := spec_result capacity3
  rw [hCapOk, bind_ok] at hApp
  have hNeCap : tree.next_leaf_index ≠ cap := by scalar_tac
  rw [if_neg hNeCap] at hApp
  obtain ⟨⟨f1, carry, c⟩, hCarry, hApp⟩ := bind_ok_inv _ _ _ hApp
  simp only [lift, bind_ok] at hApp
  have hCarryEq := append_one_core_v1_loop_eq_depositCarryLoop tree.next_leaf_index tree.frontier leaf 0#usize
    (by scalar_tac) f1 carry c hCarry
  have hNextVal : (Std.U64.wrapping_add tree.next_leaf_index 1#u64).val = tree.next_leaf_index.val + 1 := by
    rw [U64.wrapping_add_val_eq, Nat.mod_eq_of_lt]
    · scalar_tac
    · have := tree.next_leaf_index.hBounds; scalar_tac
  have hcLe : c.val ≤ 20 := by
    by_contra hGt
    have hCarryLt : (depositCarryLoop poolCompress poolEmptyLeaf tree.next_leaf_index.val
        (frontierAt tree.frontier) leaf 0).2.2 ≤ 20 := by
      suffices ∀ (k : Nat) (ff : Fin 20 → Digest12) (cc : Digest12), k ≤ 20 →
          (depositCarryLoop poolCompress poolEmptyLeaf tree.next_leaf_index.val ff cc k).2.2 ≤ 20 from
        this 0 (frontierAt tree.frontier) leaf (Nat.zero_le 20)
      intro k
      induction h : 20 - k generalizing k with
      | zero =>
        intro ff cc hk
        unfold depositCarryLoop
        rw [dif_neg (by omega)]
        exact hk
      | succ m ih =>
        intro ff cc hk
        unfold depositCarryLoop
        rw [dif_pos (by omega)]
        split_ifs
        · exact ih (k + 1) (by omega) _ _ (by omega)
        · exact hk
    have hcEq : c.val = (depositCarryLoop poolCompress poolEmptyLeaf tree.next_leaf_index.val
        (frontierAt tree.frontier) leaf 0).2.2 := by
      have := congrArg (fun p => p.2.2) hCarryEq
      exact this
    omega
  unfold depositAppendTree
  dsimp only [toIncrTree]
  simp only [UScalar.ofNatCore_val_eq] at hCarryEq
  rw [← hCarryEq]
  unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH at hApp
  change (if c = 20#usize then _ else _) = _ at hApp
  by_cases hc20 : c = 20#usize
  · rw [if_pos hc20] at hApp
    obtain ⟨loc, _, hApp⟩ := bind_ok_inv _ _ _ hApp
    have he := core.result.Result.Ok.inj (Result.ok_injective hApp)
    have hNextEq : next = { next_leaf_index := Std.U64.wrapping_add tree.next_leaf_index 1#u64, root := carry, frontier := f1 } :=
      congrArg Prod.fst he |>.symm
    subst hNextEq
    have hNotLt : ¬ c.val < 20 := by rw [hc20]; simp
    rw [dif_neg hNotLt]
    simp [toIncrTree, hNextVal]
  · rw [if_neg hc20] at hApp
    have hcLt : c.val < 20 := by
      have hne : c.val ≠ 20 := fun hv => hc20 (UScalar.eq_of_val_eq (by simpa using hv))
      omega
    rw [dif_pos hcLt]
    obtain ⟨f2, hUpd, hApp⟩ := bind_ok_inv _ _ _ hApp
    obtain ⟨_, hUpdSpec, hF2Eq⟩ := spec_result (Array.update_spec f1 c carry (by scalar_tac))
    have hF2Same : f2 = Aeneas.Std.Array.set f1 c carry :=
      Result.ok_injective (hUpd.symm.trans hUpdSpec) |>.trans hF2Eq
    subst hF2Same
    obtain ⟨rRec, hRec, hApp⟩ := bind_ok_inv _ _ _ hApp
    cases rRec with
    | Err _ => simp at hApp
    | Ok root1 =>
      obtain ⟨loc, _, hApp⟩ := bind_ok_inv _ _ _ hApp
      have he := core.result.Result.Ok.inj (Result.ok_injective hApp)
      have hNextEq : next = { next_leaf_index := Std.U64.wrapping_add tree.next_leaf_index 1#u64, root := root1, frontier := Aeneas.Std.Array.set f1 c carry } :=
        congrArg Prod.fst he |>.symm
      subst hNextEq
      unfold aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level at hRec
      rw [hCapOk, bind_ok] at hRec
      split at hRec; · simp at hRec
      split at hRec; · simp at hRec
      have hReadE : Array.index_usize EmptyTable c = .ok (emptyAt3 EmptyTable c.val) :=
        AspisRefine.PoolHash3.empty_read_level3 EmptyTable c (by omega)
      rw [hReadE, bind_ok] at hRec
      obtain ⟨root1', hLoop, hRec⟩ := bind_ok_inv _ _ _ hRec
      have hRootEq : root1' = root1 := core.result.Result.Ok.inj (Result.ok_injective hRec)
      rw [hRootEq] at hLoop
      unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH at hLoop
      have hRecEq := reconstruct_loop_eq_depositReconstructLoop
        (Std.U64.wrapping_add tree.next_leaf_index 1#u64) (Aeneas.Std.Array.set f1 c carry)
        c (by omega) (emptyAt3 EmptyTable c.val) root1 hLoop
      have hF2At : frontierAt (Aeneas.Std.Array.set f1 c carry) =
          (fun j : Fin 20 => if j.val = c.val then carry else frontierAt f1 j) := by
        funext j
        unfold frontierAt
        by_cases hej : j.val = c.val
        · rw [if_pos hej]
          have := Array.getElem!_Nat_set_eq f1 c j.val carry ⟨hej.symm, by simp [Array.length]⟩
          simpa [Array.getElem!_Nat_eq, getElem!_pos, j.isLt] using this
        · rw [if_neg hej]
          have := Array.getElem!_Nat_set_ne f1 c j.val carry (Ne.symm hej)
          simpa [Array.getElem!_Nat_eq, getElem!_pos, j.isLt] using this
      have hR : root1 = depositReconstructLoop poolCompress poolEmptyLeaf (tree.next_leaf_index.val + 1)
          (fun j => if j.val = c.val then carry else frontierAt f1 j) c.val
          (emptyNode poolCompress poolEmptyLeaf c.val) := by
        rw [hRecEq, hNextVal, hF2At, hEmptyAt c.val (by omega)]
      simp only [toIncrTree, hNextVal, hR, hF2At]

/-- `prepare_deposit_append_v1` advances `IncrTreeValid` to `leaves ++ [leaf]` and emits the exact
768-byte lane image that decodes back to `{ lane with lane_id := laneId, tree := nextTree }`. -/
theorem prepare_deposit_append_valid
    (lane : Lane12) (laneId : U8) (leaf : Digest12) (leaves : List Digest12)
    (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1)
    (nextImage : Array U8 768#usize)
    (hValid : IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree lane.tree) leaves)
    (hCap : lane.tree.next_leaf_index.val < 2 ^ 20)
    (hLeavesCanon : ∀ x ∈ leaves, CanonicalWords11 x)
    (hLeafCanon : CanonicalWords11 leaf)
    (hMasterNz : lane.master.val ≠ List.replicate 32 (0#u8))
    (hLaneLt : laneId.val < 8)
    (hPrep : pair_forest.prepare_deposit_append_v1 lane laneId leaf = .ok (.Ok (append, nextImage))) :
    ∃ nextTree : Tree12,
      IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree nextTree) (leaves ++ [leaf]) ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
        (Array.to_slice nextImage) EmptyTable =
        .ok (.Ok { lane with lane_id := laneId, tree := nextTree }) ∧
      nextImage = laneBytes3 lane.master laneId lane.bump nextTree := by
  unfold pair_forest.prepare_deposit_append_v1 at hPrep
  rw [pair_table_image3, bind_ok] at hPrep
  obtain ⟨r, hApp, hP1⟩ := bind_ok_inv _ _ _ hPrep
  obtain ⟨r1, hM1, hP2⟩ := bind_ok_inv _ _ _ hP1
  obtain ⟨cf, hCf, hP3⟩ := bind_ok_inv _ _ _ hP2
  cases cf with
  | Break res => exact False.elim (from_residual_not_ok _ _ _ hP3)
  | Continue val =>
    have hR1Ok := try_branch_continue_inv r1 val hCf
    have hROk := map_err_ok_inv _ r () val (hM1.trans (congrArg Result.ok hR1Ok))
    subst hROk
    rcases val with ⟨nextTree, append'⟩
    dsimp only at hP3
    obtain ⟨r2, hEnc, hP4⟩ := bind_ok_inv _ _ _ hP3
    obtain ⟨r3, hM3, hP5⟩ := bind_ok_inv _ _ _ hP4
    obtain ⟨cf1, hCf1, hP6⟩ := bind_ok_inv _ _ _ hP5
    cases cf1 with
    | Break res => exact False.elim (from_residual_not_ok _ _ _ hP6)
    | Continue img =>
      have hR3Ok := try_branch_continue_inv r3 img hCf1
      have hR2Ok := map_err_ok_inv _ r2 () img (hM3.trans (congrArg Result.ok hR3Ok))
      subst hR2Ok
      have hPair := core.result.Result.Ok.inj (Result.ok_injective hP6)
      have hAppEq : append' = append := congrArg Prod.fst hPair
      have hImgSame : img = nextImage := congrArg Prod.snd hPair
      rw [hAppEq] at hApp
      rw [hImgSame] at hEnc
      have hEqDep := append_one_to_validated_eq_depositAppendTree lane.tree nextTree leaf append hCap hApp
      have hNextValid : IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree nextTree) (leaves ++ [leaf]) := by
        rw [hEqDep]
        exact incrTreeValid_depositAppendTree poolCompress poolEmptyLeaf (toIncrTree lane.tree) leaves leaf hValid hCap
      have hLeavesCanon' : ∀ x ∈ leaves ++ [leaf], CanonicalWords11 x := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hLeavesCanon x h1
        · simp at h2; subst h2; exact hLeafCanon
      obtain ⟨hRootCanon, hFrontCanon⟩ := canonical_of_incrTreeValid nextTree (leaves ++ [leaf]) hNextValid hLeavesCanon'
      have hIdxLe : nextTree.next_leaf_index.val ≤ 2 ^ 20 := by
        have hlen : nextTree.next_leaf_index.val = (leaves ++ [leaf]).length := hNextValid.1.symm
        have hlenOld : lane.tree.next_leaf_index.val = leaves.length := hValid.1.symm
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      -- Use `append_coherent3` to know `validate_with_empty_roots nextTree EmptyTable = .ok (.Ok ())`
      obtain ⟨hOldRootC, hOldFrontC⟩ := canonical_of_incrTreeValid lane.tree leaves hValid hLeavesCanon
      have hOldShape := frontierShape12_of_incrTreeValid lane.tree leaves hValid
      obtain ⟨empty', hEmpty'Ok, hEmpty'C, hEmpty'Chain⟩ := fixed_pair_empty_chain3
      have hESame : empty' = EmptyTable := Result.ok_injective (hEmpty'Ok.symm.trans pair_table_image3)
      subst hESame
      obtain ⟨nextTree', append'', hApp', _, _, _, _, _, _, _, hValidTree⟩ :=
        append_coherent3 lane.tree.next_leaf_index lane.tree.root leaf lane.tree.frontier EmptyTable
          hCap hLeafCanon hOldFrontC hEmpty'C hOldShape hEmpty'Chain
      have hNextSame : (nextTree', append'') = (nextTree, append) :=
        core.result.Result.Ok.inj (Result.ok_injective (hApp'.symm.trans hApp))
      have hTreeEq : nextTree' = nextTree := congrArg Prod.fst hNextSame
      rw [hTreeEq] at hValidTree
      have hEncEq := lane_encode3 lane.master laneId lane.bump nextTree EmptyTable
        hMasterNz hLaneLt hIdxLe hValidTree
      have hImgEq : nextImage = laneBytes3 lane.master laneId lane.bump nextTree :=
        core.result.Result.Ok.inj (Result.ok_injective (hEnc.symm.trans hEncEq))
      subst hImgEq
      refine ⟨nextTree, hNextValid, ?_, rfl⟩
      exact lane_decode3 lane.master laneId lane.bump nextTree EmptyTable
        hMasterNz hLaneLt hIdxLe hRootCanon hFrontCanon hValidTree

/-! ## 3. Genesis Lane State (`AS8I`) & Authenticated Terminal Lane (`ASQ8`) Bridges -/

/-- `pair_forest.genesis_lane_state` builds the exact empty depth-20 incremental Merkle tree! -/
theorem genesis_lane_state_spec
    (expected_master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes expected_master = .ok masterBytes)
    (laneId bump : U8) (lane : Lane12)
    (hGen : pair_forest.genesis_lane_state expected_master laneId bump = .ok lane) :
    lane.bump = bump ∧ lane.master = masterBytes ∧ lane.lane_id = laneId ∧
    IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree lane.tree) [] := by
  obtain ⟨empty, hEmptyOk, _, hEmptyAt⟩ := emptyNode_pool_eq_emptyAt3
  have hSame : empty = EmptyTable := Result.ok_injective (hEmptyOk.symm.trans pair_table_image3)
  subst hSame
  unfold pair_forest.genesis_lane_state at hGen
  rw [hMasterBytes, bind_ok, pair_table_image3, bind_ok] at hGen
  have hRead20 : Array.index_usize EmptyTable
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH =
      .ok (emptyAt3 EmptyTable 20) := by
    unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
    exact AspisRefine.PoolHash3.empty_read_level3 EmptyTable 20#usize (by scalar_tac)
  rw [hRead20, bind_ok] at hGen
  obtain ⟨a3, hFromFn, hGen⟩ := bind_ok_inv _ _ _ hGen
  have hLaneEq := Result.ok_injective hGen
  subst hLaneEq
  -- Discharge `core.array.from_fn 20#usize` via `spec_stateless`
  have hSpec := core.array.from_fn.spec_stateless 20#usize
      pair_forest.genesis_lane_state.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM318 ()
      (post := fun d v => (if d < 20 then v.1 = emptyAt3 EmptyTable d else True) ∧ v.2 = ())
      (by
        intro i hi
        change (do
          let a ← empty_roots.POOL_V1_PAIR_EMPTY_ROOTS
          let d ← Array.index_usize a i
          Result.ok (d, ())) ⦃ fun v => (if i.val < 20 then v.1 = emptyAt3 EmptyTable i.val else True) ∧ v.2 = () ⦄
        rw [pair_table_image3, bind_ok]
        have hRead := AspisRefine.PoolHash3.empty_read_level3 EmptyTable i (by scalar_tac)
        rw [hRead, bind_ok]
        simp [Aeneas.Std.WP.spec_ok])
      (by intro _ _ hv; exact hv.2)
  obtain ⟨a3', hFromFn', hA3'⟩ := spec_result hSpec
  have hA3Same : a3' = a3 := Result.ok_injective (hFromFn'.symm.trans hFromFn)
  subst hA3Same
  have hA3 : ∀ i (hi : i < 20), a3'.val[i]'(by simp; omega) = emptyAt3 EmptyTable i := by
    intro i hi
    have h1 := (hA3' i (by simpa using hi)).1
    rw [if_pos hi] at h1
    simpa [Array.getElem!_Nat_eq, getElem!_pos, hi] using h1
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hEqEmpty : toIncrTree { next_leaf_index := 0#u64, root := emptyAt3 EmptyTable 20, frontier := a3' } =
      emptyIncrTree poolCompress poolEmptyLeaf 20 := by
    unfold toIncrTree emptyIncrTree
    congr 1
    · exact (hEmptyAt 20 (le_refl 20)).symm
    · funext j
      unfold frontierAt
      rw [hA3 j.val j.isLt, ← hEmptyAt j.val (by omega)]
  rw [hEqEmpty]
  exact incrTreeValid_empty poolCompress poolEmptyLeaf 20

/-- `pair_forest.genesis_lane_image_box_v1` produces a 768 B image that decodes via
`decode_pool_v1_pair_forest_lane_state_v1` to an empty `IncrTreeValid ... []` lane! -/
theorem genesis_lane_image_decodes_empty
    (expected_master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes expected_master = .ok masterBytes)
    (laneId bump : U8) (img : Array U8 768#usize)
    (hImg : pair_forest.genesis_lane_image_box_v1 expected_master laneId bump = .ok (.Ok img)) :
    ∃ lane : Lane12,
      lane.bump = bump ∧ lane.master = masterBytes ∧ lane.lane_id = laneId ∧
      IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree lane.tree) [] ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
        (Array.to_slice img) EmptyTable = .ok (.Ok lane) ∧
      img = laneBytes3 lane.master lane.lane_id lane.bump lane.tree ∧
      lane.master.val ≠ List.replicate 32 (0#u8) ∧
      lane.lane_id.val < 8 := by
  unfold pair_forest.genesis_lane_image_box_v1 at hImg
  obtain ⟨lane, hGen, hImg⟩ := bind_ok_inv _ _ _ hImg
  rw [pair_table_image3, bind_ok] at hImg
  obtain ⟨r, hEnc, hImg⟩ := bind_ok_inv _ _ _ hImg
  obtain ⟨r1, hM1, hImg⟩ := bind_ok_inv _ _ _ hImg
  obtain ⟨cf, hCf, hImg⟩ := bind_ok_inv _ _ _ hImg
  cases cf with
  | Break res => exact False.elim (from_residual_not_ok _ _ _ hImg)
  | Continue val =>
    have hValEq := core.result.Result.Ok.inj (Result.ok_injective hImg)
    subst hValEq
    have hR1Ok := try_branch_continue_inv r1 val hCf
    have hROk := map_err_ok_inv _ r () val (hM1.trans (congrArg Result.ok hR1Ok))
    subst hROk
    obtain ⟨hBump, hMaster, hLid, hValid⟩ :=
      genesis_lane_state_spec expected_master masterBytes hMasterBytes laneId bump lane hGen
    -- Extract lane_id < 8, master ≠ 0, validate_with_empty_roots from `encode_pool_v1_pair_forest_lane_state_v1`
    have hEncOk := hEnc
    unfold aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 at hEncOk
    dsimp only at hEncOk
    simp only [lift, bind_ok] at hEncOk
    split at hEncOk; · simp at hEncOk
    rename_i hLidGuard
    have hLidLt : lane.lane_id.val < 8 := by
      unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT at hLidGuard
      have hCast : (core.convert.num.FromUsizeU8.from lane.lane_id).val = lane.lane_id.val := by
        simp [core.convert.num.FromUsizeU8.from_val_eq]
      simp only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq, hCast] at hLidGuard
      omega
    obtain ⟨bz, hbz, hEncOk⟩ := bind_ok_inv _ _ _ hEncOk
    cases bz with
    | true => simp at hEncOk
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hEncOk
      have hMasterNz : lane.master.val ≠ List.replicate 32 (0#u8) := by
        intro hZero
        have hEqArr : lane.master = Array.repeat 32#usize 0#u8 := by
          apply Aeneas.Std.Array.ext; simpa [Array.repeat] using hZero
        rw [hEqArr] at hbz
        have hTrue := AspisRefine.PoolHash3.byte_array_eq3 (Array.repeat 32#usize 0#u8) (Array.repeat 32#usize 0#u8)
        simp at hTrue; rw [hTrue] at hbz; simp at hbz
      have hIdxLe : lane.tree.next_leaf_index.val ≤ 2 ^ 20 := by
        have h0 : lane.tree.next_leaf_index.val = 0 := hValid.1.symm
        omega
      have hShape := frontierShape12_of_incrTreeValid lane.tree [] hValid
      have hValTree : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
          lane.tree EmptyTable = .ok (.Ok ()) := by
        obtain ⟨cap, hCapOk, hCapVal⟩ := spec_result capacity3
        have hIdx0 : lane.tree.next_leaf_index = 0#u64 := UScalar.eq_of_val_eq (by simpa [toIncrTree] using hValid.1.symm)
        obtain ⟨empty', hEmpty'Ok, _, hEmptyAt'⟩ := emptyNode_pool_eq_emptyAt3
        have hESame : empty' = EmptyTable := Result.ok_injective (hEmpty'Ok.symm.trans pair_table_image3)
        subst hESame
        have hRootEq : lane.tree.root = emptyAt3 EmptyTable 20 := by
          have hr : lane.tree.root = subtreeAt poolCompress poolEmptyLeaf 20 0 [] := hValid.2.2.1
          rw [hr, subtreeAt_nil, hEmptyAt' 20 (le_refl 20)]
        unfold aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
        rw [hCapOk, bind_ok]
        have hNotGt : ¬ lane.tree.next_leaf_index > cap := by scalar_tac
        rw [if_neg hNotGt]
        rw [AspisRefine.PoolHash3.validate_shape3 lane.tree.next_leaf_index lane.tree.frontier EmptyTable hShape]
        simp only [bind_ok, ↓reduceIte, hIdx0]
        unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
        rw [AspisRefine.PoolHash3.empty_read_level3 EmptyTable 20#usize (by scalar_tac), bind_ok, hRootEq]
        simp only [UScalar.ofNatCore_val_eq]
        rw [AspisRefine.PoolHash3.field_array_ne_self3]
        simp
      have hEncExact := lane_encode3 lane.master lane.lane_id lane.bump lane.tree EmptyTable
        hMasterNz hLidLt hIdxLe hValTree
      have hImgEq : val = laneBytes3 lane.master lane.lane_id lane.bump lane.tree :=
        core.result.Result.Ok.inj (Result.ok_injective (hEnc.symm.trans hEncExact))
      subst hImgEq
      obtain ⟨hRC, hFC⟩ := canonical_of_incrTreeValid lane.tree [] hValid (fun _ hm => nomatch hm)
      refine ⟨lane, hBump, hMaster, hLid, hValid, ?_, rfl, hMasterNz, hLidLt⟩
      exact lane_decode3 lane.master lane.lane_id lane.bump lane.tree EmptyTable
        hMasterNz hLidLt hIdxLe hRC hFC hValTree

private theorem next_pair_forest_lane_loop_extract_le
    (i : U8) (a : Array U8 32#usize) (i1 : U8) (i2 : U64)
    (a1 : Digest12) (a2 : Frontier12)
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Digest12))
    (res : Lane12)
    (hLe : it.iter.i ≤ it.iter.slice.val.length)
    (hL : pair_forest.next_pair_forest_lane_v1_loop it i a i1 i2 a1 a2 = .ok (.Ok res)) :
    res = { bump := i, master := a, lane_id := i1, tree := { next_leaf_index := i2, root := a1, frontier := a2 } } := by
  unfold pair_forest.next_pair_forest_lane_v1_loop at hL
  rw [loop.eq_1] at hL
  obtain ⟨cfStep, hBody, hCont⟩ := bind_ok_inv _ _ _ hL
  unfold pair_forest.next_pair_forest_lane_v1_loop.body at hBody
  obtain ⟨⟨opt, it1⟩, hNext, hBody⟩ := bind_ok_inv _ _ _ hBody
  cases opt with
  | none =>
    have hStepEq := Result.ok_injective hBody
    subst hStepEq
    exact (core.result.Result.Ok.inj (Result.ok_injective hCont)).symm
  | some p =>
    rcases p with ⟨level, node⟩
    simp only [lift, bind_ok] at hBody
    change (if (Std.U64.wrapping_shr i2 (UScalar.cast .U32 level) &&& 1#u64) = 0#u64 then _ else _) = _ at hBody
    have hStep : it1.iter.slice = it.iter.slice ∧ it1.iter.i = it.iter.i + 1 ∧
        it.iter.i < it.iter.slice.val.length := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
        core.iter.traits.iterator.IteratorSliceIter
        core.slice.iter.IteratorSliceIter.next at hNext
      dsimp only at hNext
      split at hNext
      · rename_i hlt
        obtain ⟨⟨opt', iter'⟩, hO, hNext⟩ := bind_ok_inv _ _ _ hNext
        cases Result.ok_injective hO
        obtain ⟨count', _, hEq⟩ := bind_ok_inv _ _ _ hNext
        have he := Result.ok_injective hEq
        cases he
        exact ⟨rfl, rfl, hlt⟩
      · simp at hNext
    have hLe1 : it1.iter.i ≤ it1.iter.slice.val.length := by
      rw [hStep.1, hStep.2.1]; omega
    split at hBody
    · obtain ⟨eArr, _, hBody⟩ := bind_ok_inv _ _ _ hBody
      obtain ⟨eNode, _, hBody⟩ := bind_ok_inv _ _ _ hBody
      obtain ⟨b, _, hBody⟩ := bind_ok_inv _ _ _ hBody
      cases b with
      | true =>
        obtain ⟨pe, _, hBody⟩ := bind_ok_inv _ _ _ hBody
        have hStepEq := Result.ok_injective hBody
        subst hStepEq
        simp at hCont
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hBody
        have hStepEq := Result.ok_injective hBody
        subst hStepEq
        exact next_pair_forest_lane_loop_extract_le i a i1 i2 a1 a2 it1 res hLe1 hCont
    · have hStepEq := Result.ok_injective hBody
      subst hStepEq
      exact next_pair_forest_lane_loop_extract_le i a i1 i2 a1 a2 it1 res hLe1 hCont
termination_by it.iter.slice.val.length - it.iter.i
decreasing_by
  all_goals (rw [hStep.1, hStep.2.1]; omega)

/-- Extract exact fields from `pair_forest.next_pair_forest_lane_v1_loop`: the loop only validates
frontier zero-bits and returns `{ bump := i, master := a, lane_id := i1, tree := ⟨i2, a1, a2⟩ }`! -/
private theorem next_pair_forest_lane_loop_extract
    (i : U8) (a : Array U8 32#usize) (i1 : U8) (i2 : U64)
    (a1 : Digest12) (a2 : Frontier12)
    (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Digest12))
    (res : Lane12)
    (h : pair_forest.next_pair_forest_lane_v1_loop iter i a i1 i2 a1 a2 = .ok (.Ok res)) :
    res = { bump := i, master := a, lane_id := i1, tree := { next_leaf_index := i2, root := a1, frontier := a2 } } := by
  by_cases hLe : iter.iter.i ≤ iter.iter.slice.val.length
  · exact next_pair_forest_lane_loop_extract_le i a i1 i2 a1 a2 iter res hLe h
  · unfold pair_forest.next_pair_forest_lane_v1_loop at h
    rw [loop.eq_1] at h
    obtain ⟨cfStep, hBody, hCont⟩ := bind_ok_inv _ _ _ h
    unfold pair_forest.next_pair_forest_lane_v1_loop.body at hBody
    obtain ⟨⟨opt, it1⟩, hNext, hBody⟩ := bind_ok_inv _ _ _ hBody
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      core.iter.traits.iterator.IteratorSliceIter
      core.slice.iter.IteratorSliceIter.next at hNext
    dsimp only at hNext
    split at hNext
    · rename_i hlt'
      have hLenEq : (Slice.len iter.iter.slice).val = iter.iter.slice.val.length := by simp [Slice.len]
      omega
    · simp only [bind_ok] at hNext
      have he := Result.ok_injective hNext
      cases he
      change Result.ok (ControlFlow.done _) = _ at hBody
      have hStepEq := Result.ok_injective hBody
      subst hStepEq
      exact (core.result.Result.Ok.inj (Result.ok_injective hCont)).symm

/-- Extract exact output struct from `pair_forest.next_pair_forest_lane_v1`. -/
theorem next_pair_forest_lane_v1_extract
    (lane : Lane12)
    (result : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (nextLane : Lane12)
    (h : pair_forest.next_pair_forest_lane_v1 lane result = .ok (.Ok nextLane)) :
    nextLane = {
      bump := lane.bump,
      master := lane.master,
      lane_id := lane.lane_id,
      tree := {
        next_leaf_index := result.verified_afterstate.next_pair_index,
        root := result.verified_afterstate.next_root,
        frontier := result.verified_afterstate.next_frontier
      }
    } ∧
    result.verified_afterstate.next_pair_index.val = lane.tree.next_leaf_index.val + 1 := by
  unfold pair_forest.next_pair_forest_lane_v1 at h
  simp only [lift, bind_ok] at h
  cases hAdd : U64.checked_add lane.tree.next_leaf_index 1#u64 with
  | none =>
    rw [hAdd] at h; simp only [bind_ok] at h
    change (if true = true then _ else _) = _ at h
    simp only [↓reduceIte] at h
    obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h; simp at h
  | some nxt =>
    rw [hAdd] at h; simp only [bind_ok] at h
    change (if (nxt != result.verified_afterstate.next_pair_index) = true then _ else _) = _ at h
    by_cases hNe : (nxt != result.verified_afterstate.next_pair_index) = true
    · rw [if_pos hNe] at h
      obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h; simp at h
    · have hEq : nxt = result.verified_afterstate.next_pair_index := by
        have hF : (nxt != result.verified_afterstate.next_pair_index) = false := Bool.eq_false_iff.mpr hNe
        exact bne_eq_false_iff_eq.mp hF
      rw [if_neg hNe] at h
      obtain ⟨it0, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨iter, _, h⟩ := bind_ok_inv _ _ _ h
      have hRes := next_pair_forest_lane_loop_extract lane.bump lane.master lane.lane_id
        result.verified_afterstate.next_pair_index result.verified_afterstate.next_root
        result.verified_afterstate.next_frontier iter nextLane h
      have hNxtVal : nxt.val = lane.tree.next_leaf_index.val + 1 := by
        unfold U64.checked_add core.num.checked_add_UScalar at hAdd
        by_cases hOv : lane.tree.next_leaf_index.val + 1 ≤ U64.max
        · obtain ⟨v, hv, hEqV⟩ := spec_result (U64.add_spec (x := lane.tree.next_leaf_index) (y := 1#u64) (by scalar_tac))
          have hSome : Option.ofResult (.ok v) = some v := rfl
          rw [hv, hSome] at hAdd
          have hvEq : v = nxt := Option.some.inj hAdd
          subst hvEq
          simpa using hEqV
        · have hFail : (lane.tree.next_leaf_index + 1#u64 : Result U64) = .fail .integerOverflow := by
            change UScalar.add lane.tree.next_leaf_index 1#u64 = _
            unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
            have hN : ¬ lane.tree.next_leaf_index.val + 1 < 18446744073709551616 := by scalar_tac
            simp [hN, Result.ofOption]
          have hNone : Option.ofResult (.fail .integerOverflow : Result U64) = none := rfl
          rw [hFail, hNone] at hAdd
          cases hAdd
      exact ⟨hRes, hEq ▸ hNxtVal⟩

/-- `slicePut4` on `Array.to_slice bytes` equals `Array.to_slice (frontierPut bytes i node)`. -/
private theorem slicePut4_eq_frontierPut (bytes : Array U8 688#usize) (i : Nat) (node : Digest12) :
    slicePut4 (Array.to_slice bytes) (by simp) i node =
      Array.to_slice (frontierPut bytes i node) := by
  apply Slice.ext
  simp [slicePut4, frontierPut, Array.to_slice, Array.make]

/-- `encode_lane_from_authenticated_result_v1_loop2` on `Array.to_slice bytes` produces
`Array.to_slice (frontierImage a bytes)`! -/
theorem authenticated_write_eq_frontierImage (a : Frontier12) (bytes : Array U8 688#usize) :
    pair_forest.encode_lane_from_authenticated_result_v1_loop2
      (frontierIter a 0#usize) (Array.to_slice bytes) =
      .ok (Array.to_slice (frontierImage a bytes)) := by
  have step (b : Array U8 688#usize) (i : Usize) (hi : i.val < 20) :
      pair_forest.encode_lane_from_authenticated_result_v1_loop2.body
        (frontierIter a i) (Array.to_slice b) =
        .ok (.cont (frontierIter a (Usize.wrapping_add i 1#usize),
          Array.to_slice (frontierPut b i.val (frontierAt a ⟨i.val, hi⟩)))) := by
    have hs := authenticated_write_step4 a (Array.to_slice b) (by simp) i hi
    simpa only [frontierAt, slicePut4_eq_frontierPut] using hs
  unfold pair_forest.encode_lane_from_authenticated_result_v1_loop2 frontierImage
  rw [loop.eq_1]; dsimp only; rw [step _ 0#usize (by scalar_tac), bind_ok, usize_add_eq 0#usize 1#usize 1#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 1#usize (by scalar_tac), bind_ok, usize_add_eq 1#usize 1#usize 2#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 2#usize (by scalar_tac), bind_ok, usize_add_eq 2#usize 1#usize 3#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 3#usize (by scalar_tac), bind_ok, usize_add_eq 3#usize 1#usize 4#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 4#usize (by scalar_tac), bind_ok, usize_add_eq 4#usize 1#usize 5#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 5#usize (by scalar_tac), bind_ok, usize_add_eq 5#usize 1#usize 6#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 6#usize (by scalar_tac), bind_ok, usize_add_eq 6#usize 1#usize 7#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 7#usize (by scalar_tac), bind_ok, usize_add_eq 7#usize 1#usize 8#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 8#usize (by scalar_tac), bind_ok, usize_add_eq 8#usize 1#usize 9#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 9#usize (by scalar_tac), bind_ok, usize_add_eq 9#usize 1#usize 10#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 10#usize (by scalar_tac), bind_ok, usize_add_eq 10#usize 1#usize 11#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 11#usize (by scalar_tac), bind_ok, usize_add_eq 11#usize 1#usize 12#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 12#usize (by scalar_tac), bind_ok, usize_add_eq 12#usize 1#usize 13#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 13#usize (by scalar_tac), bind_ok, usize_add_eq 13#usize 1#usize 14#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 14#usize (by scalar_tac), bind_ok, usize_add_eq 14#usize 1#usize 15#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 15#usize (by scalar_tac), bind_ok, usize_add_eq 15#usize 1#usize 16#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 16#usize (by scalar_tac), bind_ok, usize_add_eq 16#usize 1#usize 17#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 17#usize (by scalar_tac), bind_ok, usize_add_eq 17#usize 1#usize 18#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 18#usize (by scalar_tac), bind_ok, usize_add_eq 18#usize 1#usize 19#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [step _ 19#usize (by scalar_tac), bind_ok, usize_add_eq 19#usize 1#usize 20#usize (by scalar_tac)]; dsimp only
  rw [loop.eq_1]; dsimp only
  unfold pair_forest.encode_lane_from_authenticated_result_v1_loop2.body
  rw [frontier_done4 a 20#usize (by scalar_tac)]
  simp [bind_tc_eq]

/-- For any nonzero-index lane (`lane.tree.next_leaf_index ≠ 0#u64`), `encode_lane_from_authenticated_result_v1`
emits the exact `laneBytes3 lane.master lane.lane_id lane.bump lane.tree` byte image! -/
theorem encode_lane_from_authenticated_eq_laneBytes3
    (lane : Lane12) (bytes : Array U8 768#usize)
    (hNonzeroIdx : lane.tree.next_leaf_index ≠ 0#u64)
    (hEnc : pair_forest.encode_lane_from_authenticated_result_v1 lane = .ok (.Ok bytes)) :
    bytes = laneBytes3 lane.master lane.lane_id lane.bump lane.tree ∧
    lane.lane_id.val < 8 ∧ lane.master.val ≠ List.replicate 32 (0#u8) ∧
    lane.tree.next_leaf_index.val ≤ 2 ^ 20 := by
  have hEnc0 := hEnc
  unfold pair_forest.encode_lane_from_authenticated_result_v1 at hEnc
  simp only [lift, bind_ok] at hEnc
  split at hEnc
  · obtain ⟨pe, _, hEnc⟩ := bind_ok_inv _ _ _ hEnc; simp at hEnc
  rename_i hLidGuard
  have hLidLt : lane.lane_id.val < 8 := by
    unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT at hLidGuard
    have hCast : (core.convert.num.FromUsizeU8.from lane.lane_id).val = lane.lane_id.val := by
      simp [core.convert.num.FromUsizeU8.from_val_eq]
    simp only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq, hCast] at hLidGuard
    omega
  obtain ⟨bz, hbz, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  cases bz with
  | true =>
    obtain ⟨pe, _, hEnc⟩ := bind_ok_inv _ _ _ hEnc; simp at hEnc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hEnc
    have hMasterNz : lane.master.val ≠ List.replicate 32 (0#u8) := by
      intro hZero
      have hEqArr : lane.master = Array.repeat 32#usize 0#u8 := by
        apply Aeneas.Std.Array.ext; simpa [Array.repeat] using hZero
      rw [hEqArr] at hbz
      have hTrue := AspisRefine.PoolHash3.byte_array_eq3 (Array.repeat 32#usize 0#u8) (Array.repeat 32#usize 0#u8)
      simp at hTrue; rw [hTrue] at hbz; simp at hbz
    rw [pair_capacity_value3, bind_ok] at hEnc
    split at hEnc
    · obtain ⟨pe, _, hEnc⟩ := bind_ok_inv _ _ _ hEnc; simp at hEnc
    rename_i hIdxLe
    have hIdxBound : lane.tree.next_leaf_index.val ≤ 2 ^ 20 := by
      simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq] at hIdxLe; omega
    obtain ⟨fc, hfc, hEnc⟩ := bind_ok_inv _ _ _ hEnc
    cases fc with
    | false =>
      obtain ⟨pe, _, hEnc⟩ := bind_ok_inv _ _ _ hEnc; simp at hEnc
    | true =>
      simp only [↓reduceIte, hNonzeroIdx] at hEnc
      have hBody : pair_forest.encode_lane_from_authenticated_result_v1 lane =
          .ok (.Ok (laneBytes3 lane.master lane.lane_id lane.bump lane.tree)) := by
        have hs : pair_forest.encode_lane_from_authenticated_result_v1 lane
            ⦃ fun out => out = .Ok (laneBytes3 lane.master lane.lane_id lane.bump lane.tree) ⦄ := by
          unfold pair_forest.encode_lane_from_authenticated_result_v1
          simp only [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
            lane_id_guard3 _ hLidLt, ite_false, nonzero_compare3 _ hMasterNz,
            Bool.false_eq_true, bind_ok, pair_capacity_value3, lane_index_guard3 _ hIdxBound,
            hfc, ite_true, hNonzeroIdx, lift, digest_encoder_returns,
            core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
            core.iter.traits.iterator.Iterator.enumerate.default]
          unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES
            aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
          rw [binding_success3, cast8_3, cast20_3]
          simp only [bind_ok, lift]
          step*
          all_goals try (simp_all only [Slice.length, Array.length_eq, Array.length_to_slice,
            Slice.setSlice!_val, Slice.set_val_eq, List.length_setSlice!, List.length_set]; scalar_tac)
          have hTreeHdr : index_mut_back6 s17 = Array.to_slice (treeHeader3 lane.tree) := by
            apply Slice.ext
            simp_all only [Array.set_val_eq, Slice.set_val_eq, Slice.setSlice!_val,
              Array.to_slice, Slice.from_val]
            simp [-List.reduceReplicate, treeHeader3, Array.make, Array.repeat, List.setSlice!,
              List.slice, List.take_append, List.drop_append, List.take_take, List.append_assoc,
              aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_MAGIC,
              aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_VERSION,
              aspis_statement.pool_v1.format.POOL_V1_TREE_HASH_VERSION,
              aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
              replicate_set_head3]
            rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
          have hLoop2 := authenticated_write_eq_frontierImage lane.tree.frontier (treeHeader3 lane.tree)
          simp only [frontierIter, UScalar.ofNatCore_val_eq] at hLoop2
          rw [hTreeHdr, hLoop2]
          simp only [bind_ok, Aeneas.Std.WP.spec_ok, core.result.Result.Ok.injEq]
          apply Aeneas.Std.Array.ext
          simp_all only [Array.set_val_eq, Slice.set_val_eq, Array.to_slice, Slice.from_val]
          simp [-List.reduceReplicate, laneBytes3, treeImage3, Array.make, Array.repeat, List.setSlice!,
            List.take_append, List.drop_append, List.take_take, List.append_assoc,
            aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC,
            aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_VERSION,
            replicate_set_head3]
          try simp only [List.take_of_length_le (by simp : bindingBytes3.val.length ≤ 32),
            List.take_of_length_le (by simp : lane.master.val.length ≤ 32),
            List.take_of_length_le (by simp : (frontierImage lane.tree.frontier (treeHeader3 lane.tree)).val.length ≤ 688)]
        obtain ⟨_, he, rfl⟩ := spec_result hs
        exact he
      have hBytesEq := core.result.Result.Ok.inj (Result.ok_injective (hEnc0.symm.trans hBody))
      exact ⟨hBytesEq, hLidLt, hMasterNz, hIdxBound⟩

/-- From `IncrTreeValid`, `depositReconstructLoop` starting at `level = 0` with `emptyNode 0`
reconstructs `merkleRoot` (the exact tree root) whenever `nextIdx < 2^d`! -/
theorem depositReconstructLoop_from_zero_eq_root {D : Type}
    (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (t : IncrTree D d) (leaves : List D)
    (hValid : IncrTreeValid compress emptyLeaf t leaves)
    (hLt : t.nextIdx < 2 ^ d) :
    depositReconstructLoop compress emptyLeaf t.nextIdx t.frontier 0 (emptyNode compress emptyLeaf 0) =
      t.root := by
  rcases hValid with ⟨hLen, _, hRoot, hFront⟩
  suffices ∀ (k : Nat) (hk : k ≤ d),
      depositReconstructLoop compress emptyLeaf t.nextIdx t.frontier k
        (subtreeAt compress emptyLeaf k ((t.nextIdx / 2 ^ k) * 2 ^ k) leaves) =
      subtreeAt compress emptyLeaf d 0 leaves by
    have h0 := this 0 (Nat.zero_le d)
    have hStart0 : subtreeAt compress emptyLeaf 0 ((t.nextIdx / 2 ^ 0) * 2 ^ 0) leaves =
        emptyNode compress emptyLeaf 0 := by
      simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one, subtreeAt, emptyNode]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [hStart0] at h0
    exact h0.trans hRoot.symm
  intro k hk
  induction hm : d - k generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd
    unfold depositReconstructLoop
    rw [dif_neg (by omega)]
    rw [Nat.div_eq_of_lt hLt, Nat.zero_mul]
  | succ m ih =>
    have hltK : k < d := by omega
    unfold depositReconstructLoop
    rw [dif_pos hltK]
    have hNextEq : (if bitAt t.nextIdx k then
        compress (t.frontier ⟨k, hltK⟩) (subtreeAt compress emptyLeaf k ((t.nextIdx / 2 ^ k) * 2 ^ k) leaves)
      else
        compress (subtreeAt compress emptyLeaf k ((t.nextIdx / 2 ^ k) * 2 ^ k) leaves)
          (emptyNode compress emptyLeaf k)) =
        subtreeAt compress emptyLeaf (k + 1) ((t.nextIdx / 2 ^ (k + 1)) * 2 ^ (k + 1)) leaves := by
      have hDiv2 : t.nextIdx / 2 ^ (k + 1) = (t.nextIdx / 2 ^ k) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      by_cases hBit : bitAt t.nextIdx k = true
      · rw [if_pos hBit]
        have hMod1 : (t.nextIdx / 2 ^ k) % 2 = 1 := by
          rw [bitAt_eq_mod, decide_eq_true_eq] at hBit; exact hBit
        have hFrontK := hFront ⟨k, hltK⟩
        simp only [hBit, ↓reduceIte] at hFrontK
        rw [hFrontK]
        have hq : t.nextIdx / 2 ^ k = 2 * ((t.nextIdx / 2 ^ k) / 2) + 1 := by
          have := Nat.div_add_mod (t.nextIdx / 2 ^ k) 2; omega
        have hLeftStart : (t.nextIdx / 2 ^ k - 1) * 2 ^ k = (t.nextIdx / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
          rw [hDiv2, Nat.pow_succ]
          have hSub : t.nextIdx / 2 ^ k - 1 = 2 * ((t.nextIdx / 2 ^ k) / 2) := by omega
          rw [hSub]; ring
        have hRightStart : (t.nextIdx / 2 ^ k) * 2 ^ k = (t.nextIdx / 2 ^ (k + 1)) * 2 ^ (k + 1) + 2 ^ k := by
          rw [← hLeftStart]
          have hge1 : 1 ≤ t.nextIdx / 2 ^ k := by omega
          calc (t.nextIdx / 2 ^ k) * 2 ^ k
              = (t.nextIdx / 2 ^ k - 1 + 1) * 2 ^ k := by rw [Nat.sub_add_cancel hge1]
            _ = (t.nextIdx / 2 ^ k - 1) * 2 ^ k + 2 ^ k := by ring
        rw [hLeftStart, hRightStart]
        rfl
      · rw [if_neg hBit]
        have hMod0 : (t.nextIdx / 2 ^ k) % 2 = 0 := by
          rw [bitAt_eq_mod, decide_eq_true_eq] at hBit
          have := Nat.mod_lt (t.nextIdx / 2 ^ k) (by decide : 0 < 2)
          omega
        have hq : t.nextIdx / 2 ^ k = 2 * ((t.nextIdx / 2 ^ k) / 2) := by
          have := Nat.div_add_mod (t.nextIdx / 2 ^ k) 2; omega
        have hLeftStart : (t.nextIdx / 2 ^ k) * 2 ^ k = (t.nextIdx / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
          calc (t.nextIdx / 2 ^ k) * 2 ^ k
              = (2 * ((t.nextIdx / 2 ^ k) / 2)) * 2 ^ k := by conv_lhs => rw [hq]
            _ = ((t.nextIdx / 2 ^ k) / 2) * (2 ^ k * 2) := by ring
            _ = (t.nextIdx / 2 ^ (k + 1)) * 2 ^ (k + 1) := by rw [← hDiv2, ← Nat.pow_succ]
        have hRightEmpty : emptyNode compress emptyLeaf k =
            subtreeAt compress emptyLeaf k ((t.nextIdx / 2 ^ (k + 1)) * 2 ^ (k + 1) + 2 ^ k) leaves := by
          symm
          apply subtreeAt_ge_len
          rw [hLen, ← hLeftStart]
          have hDivRem : 2 ^ k * (t.nextIdx / 2 ^ k) + t.nextIdx % 2 ^ k = t.nextIdx := Nat.div_add_mod t.nextIdx (2 ^ k)
          have hRemLt : t.nextIdx % 2 ^ k < 2 ^ k := Nat.mod_lt t.nextIdx (Nat.two_pow_pos k)
          have hComm : (t.nextIdx / 2 ^ k) * 2 ^ k = 2 ^ k * (t.nextIdx / 2 ^ k) := Nat.mul_comm _ _
          omega
        rw [hLeftStart, hRightEmpty]
        rfl
    rw [hNextEq]
    exact ih (k + 1) (by omega) (by omega)

/-- Any `Tree12` satisfying `IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree tree) leaves`
(with canonical leaves) passes `IncrementalMerkleTreeV1.validate_with_empty_roots tree EmptyTable`! -/
theorem validate_with_empty_roots_of_incrTreeValid
    (tree : Tree12) (leaves : List Digest12)
    (hValid : IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree tree) leaves)
    (hLeavesCanon : ∀ x ∈ leaves, CanonicalWords11 x) :
    aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
      tree EmptyTable = .ok (.Ok ()) := by
  have hShape := frontierShape12_of_incrTreeValid tree leaves hValid
  have hCapLe : tree.next_leaf_index.val ≤ 2 ^ 20 := hValid.2.1
  by_cases hFull : tree.next_leaf_index.val = 2 ^ 20
  · exact validate_full3 tree.next_leaf_index tree.root tree.frontier EmptyTable hFull hShape
  · by_cases hZero : tree.next_leaf_index.val = 0
    · obtain ⟨cap, hCapOk, _⟩ := spec_result capacity3
      obtain ⟨empty', hEmpty'Ok, _, hEmptyAt'⟩ := emptyNode_pool_eq_emptyAt3
      have hESame : empty' = EmptyTable := Result.ok_injective (hEmpty'Ok.symm.trans pair_table_image3)
      subst hESame
      have hIdx0 : tree.next_leaf_index = 0#u64 := UScalar.eq_of_val_eq (by simpa using hZero)
      have hNil : leaves = [] := List.eq_nil_of_length_eq_zero (by have := hValid.1; dsimp [toIncrTree] at this; omega)
      have hRootEq : tree.root = emptyAt3 EmptyTable 20 := by
        have hr : tree.root = subtreeAt poolCompress poolEmptyLeaf 20 0 leaves := hValid.2.2.1
        rw [hr, hNil, subtreeAt_nil, hEmptyAt' 20 (le_refl 20)]
      unfold aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
      rw [hCapOk, bind_ok]
      have hNotGt : ¬ tree.next_leaf_index > cap := by scalar_tac
      rw [if_neg hNotGt, AspisRefine.PoolHash3.validate_shape3 tree.next_leaf_index tree.frontier EmptyTable hShape]
      simp only [bind_ok, ↓reduceIte, hIdx0]
      unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
      rw [AspisRefine.PoolHash3.empty_read_level3 EmptyTable 20#usize (by scalar_tac), bind_ok, hRootEq]
      simp only [UScalar.ofNatCore_val_eq]
      rw [AspisRefine.PoolHash3.field_array_ne_self3]
      simp
    · have hLt : tree.next_leaf_index.val < 2 ^ 20 := by omega
      obtain ⟨_, hFrontC⟩ := canonical_of_incrTreeValid tree leaves hValid hLeavesCanon
      obtain ⟨empty', hEmpty'Ok, hEmpty'C, hEmptyAt'⟩ := emptyNode_pool_eq_emptyAt3
      have hESame : empty' = EmptyTable := Result.ok_injective (hEmpty'Ok.symm.trans pair_table_image3)
      subst hESame
      obtain ⟨_, hRec, rootRec, hRootRecEq, _⟩ := spec_result
        (reconstruct3 tree EmptyTable 0#usize hLt (by scalar_tac) hFrontC hEmpty'C)
      rw [hRootRecEq] at hRec
      have hRecUnfold := hRec
      unfold aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level at hRecUnfold
      obtain ⟨cap, hCapOk, _⟩ := spec_result capacity3
      rw [hCapOk, bind_ok] at hRecUnfold
      have hNotGe : ¬ tree.next_leaf_index ≥ cap := by scalar_tac
      rw [if_neg hNotGe] at hRecUnfold
      have hNotGtDepth : ¬ (0#usize) > aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH := by
        unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH; scalar_tac
      rw [if_neg hNotGtDepth] at hRecUnfold
      rw [AspisRefine.PoolHash3.empty_read_level3 EmptyTable 0#usize (by scalar_tac), bind_ok] at hRecUnfold
      obtain ⟨rootRec', hLoop, hRecUnfold⟩ := bind_ok_inv _ _ _ hRecUnfold
      have hEq1 : rootRec' = rootRec := core.result.Result.Ok.inj (Result.ok_injective hRecUnfold)
      rw [hEq1] at hLoop
      unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH at hLoop
      simp only [UScalar.ofNatCore_val_eq] at hLoop
      have hLoopEq := reconstruct_loop_eq_depositReconstructLoop tree.next_leaf_index tree.frontier
        0#usize (by scalar_tac) (emptyAt3 EmptyTable 0) rootRec hLoop
      have hZeroEq := depositReconstructLoop_from_zero_eq_root poolCompress poolEmptyLeaf (toIncrTree tree) leaves hValid hLt
      have hRootSame : rootRec = tree.root := by
        rw [hLoopEq, ← hEmptyAt' 0 (by omega)]
        exact hZeroEq
      rw [hRootSame] at hRec
      exact AspisRefine.PoolHash3.validate_reconstructed3 tree.next_leaf_index tree.root tree.frontier EmptyTable
        (by omega) hLt hShape hRec

/-- Complete terminal lane roundtrip: if `encode_lane_from_authenticated_result_v1 nextLane = .ok (.Ok img)`
with `nextLane.tree.next_leaf_index ≠ 0#u64` and `IncrTreeValid ... (leaves ++ [leaf])`, then
`decode_pool_v1_pair_forest_lane_state_v1 (Array.to_slice img) EmptyTable = .ok (.Ok nextLane)`! -/
theorem encode_lane_authenticated_decode_roundtrip
    (nextLane : Lane12) (img : Array U8 768#usize) (leaves : List Digest12)
    (hNonzeroIdx : nextLane.tree.next_leaf_index ≠ 0#u64)
    (hValid : IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree nextLane.tree) leaves)
    (hLeavesCanon : ∀ x ∈ leaves, CanonicalWords11 x)
    (hEnc : pair_forest.encode_lane_from_authenticated_result_v1 nextLane = .ok (.Ok img)) :
    aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
      (Array.to_slice img) EmptyTable = .ok (.Ok nextLane) := by
  obtain ⟨hImgEq, hLidLt, hMasterNz, hIdxBound⟩ :=
    encode_lane_from_authenticated_eq_laneBytes3 nextLane img hNonzeroIdx hEnc
  subst hImgEq
  obtain ⟨hRC, hFC⟩ := canonical_of_incrTreeValid nextLane.tree leaves hValid hLeavesCanon
  have hValTree := validate_with_empty_roots_of_incrTreeValid nextLane.tree leaves hValid hLeavesCanon
  exact lane_decode3 nextLane.master nextLane.lane_id nextLane.bump nextLane.tree EmptyTable
    hMasterNz hLidLt hIdxBound hRC hFC hValTree

/-! ## 4. Non-Overwriting / Freshness Guards for Master & Lanes -/

/-- Any Pool-owned account with at least one nonzero byte (`PoolNonzeroAccount`) is REJECTED by
`processor.plan_fresh_program_pda`! -/
theorem plan_fresh_program_pda_rejects_nonzero
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (pool expected : solana_pubkey.Pubkey)
    (account : solana_account_info.AccountInfo) (exactBytes : Usize)
    (hOwn : account.owner = (before account.key).copied_owner)
    (hData : cellBytes account.data = (before account.key).copied_data.deref)
    (hNonzero : PoolNonzeroAccount pool before account.key)
    (prep : processor.FreshPdaPreparationV1)
    (hPlan : processor.plan_fresh_program_pda account pool expected exactBytes = .ok (.Ok prep)) :
    False := by
  have hNotNz := fresh_pda_not_pool_nonzero eqRow cellBytes carried before pool account hOwn hData
    expected exactBytes prep hPlan
  exact hNotNz hNonzero

/-- Extract `account.key = expected` from `processor.plan_fresh_program_pda`. -/
theorem plan_fresh_program_pda_key_eq
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (account : solana_account_info.AccountInfo)
    (pool expected : solana_pubkey.Pubkey) (exactBytes : Usize)
    (prep : processor.FreshPdaPreparationV1)
    (hPlan : processor.plan_fresh_program_pda account pool expected exactBytes = .ok (.Ok prep)) :
    account.key = expected := by
  unfold processor.plan_fresh_program_pda at hPlan
  obtain ⟨b, hb, hPlan⟩ := bind_ok_inv _ _ _ hPlan
  cases b with
  | true =>
    obtain ⟨pe, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan; simp at hPlan
  | false =>
    unfold core.cmp.PartialEq.ne.trait_default at hb
    change (do let x ← solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq account.key expected; Result.ok (!x)) = .ok false at hb
    rw [eqRow account.key expected, bind_tc_ok] at hb
    have hDec : decide (account.key = expected) = true := by
      have := Result.ok_injective hb
      cases hd : decide (account.key = expected) <;> simp_all
    exact of_decide_eq_true hDec


private theorem usize_add1_val (k : Usize) (hk : k.val < 384) :
    (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 := by
  have hSz : 384 < UScalar.size UScalarTy.Usize := by simpa [Usize.size] using (384#usize).hSize
  have h1 : (1#usize).val = 1 := rfl
  rw [Usize.wrapping_add_val_eq, h1, Nat.mod_eq_of_lt (by omega)]

private theorem usize_mul8_val (k : Usize) (hk : k.val < 8) :
    (Std.Usize.wrapping_mul 8#usize k).val = 8 * k.val := by
  have hSz : 384 < UScalar.size UScalarTy.Usize := by simpa [Usize.size] using (384#usize).hSize
  have h8 : (8#usize).val = 8 := rfl
  rw [Usize.wrapping_mul_val_eq, h8, Nat.mod_eq_of_lt (by omega)]

private theorem keys_repeat_loop_false_ne
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keys : Array solana_pubkey.Pubkey 20#usize) (count left right : Usize)
    (hCnt : count.val ≤ 20) (hLBound : left.val ≤ count.val)
    (hRBound : right.val ≤ count.val + 1) (hLR : left.val < right.val)
    (hLoop : processor.keys_repeat_loop keys count false left right = .ok false)
    (l r : Nat) (hLeftLe : left.val ≤ l) (hLt : l < r) (hRCnt : r < count.val)
    (hRightLe : l = left.val → right.val ≤ r) :
    keys.val[l]'(by simp; omega) ≠ keys.val[r]'(by simp; omega) := by
  unfold processor.keys_repeat_loop at hLoop
  rw [loop.eq_1] at hLoop
  obtain ⟨cfStep, hBody, hCont⟩ := bind_ok_inv _ _ _ hLoop
  unfold processor.keys_repeat_loop.body at hBody
  simp only [Bool.false_eq_true, ↓reduceIte] at hBody
  have hLeftLtCnt : left < count := by scalar_tac
  rw [if_pos hLeftLtCnt] at hBody
  have hSz20 : 20 < Usize.size := by simpa using (20#usize).hSize
  by_cases hRC : right.val < count.val
  · have hRightLtCnt : right < count := by scalar_tac
    rw [if_pos hRightLtCnt] at hBody
    have hReadL : Array.index_usize keys left = .ok (keys.val[left.val]'(by simp; omega)) := by
      simp [Array.index_usize, show left.val < 20 by omega]
    have hReadR : Array.index_usize keys right = .ok (keys.val[right.val]'(by simp; omega)) := by
      simp [Array.index_usize, show right.val < 20 by omega]
    rw [hReadL, bind_ok, hReadR, bind_ok, eqRow, bind_ok] at hBody
    simp only [lift, bind_ok] at hBody
    have hStepEq := Result.ok_injective hBody
    subst hStepEq
    cases hDec : decide (keys.val[left.val]'(by simp; omega) = keys.val[right.val]'(by simp; omega)) with
    | true =>
      rw [hDec] at hCont
      dsimp only at hCont
      -- `keys_repeat_loop ... true ...` immediately returns `done true`, contradicting `.ok false`!
      rw [loop.eq_1] at hCont
      obtain ⟨cf2, hb2, hc2⟩ := bind_ok_inv _ _ _ hCont
      unfold processor.keys_repeat_loop.body at hb2
      simp only [↓reduceIte] at hb2
      have := Result.ok_injective hb2; subst this; simp at hc2
    | false =>
      rw [hDec] at hCont
      by_cases hMatch : l = left.val ∧ r = right.val
      · rcases hMatch with ⟨rfl, rfl⟩
        exact of_decide_eq_false hDec
      · have hR1 : (Std.Usize.wrapping_add right 1#usize).val = right.val + 1 :=
          usize_add1_val right (by omega)
        exact keys_repeat_loop_false_ne eqRow keys count left (Std.Usize.wrapping_add right 1#usize)
          hCnt hLBound (by omega) (by omega) hCont l r hLeftLe hLt hRCnt (fun hEqL => by
            have hGe := hRightLe hEqL
            have hNeR : r ≠ right.val := fun hEqR => hMatch ⟨hEqL, hEqR⟩
            omega)
  · have hNotRLt : ¬ right < count := by scalar_tac
    rw [if_neg hNotRLt] at hBody
    simp only [lift, bind_ok] at hBody
    have hStepEq := Result.ok_injective hBody
    subst hStepEq
    have hL1 : (Std.Usize.wrapping_add left 1#usize).val = left.val + 1 :=
      usize_add1_val left (by omega)
    have hR1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add left 1#usize) 1#usize).val = left.val + 2 := by
      rw [usize_add1_val _ (by omega), hL1]
    have hNeL : l ≠ left.val := fun hEq => by have := hRightLe hEq; omega
    exact keys_repeat_loop_false_ne eqRow keys count (Std.Usize.wrapping_add left 1#usize)
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add left 1#usize) 1#usize)
      hCnt (by omega) (by omega) (by omega) hCont l r (by omega) hLt hRCnt (fun hEq => by omega)
termination_by (21 - left.val) * 22 + (21 - right.val)
decreasing_by
  · have hR1 : (Std.Usize.wrapping_add right 1#usize).val = right.val + 1 :=
      usize_add1_val right (by omega)
    rw [hR1]; omega
  · have hL1 : (Std.Usize.wrapping_add left 1#usize).val = left.val + 1 :=
      usize_add1_val left (by omega)
    have hR1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add left 1#usize) 1#usize).val = left.val + 2 := by
      rw [usize_add1_val _ (by omega), hL1]
    rw [hL1, hR1]; omega

/-- Extract pairwise distinct keys for indices `< 9` (master + 8 lanes) from
`processor.require_unique_accounts accounts = .ok (.Ok ())`! -/
theorem require_unique_accounts_ne
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (hUniq : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (i j : Usize) (hi9 : i.val < 9) (hj9 : j.val < 9)
    (ai aj : solana_account_info.AccountInfo)
    (hi : Slice.index_usize accounts i = .ok ai)
    (hj : Slice.index_usize accounts j = .ok aj)
    (hNeIdx : i ≠ j) :
    ai.key ≠ aj.key := by
  have hLenOfIdx : ∀ (x : Usize) (ax : solana_account_info.AccountInfo),
      Slice.index_usize accounts x = .ok ax → x.val < accounts.val.length := by
    intro x ax hx
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hx
    cases hq : accounts.val[x.val]? with
    | none => rw [hq] at hx; simp at hx
    | some _ => exact (List.getElem?_eq_some_iff.mp hq).1
  have hILt : i.val < accounts.val.length := hLenOfIdx i ai hi
  have hJLt : j.val < accounts.val.length := hLenOfIdx j aj hj
  have hKeyOf : ∀ (x : Usize) (ax : solana_account_info.AccountInfo) (p : solana_pubkey.Pubkey),
      Slice.index_usize accounts x = .ok ax →
      processor.account_key_or_zero accounts x = .ok p → p = ax.key := by
    intro x ax p hIdx hK
    have hXLen := hLenOfIdx x ax hIdx
    unfold processor.account_key_or_zero at hK
    have hLtLen : x < Slice.len accounts := by
      simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq]; exact hXLen
    rw [if_pos hLtLen, hIdx, bind_ok] at hK
    exact (Result.ok_injective hK).symm
  unfold processor.require_unique_accounts processor.UNIQUE_ACCOUNTS_MAX at hUniq
  dsimp only at hUniq
  split at hUniq; · simp at hUniq
  rename_i hCntLe
  have hCnt20 : (Slice.len accounts).val ≤ 20 := by
    simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq] at hCntLe; omega
  obtain ⟨p0, hp0, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p1, hp1, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p2, hp2, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p3, hp3, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p4, hp4, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p5, hp5, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p6, hp6, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p7, hp7, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p8, hp8, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p9, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p10, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p11, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p12, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p13, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p14, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p15, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p16, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p17, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p18, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p19, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨bRep, hRep, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  cases bRep with
  | true => simp at hUniq
  | false =>
    let arr := Array.make 20#usize [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19]
    have hArrAt : ∀ (x : Usize) (hx9 : x.val < 9) (ax : solana_account_info.AccountInfo),
        Slice.index_usize accounts x = .ok ax → arr.val[x.val]'(by simp [arr]; omega) = ax.key := by
      intro x hx9 ax hIdx
      have hxv : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨
          x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 := by omega
      rcases hxv with h | h | h | h | h | h | h | h | h
      · have hx : x = 0#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 0#usize ax p0 hIdx hp0
      · have hx : x = 1#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 1#usize ax p1 hIdx hp1
      · have hx : x = 2#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 2#usize ax p2 hIdx hp2
      · have hx : x = 3#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 3#usize ax p3 hIdx hp3
      · have hx : x = 4#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 4#usize ax p4 hIdx hp4
      · have hx : x = 5#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 5#usize ax p5 hIdx hp5
      · have hx : x = 6#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 6#usize ax p6 hIdx hp6
      · have hx : x = 7#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 7#usize ax p7 hIdx hp7
      · have hx : x = 8#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 8#usize ax p8 hIdx hp8
    have hNeVal : i.val ≠ j.val := fun h => hNeIdx (UScalar.eq_of_val_eq h)
    have hCntEq : (Slice.len accounts).val = accounts.val.length := by simp [Slice.len]
    have hAtI := hArrAt i hi9 ai hi
    have hAtJ := hArrAt j hj9 aj hj
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    rcases Nat.lt_or_gt_of_ne hNeVal with hlt | hgt
    · have hNe := keys_repeat_loop_false_ne eqRow arr (Slice.len accounts) 0#usize 1#usize
        hCnt20 (by omega) (by rw [hCntEq]; omega) (by omega) hRep i.val j.val
        (by omega) hlt (by rw [hCntEq]; exact hJLt) (fun h0 => by omega)
      rw [hAtI, hAtJ] at hNe; exact hNe
    · have hNe := keys_repeat_loop_false_ne eqRow arr (Slice.len accounts) 0#usize 1#usize
        hCnt20 (by omega) (by rw [hCntEq]; omega) (by omega) hRep j.val i.val
        (by omega) hgt (by rw [hCntEq]; exact hILt) (fun h0 => by omega)
      rw [hAtI, hAtJ] at hNe; exact Ne.symm hNe

private theorem encode_master_loop_magic
    (seqs : Array U64 8#usize) (k : Usize) (hk : k.val ≤ 8) (a a' : Array U8 384#usize)
    (hP : a.val[0]? = some 65#u8 ∧ a.val[2]? = some 77#u8)
    (hL : aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1_loop
      ⟨⟨Array.to_slice seqs, k.val⟩, k⟩ a = .ok a') :
    a'.val[0]? = some 65#u8 ∧ a'.val[2]? = some 77#u8 := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1_loop at hL
  rw [loop.eq_1] at hL
  obtain ⟨cfStep, hBody, hCont⟩ := bind_ok_inv _ _ _ hL
  unfold aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1_loop.body at hBody
  dsimp only at hBody
  by_cases hlt : k.val < 8
  · have hK1Val : (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 := usize_add1_val k (by omega)
    have hNext : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter U64) ⟨⟨Array.to_slice seqs, k.val⟩, k⟩ =
        .ok (some (k, seqs.val[k.val]'(by simp; omega)),
          ⟨⟨Array.to_slice seqs, k.val + 1⟩, Std.Usize.wrapping_add k 1#usize⟩) := by
      have hAdd : (k + 1#usize : Result Usize) = .ok (Std.Usize.wrapping_add k 1#usize) := by
        change UScalar.add k 1#usize = _
        unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
        have hB : k.val + 1 < 2 ^ System.Platform.numBits := by scalar_tac
        simp [hB, Result.ofOption]
        apply UScalar.eq_of_val_eq
        exact hK1Val.symm
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, Array.to_slice, hlt, hAdd, bind_ok]
    rw [hNext, bind_ok] at hBody
    simp only [lift, bind_ok] at hBody
    have hMul : (Std.Usize.wrapping_mul 8#usize k).val = 8 * k.val := usize_mul8_val k hlt
    have hStart : (Std.Usize.wrapping_add
        aspis_statement.pool_v1.pair_forest_accounts.MASTER_LAST_SEQUENCES_OFFSET
        (Std.Usize.wrapping_mul 8#usize k)).val = 320 + 8 * k.val := by
      unfold aspis_statement.pool_v1.pair_forest_accounts.MASTER_LAST_SEQUENCES_OFFSET
      have hSz : 384 < UScalar.size UScalarTy.Usize := by simpa [Usize.size] using (384#usize).hSize
      have h320 : (320#usize).val = 320 := rfl
      rw [Usize.wrapping_add_val_eq, h320, hMul, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨⟨sl, back⟩, hIM, hBody⟩ := bind_ok_inv _ _ _ hBody
    obtain ⟨sl', hCpy, hBody⟩ := bind_ok_inv _ _ _ hBody
    have hStepEq := Result.ok_injective hBody
    subst hStepEq
    have hBack02 : (back sl').val[0]? = some 65#u8 ∧ (back sl').val[2]? = some 77#u8 := by
      simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
        core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hIM
      split at hIM
      · obtain ⟨__x, hX, hIM⟩ := bind_ok_inv _ _ _ hIM
        have hXEq := Result.ok_injective hX; subst hXEq
        have he := Result.ok_injective hIM
        have hBackVal : (back sl').val = List.setSlice! a.val
            (Std.Usize.wrapping_add aspis_statement.pool_v1.pair_forest_accounts.MASTER_LAST_SEQUENCES_OFFSET
              (Std.Usize.wrapping_mul 8#usize k)).val sl'.val := by
          cases he
          simp [Array.from_slice, Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
        have hSetPres : ∀ (idx : Nat), idx < 320 →
            (List.setSlice! a.val (320 + 8 * k.val) sl'.val)[idx]? = a.val[idx]? := by
          intro idx hIdx
          simp only [List.setSlice!, List.append_assoc, List.getElem?_append]
          have hALen : a.val.length = 384 := by simpa using a.property
          have hTakeLen : (a.val.take (320 + 8 * k.val)).length = 320 + 8 * k.val := by
            rw [List.length_take, hALen]; omega
          rw [if_pos (by omega), List.getElem?_take, if_pos (by omega)]
        rw [hBackVal, hStart]
        exact ⟨(hSetPres 0 (by omega)).trans hP.1, (hSetPres 2 (by omega)).trans hP.2⟩
      · obtain ⟨_, hFail, _⟩ := bind_ok_inv _ _ _ hIM
        exact False.elim (fail_not_ok hFail)
    have hIterEq : (⟨⟨Array.to_slice seqs, k.val + 1⟩, Std.Usize.wrapping_add k 1#usize⟩ :
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U64)) =
        ⟨⟨Array.to_slice seqs, (Std.Usize.wrapping_add k 1#usize).val⟩, Std.Usize.wrapping_add k 1#usize⟩ := by
      rw [hK1Val]
    rw [hIterEq] at hCont
    exact encode_master_loop_magic seqs (Std.Usize.wrapping_add k 1#usize) (by omega) (back sl') a' hBack02 hCont
  · have hDone : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter U64) ⟨⟨Array.to_slice seqs, k.val⟩, k⟩ =
        .ok (none, ⟨⟨Array.to_slice seqs, k.val⟩, k⟩) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, Array.to_slice, hlt]
    rw [hDone, bind_ok] at hBody
    have hStepEq := Result.ok_injective hBody
    subst hStepEq
    rw [← Result.ok_injective hCont]; exact hP
termination_by 8 - k.val
decreasing_by
  have hK1 : (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 := usize_add1_val k (by omega)
  omega

private theorem array384_update_ge4_pres (a a' : Array U8 384#usize) (idx : Usize) (b : U8)
    (hGe : 4 ≤ idx.val) (hUpd : Array.update a idx b = .ok a')
    (hP : a.val[0]? = some 65#u8 ∧ a.val[2]? = some 77#u8) :
    a'.val[0]? = some 65#u8 ∧ a'.val[2]? = some 77#u8 := by
  have hEq : a' = Aeneas.Std.Array.set a idx b := by
    unfold Array.update at hUpd
    split at hUpd
    · simp at hUpd
    · exact (Result.ok_injective hUpd).symm
  subst hEq
  exact ⟨by rw [Array.set_val_eq, List.getElem?_set_ne (by omega : idx.val ≠ 0)]; exact hP.1,
         by rw [Array.set_val_eq, List.getElem?_set_ne (by omega : idx.val ≠ 2)]; exact hP.2⟩

private theorem array384_range_copy_ge4_pres (a : Array U8 384#usize) (lo hi : Usize)
    (sl sl' : Slice U8) (back : Slice U8 → Array U8 384#usize)
    (hGe : 4 ≤ lo.val)
    (hIM : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) a { start := lo, «end» := hi } = .ok (sl, back))
    (hP : a.val[0]? = some 65#u8 ∧ a.val[2]? = some 77#u8) :
    (back sl').val[0]? = some 65#u8 ∧ (back sl').val[2]? = some 77#u8 := by
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hIM
  split at hIM
  · rename_i hRng
    obtain ⟨__x, hX, hIM⟩ := bind_ok_inv _ _ _ hIM
    have hXEq := Result.ok_injective hX; subst hXEq
    have he := Result.ok_injective hIM
    have hBackVal : (back sl').val = List.setSlice! a.val lo.val sl'.val := by
      cases he
      simp [Array.from_slice, Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
    have hPres : ∀ idx < 4, (List.setSlice! a.val lo.val sl'.val)[idx]? = a.val[idx]? := by
      intro idx hIdx
      simp only [List.setSlice!, List.append_assoc, List.getElem?_append]
      have hTakeLen : (a.val.take lo.val).length = min lo.val a.val.length := List.length_take
      have hALen : a.val.length = 384 := by simpa using a.property
      have hSlLen : a.to_slice.length = 384 := by simp [Array.to_slice, Slice.length]
      have hLoHi : lo.val ≤ hi.val := by simpa [UScalar.le_equiv] using hRng.1
      have hHiLe : hi.val ≤ 384 := by rw [← hSlLen]; exact hRng.2
      have hLoLe : lo.val ≤ 384 := by omega
      rw [if_pos (by omega), List.getElem?_take, if_pos (by omega)]
    rw [hBackVal]
    exact ⟨(hPres 0 (by omega)).trans hP.1, (hPres 2 (by omega)).trans hP.2⟩
  · obtain ⟨_, hFail, _⟩ := bind_ok_inv _ _ _ hIM
    exact False.elim (fail_not_ok hFail)

/-- For ANY `PoolV1PairForestMasterV1`, `encode_pool_v1_pair_forest_master_v1` emits a 384 B array
whose byte 0 is `65#u8` (`'A' ≠ 0`) and byte 2 is `77#u8` (`'M'`). Works for BOTH mutable and
immutable verifier policy modes and ANY `last_checkpoint_lane_sequences`. -/
theorem encode_master_magic
    (m : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (img : Array U8 384#usize)
    (hEnc : aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 m = .ok (.Ok img)) :
    HasNonzeroByte (Array.to_slice img).val ∧ (Array.to_slice img).val[2]? = some 77#u8 := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 at hEnc
  obtain ⟨rV, _, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨cfV, _, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  cases cfV with | Break res => exact False.elim (from_residual_not_ok _ _ _ hEnc) | Continue _ =>
  simp only [lift, bind_ok,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
    aspis_statement.pool_v1.pair_forest_accounts.MASTER_NEXT_CHECKPOINT_OFFSET,
    aspis_statement.pool_v1.pair_forest_accounts.MASTER_INITIALIZED_MASK_OFFSET,
    aspis_statement.pool_v1.pair_forest_accounts.MASTER_HAS_CHECKPOINT_OFFSET,
    aspis_statement.pool_v1.pair_forest_accounts.MASTER_IDENTITY_OFFSET,
    binding_success3, policy_offset3, cast8_3] at hEnc
  obtain ⟨⟨s0, b0⟩, hs0, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨s2, hs2, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨o2, ho2, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨o3, ho3, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨o4, ho4, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨o5, ho5, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨⟨s3, b1⟩, hs3, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨s5, hs5, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨⟨s6, b2⟩, hs6, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨s8, hs8, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨o8, ho8, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨o9, ho9, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨⟨s9, b3⟩, hs9, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨idB, _, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨s11, hs11, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨⟨s12, b4⟩, hs12, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨rP, _, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨rP1, _, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  obtain ⟨cfP, _, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  cases cfP with | Break res => exact False.elim (from_residual_not_ok _ _ _ hEnc) | Continue polB =>
  obtain ⟨s14, hs14, hEnc⟩ := bind_ok_inv _ _ _ hEnc
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok] at hEnc
  obtain ⟨out', hL, hRet⟩ := bind_ok_inv _ _ _ hEnc
  have hOutEq : out' = img := core.result.Result.Ok.inj (Result.ok_injective hRet)
  rw [hOutEq] at hL
  have hInit02 : (b0 s2).val[0]? = some 65#u8 ∧ (b0 s2).val[2]? = some 77#u8 := by
    have hs2Eq : s2 = Array.to_slice aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC := by
      unfold core.slice.Slice.copy_from_slice at hs2
      split at hs2
      · exact (Result.ok_injective hs2).symm
      · simp at hs2
    subst hs2Eq
    generalize hz : Array.repeat 384#usize 0#u8 = z384 at hs0
    clear hz
    simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at hs0
    split at hs0
    · obtain ⟨__x, hX, hs0⟩ := bind_ok_inv _ _ _ hs0
      have hXEq := Result.ok_injective hX; subst hXEq
      have he := Result.ok_injective hs0
      have hb0Val : (b0 (Array.to_slice aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC)).val =
          List.setSlice! z384.val 0
            (Array.to_slice aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC).val := by
        cases he
        simp [Array.from_slice, Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
      rw [hb0Val]
      have hMagicVal : (Array.to_slice aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC).val =
          [65#u8, 83#u8, 77#u8, 56#u8] := by
        simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse,
          aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC, Array.make]
      have hRepLen : z384.val.length = 384 := by simpa using z384.property
      rw [hMagicVal]
      simp only [List.setSlice!, List.take_zero, List.nil_append, hRepLen, Nat.sub_zero]
      have hMin4 : min ([65#u8, 83#u8, 77#u8, 56#u8] : List U8).length 384 = 4 := by decide
      rw [hMin4]
      constructor <;> simp
    · obtain ⟨_, hFail, _⟩ := bind_ok_inv _ _ _ hs0
      exact False.elim (fail_not_ok hFail)
  have h2 := array384_update_ge4_pres _ _ _ _ (by scalar_tac) ho2 hInit02
  have h3 := array384_update_ge4_pres _ _ _ _ (by scalar_tac) ho3 h2
  have h4 := array384_update_ge4_pres _ _ _ _ (by scalar_tac) ho4 h3
  have h5 := array384_update_ge4_pres _ _ _ _ (by scalar_tac) ho5 h4
  have h6 := array384_range_copy_ge4_pres _ _ _ _ s5 _ (by scalar_tac) hs3 h5
  have h7 := array384_range_copy_ge4_pres _ _ _ _ s8 _ (by scalar_tac) hs6 h6
  have h8 := array384_update_ge4_pres _ _ _ _ (by scalar_tac) ho8 h7
  have h9 := array384_update_ge4_pres _ _ _ _ (by scalar_tac) ho9 h8
  have h10 := array384_range_copy_ge4_pres _ _ _ _ s11 _ (by scalar_tac) hs9 h9
  have h11 := array384_range_copy_ge4_pres _ _ _ _ s14 _ (by scalar_tac) hs12 h10
  have h02 := encode_master_loop_magic m.last_checkpoint_lane_sequences 0#usize (by scalar_tac) (b4 s14) img h11 hL
  have hSliceVal : (Array.to_slice img).val = img.val := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  rw [hSliceVal]
  exact ⟨⟨65#u8, List.mem_of_getElem? h02.1, by decide⟩, h02.2⟩

/-- `forest_master_image_box_v1` produces a 384 B master image with byte 0 = `65#u8` (`≠ 0`)
and byte 2 = `77#u8` (`'M'`). -/
theorem forest_master_image_magic
    (expM : solana_pubkey.Pubkey) (init : state.PoolInitializationV1) (bump : U8)
    (img : Array U8 384#usize)
    (h : pair_forest.forest_master_image_box_v1 expM init bump = .ok (.Ok img)) :
    HasNonzeroByte (Array.to_slice img).val ∧ (Array.to_slice img).val[2]? = some 77#u8 := by
  unfold pair_forest.forest_master_image_box_v1 at h
  obtain ⟨mBytes, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r, hEnc, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r1, hM1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, hCf, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break res => exact False.elim (from_residual_not_ok _ _ _ h)
  | Continue val =>
    have hValEq := core.result.Result.Ok.inj (Result.ok_injective h)
    subst hValEq
    have hR1Ok := try_branch_continue_inv r1 val hCf
    have hROk := map_err_ok_inv _ r () val (hM1.trans (congrArg Result.ok hR1Ok))
    subst hROk
    exact encode_master_magic _ val hEnc

private theorem digest_is_canonical_loop_lp (d : Digest12) (k : Usize) (hk : k.val ≤ 8)
    (hL : aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop d k = .ok true)
    (j : Nat) (hjK : k.val ≤ j) (hj8 : j < 8) :
    (d.val[j]'(by simp; omega)).val < 2147483647 := by
  unfold aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop at hL
  rw [loop.eq_1] at hL
  obtain ⟨cfStep, hBody, hCont⟩ := bind_ok_inv _ _ _ hL
  unfold aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop.body at hBody
  have hLt8 : k.val < 8 := by omega
  have hLtU : k < 8#usize := by scalar_tac
  simp only [lift, bind_ok] at hBody
  have hLen8 : Slice.len (Array.to_slice d) = 8#usize := by
    apply UScalar.eq_of_val_eq; simp
  rw [hLen8, if_pos hLtU] at hBody
  have hRead : Array.index_usize d k = .ok (d.val[k.val]'(by simp; omega)) := by
    simp [Array.index_usize, hLt8]
  rw [hRead, bind_ok] at hBody
  split at hBody
  · have hStepEq := Result.ok_injective hBody; subst hStepEq
    exact Bool.noConfusion (Result.ok_injective hCont)
  · rename_i hWordLt
    have hStepEq := Result.ok_injective hBody; subst hStepEq
    by_cases he : j = k.val
    · subst he
      unfold aspis_core.field.P at hWordLt
      simp only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq] at hWordLt
      omega
    · have hNext : (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 := usize_add1_val k (by omega)
      exact digest_is_canonical_loop_lp d (Std.Usize.wrapping_add k 1#usize) (by omega) hCont j (by omega) hj8
termination_by 8 - k.val
decreasing_by
  have hNext : (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 := usize_add1_val k (by omega)
  omega

/-- Helper: `digest_is_canonical d = .ok true` implies `CanonicalWords11 d`. -/
theorem canonical_of_digest_is_canonical_lp (d : Digest12)
    (h : aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical d = .ok true) :
    CanonicalWords11 d := by
  unfold aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical at h
  have hAll := digest_is_canonical_loop_lp d 0#usize (by scalar_tac) h
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj8 : j < 8 := by simpa using hj
  exact hAll j (Nat.zero_le _) hj8

/-- `PoolV1PairLeafWitnessV1.leaf_digest w = .ok (.Ok leaf)` guarantees `CanonicalWords11 leaf`! -/
theorem leaf_digest_canonical
    (w : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1)
    (leaf : Digest12)
    (h : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest w = .ok (.Ok leaf)) :
    CanonicalWords11 leaf := by
  unfold aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest at h
  obtain ⟨rV, hVal, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, hCf, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break res => exact False.elim (from_residual_not_ok _ _ _ h)
  | Continue _ =>
    obtain ⟨a, hPar, hRet⟩ := bind_ok_inv _ _ _ h
    have hEq := core.result.Result.Ok.inj (Result.ok_injective hRet)
    rw [hEq] at hPar
    have hVOk := try_branch_continue_inv rV () hCf; subst hVOk
    unfold aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.validate at hVal
    obtain ⟨b1, hb1, hVal⟩ := bind_ok_inv _ _ _ hVal
    cases b1 with | false => simp at hVal | true =>
    obtain ⟨b2, hb2, _⟩ := bind_ok_inv _ _ _ hVal
    cases b2 with | false => simp at * | true =>
    have hc1 := canonical_of_digest_is_canonical_lp w.first_commitment hb1
    have hc2 := canonical_of_digest_is_canonical_lp w.second_commitment hb2
    obtain ⟨hOk, hC⟩ := poolCompress_spec w.first_commitment w.second_commitment hc1 hc2
    have hSame : leaf = poolCompress w.first_commitment w.second_commitment :=
      Result.ok_injective (hPar.symm.trans hOk)
    rw [hSame]; exact hC



/-! ## 4b. Write-Step Lane & Master Isolation Helpers (Exact `WriteDataPostState` / `poolWriteData`) -/

/-- A single `.WRITE` on `account` with `writeData` either touches `k ≠ account.key` (leaving `k`
unchanged) or touches `k = account.key` (preserving owner and, when `start = 0, stop = 768` and
post-state decodes as `ASL8`, setting post-data to `slice`). -/
theorem write_step_lane_effect
    (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (pool : solana_pubkey.Pubkey)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (slice : Slice U8)
    (s : PhysicalAccountState)
    (hLoHi : start.val ≤ stop.val)
    (hSub : stop.val - start.val = slice.val.length)
    (hInB : stop.val ≤ (s account.key).copied_data.deref.val.length)
    (hWrOk : account_write.write_account_data_v1 account start stop slice = .ok (.Ok ()))
    (k : solana_pubkey.Pubkey) (lane : Lane12)
    (hAfterOwn : (w account start stop slice s k).copied_owner = pool)
    (hAfterDec : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
      (w account start stop slice s k).copied_data.deref EmptyTable = .ok (.Ok lane)) :
    (k ≠ account.key ∧ (s k).copied_owner = pool ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
        (s k).copied_data.deref EmptyTable = .ok (.Ok lane)) ∨
    (k = account.key ∧ (s k).copied_owner = pool ∧
      (start = 0#usize ∧ stop = 768#usize →
        (w account start stop slice s k).copied_data.deref = slice)) := by
  have hwd := writeData account start stop slice s hLoHi hSub hInB hWrOk
  by_cases hk : k = account.key
  · subst hk
    right
    refine ⟨rfl, hwd.1.symm.trans hAfterOwn, fun ⟨hSt0, hSp768⟩ => ?_⟩
    subst hSt0; subst hSp768
    have hLenAfter := decode_lane_len_768 _ EmptyTable lane hAfterDec
    have hStopEq : (768#usize).val = slice.val.length := by simpa using hSub
    exact write_zero_exact_slice_of_len w writeData account 768#usize slice s hStopEq hInB hWrOk
      (hLenAfter.trans (by simpa using hStopEq))
  · left
    have hSame := hwd.2.2.2 k hk
    rw [hSame] at hAfterOwn hAfterDec
    exact ⟨hk, hAfterOwn, hAfterDec⟩

/-- A `0..stop` write whose `slice` has byte 2 `≠ 76#u8` (e.g., `ASM8` 77, `ASC8` 67, `ASPR` 80,
`ASNM` 78) can NEVER leave `account.key` decoding as `ASL8`! -/
theorem write_zero_non_lane_byte2_not_lane
    (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (account : solana_account_info.AccountInfo) (stop : Usize) (slice : Slice U8)
    (s : PhysicalAccountState)
    (hStopEq : stop.val = slice.val.length)
    (hInB : stop.val ≤ (s account.key).copied_data.deref.val.length)
    (hWrOk : account_write.write_account_data_v1 account 0#usize stop slice = .ok (.Ok ()))
    (hByte2 : ∃ b, slice.val[2]? = some b ∧ b ≠ 76#u8)
    (lane : Lane12)
    (hDec : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
      (w account 0#usize stop slice s account.key).copied_data.deref EmptyTable = .ok (.Ok lane)) :
    False := by
  rcases hByte2 with ⟨b, hb, hNe⟩
  have hOut2 := write_zero_byte2 w writeData account stop slice s b hStopEq hInB hWrOk hb
  have hL2 := decode_lane_byte2_76 _ EmptyTable lane hDec
  rw [hOut2] at hL2
  exact hNe (Option.some.inj hL2)

/-- A `0..stop` write whose `slice` has byte 2 `≠ 67#u8` (e.g., `ASM8` 77, `ASL8` 76, `ASPR` 80,
`ASNM` 78) can NEVER leave `account.key` decoding as `ASC8`! -/
theorem write_zero_non_checkpoint_byte2_not_checkpoint
    (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (account : solana_account_info.AccountInfo) (stop : Usize) (slice : Slice U8)
    (s : PhysicalAccountState)
    (hStopEq : stop.val = slice.val.length)
    (hInB : stop.val ≤ (s account.key).copied_data.deref.val.length)
    (hWrOk : account_write.write_account_data_v1 account 0#usize stop slice = .ok (.Ok ()))
    (hByte2 : ∃ b, slice.val[2]? = some b ∧ b ≠ 67#u8)
    (ck : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1)
    (hDec : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
      (w account 0#usize stop slice s account.key).copied_data.deref = .ok (.Ok ck)) :
    False := by
  rcases hByte2 with ⟨b, hb, hNe⟩
  have hOut2 := write_zero_byte2 w writeData account stop slice s b hStopEq hInB hWrOk hb
  have hC2 := decode_checkpoint_byte2_67 _ ck hDec
  rw [hOut2] at hC2
  exact hNe (Option.some.inj hC2)

/-- If `TryFromArrayCopySlice.try_from 32` + `Result.unwrap` succeeds with `a`, then `s = Array.to_slice a`. -/
theorem try_from_copy_slice_eq_to_slice (s : Slice U8)
    (r : core.result.Result (Array U8 32#usize) core.array.TryFromSliceError)
    (a : Array U8 32#usize)
    (hTry : core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s = .ok r)
    (hUnw : core.result.Result.unwrap core.fmt.DebugTryFromSliceError r = .ok a) :
    s = Array.to_slice a := by
  unfold core.array.TryFromArrayCopySlice.try_from at hTry
  by_cases hLen : s.length = (32#usize).val
  · simp only [hLen, ↓reduceDIte] at hTry
    have hR := Result.ok_injective hTry; subst hR
    have hA := Result.ok_injective hUnw; subst hA
    apply Slice.ext; simp [Array.to_slice]
  · simp only [hLen, ↓reduceDIte] at hTry
    have hR := Result.ok_injective hTry; subst hR
    simp [core.result.Result.unwrap] at hUnw

/-- Byte-level header signature of an `ASL8` lane account belonging to `masterBytes`:
length `768`, byte 2 = `'L'` (`76#u8`), and bytes `40..72` = `masterBytes`.
Both strict (`decode_pool_v1_pair_forest_lane_state_v1`) and invariant
(`decode_lane_bytes_from_program_invariant_v1`) lane decoders enforce `HasMasterLaneHeader`,
while every non-lane Pool write (`ASM8` 77, `ASC8` 67, `ASPR` 80, `ASNM` 78, `AppendOne` 8256 B,
zero-init 0) and every other Pool's lane (`maBytes ≠ masterBytes`) trivially fail it. -/
def HasMasterLaneHeader (masterBytes : Array U8 32#usize) (sl : Slice U8) : Prop :=
  sl.val.length = 768 ∧
  sl.val[2]? = some 76#u8 ∧
  AspisRefine.PoolHash2.rangeSlice2 sl 40#usize 72#usize = .ok (Array.to_slice masterBytes)

theorem hasMasterLaneHeader_nonzero (masterBytes : Array U8 32#usize) (sl : Slice U8)
    (h : HasMasterLaneHeader masterBytes sl) :
    HasNonzeroByte sl.val :=
  ⟨76#u8, List.mem_of_getElem? h.2.1, by decide⟩

theorem hasMasterLaneHeader_of_laneBytes3 (masterBytes : Array U8 32#usize) (lid bump : U8) (tree : Tree12) :
    HasMasterLaneHeader masterBytes (Array.to_slice (laneBytes3 masterBytes lid bump tree)) := by
  obtain ⟨_, _, _, _, _, _, hMaster, _, _, _⟩ := lane_parts3 masterBytes lid bump tree
  refine ⟨by simp, ?_, hMaster⟩
  simp [-List.reduceReplicate, laneBytes3, Array.to_slice,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC, Array.make]

theorem not_hasMasterLaneHeader_of_laneBytes3_ne
    (masterBytes maBytes : Array U8 32#usize) (lid bump : U8) (tree : Tree12)
    (hNe : maBytes ≠ masterBytes) :
    ¬ HasMasterLaneHeader masterBytes (Array.to_slice (laneBytes3 maBytes lid bump tree)) := by
  intro hHdr
  have hM := (lane_parts3 maBytes lid bump tree).2.2.2.2.2.2.1
  have hEqSlice := Result.ok_injective (hM.symm.trans hHdr.2.2)
  apply hNe
  apply Aeneas.Std.Array.ext
  have := congrArg Slice.val hEqSlice
  simpa [Array.to_slice] using this

theorem write_zero_non_lane_byte2_not_header
    (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (masterBytes : Array U8 32#usize)
    (account : solana_account_info.AccountInfo) (stop : Usize) (slice : Slice U8)
    (s : PhysicalAccountState)
    (hStopEq : stop.val = slice.val.length)
    (hInB : stop.val ≤ (s account.key).copied_data.deref.val.length)
    (hWrOk : account_write.write_account_data_v1 account 0#usize stop slice = .ok (.Ok ()))
    (hByte2 : ∃ b, slice.val[2]? = some b ∧ b ≠ 76#u8)
    (hHdr : HasMasterLaneHeader masterBytes (w account 0#usize stop slice s account.key).copied_data.deref) :
    False := by
  rcases hByte2 with ⟨b, hb, hNe⟩
  have hOut2 := write_zero_byte2 w writeData account stop slice s b hStopEq hInB hWrOk hb
  have hL2 := hHdr.2.1
  rw [hOut2] at hL2
  exact hNe (Option.some.inj hL2)

theorem hasMasterLaneHeader_of_decode_lane
    (bytes : Slice U8) (empty : EmptyRoots12) (lane : Lane12)
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 bytes empty = .ok (.Ok lane)) :
    HasMasterLaneHeader lane.master bytes := by
  have hLen := decode_lane_len_768 bytes empty lane h
  have hB2 := decode_lane_byte2_76 bytes empty lane h
  refine ⟨hLen, hB2, ?_⟩
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 at h
  dsimp only at h
  obtain ⟨iLen, hiLen, h⟩ := bind_ok_inv _ _ _ h
  have hiLen768 : iLen = 768#usize := Result.ok_injective (hiLen.symm.trans lane_bytes_const_768)
  subst hiLen768
  have hLenEq : (Slice.len bytes != 768#usize) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simpa [Slice.len] using hLen
  rw [hLenEq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨s, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  cases b with | true => simp at h | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨v4, _, h⟩ := bind_ok_inv _ _ _ h; split at h; · simp at h
  obtain ⟨lid, _, h⟩ := bind_ok_inv _ _ _ h; simp only [lift, bind_ok] at h; split at h; · simp at h
  obtain ⟨lc, _, h⟩ := bind_ok_inv _ _ _ h; split at h; · simp at h
  obtain ⟨td, _, h⟩ := bind_ok_inv _ _ _ h; split at h; · simp at h
  obtain ⟨fmt, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨fb, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨fs, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨bf, _, h⟩ := bind_ok_inv _ _ _ h
  cases bf with | true => simp at h | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨ms, hms, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ma, hma, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨mb, hmb, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨bz, _, h⟩ := bind_ok_inv _ _ _ h
  cases bz with | true => simp at h | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨rs, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨br, _, h⟩ := bind_ok_inv _ _ _ h
  cases br with | true => simp at h | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨ts, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨rt, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cft, _, h⟩ := bind_ok_inv _ _ _ h
  cases cft with | Break _ => exact False.elim (from_residual_not_ok _ _ _ h) | Continue tr =>
  obtain ⟨cap, _, h⟩ := bind_ok_inv _ _ _ h; split at h; · simp at h
  obtain ⟨bmp, _, h⟩ := bind_ok_inv _ _ _ h
  have he := core.result.Result.Ok.inj (Result.ok_injective h); subst he
  have hMsEq := try_from_copy_slice_eq_to_slice ms ma mb hma hmb
  simpa [AspisRefine.PoolHash2.rangeSlice2,
    aspis_statement.pool_v1.pair_forest_accounts.LANE_MASTER_OFFSET, hMsEq] using hms

private theorem ite_err_inv {α : Type} {c : Prop} [Decidable c]
    {e : error.PoolV1ProgramError}
    {t : Result (core.result.Result α solana_program_error.ProgramError)} {x : α}
    (h : (if c then do
            let pe ← core.convert.IntoFrom.into
              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError e
            Result.ok (core.result.Result.Err pe)
          else t) = .ok (.Ok x)) :
    ¬ c ∧ t = .ok (.Ok x) := by
  by_cases hc : c
  · rw [if_pos hc] at h
    obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h; simp at h
  · rw [if_neg hc] at h; exact ⟨hc, h⟩

/-- Extract `HasMasterLaneHeader`, `lane_id` at byte 5, and `bump` at byte 72 from
`decode_lane_bytes_from_program_invariant_v1` (used by `AS8C` checkpoint and `ASQ8` terminal). -/
theorem hasMasterLaneHeader_of_decode_lane_inv
    (bytes : Slice U8) (master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (expected_lane bump : U8) (lane : Lane12)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (h : pair_forest.decode_lane_bytes_from_program_invariant_v1 bytes master expected_lane bump = .ok (.Ok lane)) :
    HasMasterLaneHeader masterBytes bytes ∧
    Slice.index_usize bytes 5#usize = .ok expected_lane ∧
    Slice.index_usize bytes 72#usize = .ok bump := by
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at h
  dsimp only at h
  obtain ⟨iLen, hiLen, h⟩ := bind_ok_inv _ _ _ h
  have hiLen768 : iLen = 768#usize := Result.ok_injective (hiLen.symm.trans lane_bytes_const_768)
  subst hiLen768
  obtain ⟨hLenNe, h⟩ := ite_err_inv h
  have hLen : bytes.val.length = 768 := by
    have hF : (Slice.len bytes != 768#usize) = false := Bool.eq_false_iff.mpr hLenNe
    have hEq := bne_eq_false_iff_eq.mp hF
    have hV := congrArg UScalar.val hEq
    simpa [Slice.len] using hV
  obtain ⟨s, hs, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true => obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h; simp at h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hB2 : bytes.val[2]? = some 76#u8 := by
      have hTake := slice_eq_magic_take4 bytes s s1
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC hs hs1 hb
      have hAt2 : (bytes.val.take 4)[2]? = some 76#u8 := by
        rw [hTake]
        simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC]
      simpa [List.getElem?_take] using hAt2
    obtain ⟨i2, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, h⟩ := ite_err_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv _ _ _ h
    try simp only [lift, bind_ok] at h
    obtain ⟨_, h⟩ := ite_err_inv h
    obtain ⟨i5, _, h⟩ := bind_ok_inv _ _ _ h
    try simp only [lift, bind_ok] at h
    obtain ⟨_, h⟩ := ite_err_inv h
    obtain ⟨i7, _, h⟩ := bind_ok_inv _ _ _ h
    try simp only [lift, bind_ok] at h
    obtain ⟨_, h⟩ := ite_err_inv h
    obtain ⟨s1', _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨a, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s1a, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨b1, _, h⟩ := bind_ok_inv _ _ _ h
    cases b1 with | true => obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h; simp at h | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s2, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨b2, _, h⟩ := bind_ok_inv _ _ _ h
    cases b2 with | false => obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h; simp at h | true =>
    simp only [↓reduceIte] at h
    obtain ⟨s3, hs3, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨encM, hEncM, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨b3, _, h⟩ := bind_ok_inv _ _ _ h
    cases b3 with | true => obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h; simp at h | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨a2, ha2, h⟩ := bind_ok_inv _ _ _ h
    have ha2Eq : a2 = masterBytes := Result.ok_injective (ha2.symm.trans hMasterBytes)
    subst a2
    obtain ⟨b4, hb4, h⟩ := bind_ok_inv _ _ _ h
    cases b4 with | true => obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h; simp at h | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hEncEq : encM = masterBytes := by
      unfold core.array.equality.PartialEqArray.ne at hb4
      rw [AspisRefine.PoolHash3.byte_array_eq3] at hb4
      simp only [bind_tc_eq, bind_ok] at hb4
      have hF := Result.ok_injective hb4
      simp only [decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hF
      apply Aeneas.Std.Array.ext; exact hF
    subst encM
    obtain ⟨hI3NotNe, h⟩ := ite_err_inv h
    have hi3Eq : i3 = expected_lane := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hI3NotNe)
    subst hi3Eq
    obtain ⟨i9, hi9, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨hI9NotNe, _⟩ := ite_err_inv h
    have hi9Eq : i9 = bump := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hI9NotNe)
    subst hi9Eq
    have hS3Eq := try_from_copy_slice_eq_to_slice s3 r masterBytes hr hEncM
    exact ⟨⟨hLen, hB2, by simpa [AspisRefine.PoolHash2.rangeSlice2, hS3Eq] using hs3⟩, hi3, hi9⟩

/-- On a canonical `laneBytes3 masterBytes laneId bump tree` encoding any valid `IncrTreeValid`
(BOTH `next_leaf_index = 0` AND `next_leaf_index > 0`), `decode_lane_bytes_from_program_invariant_v1`
returns `.ok (.Ok ⟨bump, masterBytes, laneId, tree⟩)`!
Uses `AspisRefine.PoolHash4.invariant_frontier4` and `AspisRefine.PoolHash3.lane_parts3`. -/
theorem decode_lane_inv_on_laneBytes3
    (master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (laneId bump : U8) (tree : Tree12) (leaves : List Digest12)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (hMasterNz : masterBytes.val ≠ List.replicate 32 (0#u8))
    (hLidLt : laneId.val < 8)
    (hValid : IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree tree) leaves)
    (hLeavesCan : ∀ x ∈ leaves, CanonicalWords11 x) :
    pair_forest.decode_lane_bytes_from_program_invariant_v1
      (Array.to_slice (laneBytes3 masterBytes laneId bump tree)) master laneId bump =
      .ok (.Ok ⟨bump, masterBytes, laneId, tree⟩) := by
  obtain ⟨magic, version, lane, count, depth, format, masterRead, reserved, bumpRead, treeRead⟩ :=
    lane_parts3 masterBytes laneId bump tree
  obtain ⟨treeMagic, treeVersion, treeDepth, hash, encoding, index, root⟩ := tree_parts3 tree
  obtain ⟨hRC, hFC⟩ := canonical_of_incrTreeValid tree leaves hValid hLeavesCan
  have hShape := frontierShape12_of_incrTreeValid tree leaves hValid
  have hIdxLe : tree.next_leaf_index.val ≤ 1048576 := by
    have h1 := hValid.1; have h2 := hValid.2.1; simp [toIncrTree] at h1 h2; omega
  have loopOk := AspisRefine.PoolHash4.invariant_frontier4 tree EmptyTable pair_table_image3 hFC hShape
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1
  simp only [AspisRefine.BorrowFix12.array_len12, AspisRefine.BorrowFix12.lane_size12,
    bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false]
  simp only [magic, AspisRefine.PoolHash2.full_slice2, AspisRefine.PoolHash2.slice_ne_self2,
    bind_ok, Bool.false_eq_true, ite_false, version,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_VERSION, bne_self_eq_false]
  unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES
  simp only [lane, lift, bind_ok, AspisRefine.PoolHash3.lane_id_guard3 laneId hLidLt, ite_false,
    count, AspisRefine.PoolHash3.cast8_3, depth, AspisRefine.PoolHash3.cast20_3,
    bne_self_eq_false, Bool.false_eq_true]
  simp only [format, AspisRefine.PoolHash3.binding_success3, AspisRefine.PoolHash2.full_slice2,
    AspisRefine.PoolHash2.slice_ne_self2, bind_ok, Bool.false_eq_true, ite_false]
  have hResRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice (laneBytes3 masterBytes laneId bump tree)) { start := 73#usize, «end» := 80#usize } =
      .ok (Array.to_slice (AspisRefine.PoolHash3.zeroBytes3 7#usize)) := reserved
  have hMasterRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice (laneBytes3 masterBytes laneId bump tree)) { start := 40#usize, «end» := 72#usize } =
      .ok (Array.to_slice masterBytes) := masterRead
  simp only [hResRead, AspisRefine.PoolHash3.page_zero3, hMasterRead,
    AspisRefine.BorrowFix10.copy_array_slice10, core.result.Result.unwrap,
    AspisRefine.PoolHash3.nonzero_compare3 masterBytes hMasterNz, hMasterBytes,
    core.array.equality.PartialEqArray.ne, AspisRefine.PoolHash3.byte_array_eq3,
    decide_true, decide_false, Array.repeat_val, hMasterNz,
    bumpRead, bne_self_eq_false, lift, bind_ok, Bool.false_eq_true, ite_false, ite_true]
  simp only [treeRead, treeMagic, AspisRefine.PoolHash2.full_slice2, AspisRefine.PoolHash2.slice_ne_self2,
    bind_ok, Bool.false_eq_true, ite_false,
    treeVersion, aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_VERSION,
    treeDepth, AspisRefine.PoolHash3.cast20_3, bne_self_eq_false,
    hash, aspis_statement.pool_v1.format.POOL_V1_TREE_HASH_VERSION,
    encoding, aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, lift, bind_ok]
  simp only [index, AspisRefine.BorrowFix10.copy_array_slice10,
    u64_bytes_roundtrip, bind_ok, bind_tc_eq,
    pair_capacity_value3, AspisRefine.PoolHash3.lane_index_guard3 tree hIdxLe, ite_false,
    root, AspisRefine.PoolHash2.shared_array_slice2,
    AspisRefine.PoolHash2.decode_encoded2 tree.root hRC, loopOk,
    UScalar.ofNatCore_val_eq, hMasterNz, not_true_eq_false, decide_false, Bool.false_eq_true]
  change (if (0#u8) = 1#u8 then _ else if (0#u8) = 2#u8 then _ else _) = _
  simp only [show (0#u8 = 1#u8) = False by decide, show (0#u8 = 2#u8) = False by decide, ite_false]
  by_cases hZero : tree.next_leaf_index = 0#u64
  · rw [if_pos hZero, pair_table_image3, bind_ok]
    obtain ⟨empty', hEmpty'Ok, _, hEmptyAt'⟩ := emptyNode_pool_eq_emptyAt3
    have hESame : empty' = EmptyTable := Result.ok_injective (hEmpty'Ok.symm.trans pair_table_image3)
    subst hESame
    have hLeavesNil : leaves = [] := by
      have h1 := hValid.1; simp [toIncrTree, hZero] at h1; exact h1
    have hRootEq : tree.root = emptyAt3 EmptyTable 20 := by
      have hr : tree.root = subtreeAt poolCompress poolEmptyLeaf 20 0 leaves := hValid.2.2.1
      rw [hr, hLeavesNil, subtreeAt_nil, hEmptyAt' 20 (le_refl 20)]
    rw [AspisRefine.PoolHash3.empty_read_level3 EmptyTable 20#usize (by scalar_tac), bind_ok]
    simp only [UScalar.ofNatCore_val_eq, hRootEq, AspisRefine.PoolHash3.field_array_eq3,
      decide_true, not_true_eq_false, decide_false, bind_ok, Bool.false_eq_true, ite_false]
    rw [← hRootEq]
  · rw [if_neg hZero]

/-! ## 5. Leaf Provenance Events, Forest Snapshots, and `PoolTreeStateInv` -/

/-- Exact pair-leaf insertion event in a Pool's 8-lane pair forest (`AS8D` deposit or `ASQ8` terminal). -/
inductive InsertedLeafEvent where
  | deposit
      (laneId : Fin 8)
      (ownerKey : Digest12)
      (amount : U32)
      (assetId : aspis_core.field.M31)
      (salt : Digest12)
      (commitment : Digest12)
      (pairLeaf : Digest12)
      (hComm : aspis_statement.pool_v1.format.pool_v1_note_commitment ownerKey amount assetId salt = .ok commitment)
      (hLane : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
        .ok (.Ok (UScalar.ofNatCore laneId.val (by scalar_tac))))
      (hPair : ∃ w, aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok w) ∧
                    aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest w = .ok (.Ok pairLeaf))
  | terminalTransfer
      (laneId : Fin 8)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
      (pairLeaf : Digest12)
      (hPair : pairLeaf = poolCompress pub.recipient_commitment pub.change_commitment)
  | terminalWithdrawal
      (laneId : Fin 8)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (pairLeaf : Digest12)
      (hPair : pairLeaf = poolCompress pub.change_commitment zeroDigest)

def InsertedLeafEvent.lane : InsertedLeafEvent → Fin 8
  | .deposit l _ _ _ _ _ _ _ _ _ => l
  | .terminalTransfer l _ _ _ => l
  | .terminalWithdrawal l _ _ _ => l

def InsertedLeafEvent.pairLeaf : InsertedLeafEvent → Digest12
  | .deposit _ _ _ _ _ _ leaf _ _ _ => leaf
  | .terminalTransfer _ _ leaf _ => leaf
  | .terminalWithdrawal _ _ leaf _ => leaf

/-- Exact output pair leaf digest of a `PoolV1PairForestTerminalRequestV1`, matching
`AspisR1.SpendRelation.outputPair` (`PrivateTransfer`: `poolCompress recipient change`;
`Withdrawal`: `poolCompress change zeroDigest`). -/
def terminalOutputPairDigest
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) : Digest12 :=
  match req.public with
  | .PrivateTransfer pub => poolCompress pub.recipient_commitment pub.change_commitment
  | .Withdrawal pub => poolCompress pub.change_commitment zeroDigest

/-- **OPEN NAMED VERIFIER-APPEND HYPOTHESIS (`TerminalAppendVerified`, NOT adopted)**:
For a single terminal Pool root targeting `master`, whose verifier CPI succeeded with
`result.verified_afterstate`, the verifier's sound ZK check guarantees the exact
`SpendRelation.AppendBinding` + `AppendSemantics.NonCarryShape` equations for `lane.tree`
and `terminalOutputPairDigest req` (supplied per-terminal-root by M-F1-2 `E2EVerifierSoundness.lean` +
`R1SpendRelationExtraction.append_of_production` + `R1AppendSemantics.of_production`).
Never quantifies over all states or all roots! -/
def TerminalAppendVerified
    (lane : Lane12)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1) : Prop :=
  let prev := toIncrTree lane.tree
  let pair := terminalOutputPairDigest req
  let c := carryLevel 20 prev.nextIdx
  prev.nextIdx < 2 ^ 20 ∧
  CanonicalWords11 pair ∧
  afterstate.next_pair_index.val = prev.nextIdx + 1 ∧
  afterstate.next_root = appendPathPrefix poolCompress poolEmptyLeaf prev.nextIdx prev.frontier pair 20 ∧
  (∀ hc : c < 20,
    frontierAt afterstate.next_frontier ⟨c, hc⟩ =
      appendPathPrefix poolCompress poolEmptyLeaf prev.nextIdx prev.frontier pair c) ∧
  (∀ level : Fin 20, level.val ≠ c →
    frontierAt afterstate.next_frontier level =
      if level.val < c ∨ bitAt prev.nextIdx level.val = false then
        emptyNode poolCompress poolEmptyLeaf level.val
      else
        prev.frontier level)

/-- **OPEN NAMED PER-TERMINAL-ROOT VERIFIER BRIDGE (`TerminalRootAppendSound`, NOT adopted;
third pass — per-invocation `env : InvocationSyscalls7`, zero 0-arg `Clock.get`/`Rent.get`)**:
For a Pool root `r = .call ix infos ...` (`ix.program_id = pool`) executing under per-invocation
`env : InvocationSyscalls7`, binds `TerminalAppendVerified` exclusively to `r`'s own `infos`,
`ix.data.slice`, `env.clock`, `env.rent`, `inputs` (from `load_terminal_inputs_v1`), `layout`
(from `prepareTrace` → `plan_pair_forest_spend_layout_v1`), `verified` (from `verifyTrace`),
and `result` (from `AuthenticatedPairForestResultV1::value`).
No free `accounts`, `data`, or `layout` quantifier, and NO 0-argument `Clock.get`/`Rent.get`!
- Holds vacuously (`True`) for non-call / non-Pool roots (`terminalRootAppendSound_of_nonPool`).
- Holds unconditionally for `initialize`, `deposit`, and `checkpoint` Pool roots (for any `env`)
  via `initialize_load_terminal_ne`, `deposit_load_terminal_ne`, and `checkpoint_load_terminal_ne`.
- For a real terminal Pool root targeting `masterBytes` under `env`, reduces to the single
  forward-run `TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate`
  (`terminalRootAppendSound_of_forward_run`), which is unconditionally satisfiable for both
  `PrivateTransfer` and `Withdrawal` (`terminalAppendVerified_satisfiable_concrete`). -/
def TerminalRootAppendSound
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (r : Execution21) : Prop :=
  match r with
  | .call ix infos _ _ _ _ _ =>
    ix.program_id = pool →
    ∀ (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (marker : nullifier.PlannedPairForestNullifierMarkerV1)
      (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
      (created : Option Usize) (rt1 : Unit) (l1 : List (Entry Unit))
      (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l2 : List (Entry Unit))
      (result : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1),
      env.clock = .ok (.Ok clock) →
      env.rent = .ok (.Ok rent) →
      pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      prepareTrace solana pool infos inputs rent () [] =
        .ok ((.Ok (layout, marker, plan, feePlan, created), rt1), l1) →
      verifyTrace pool infos inputs layout clock.slot () l1 =
        .ok ((.Ok verified, host1), l2) →
      pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated =
        .ok result →
      TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate
  | _ => True

/-- Every non-Pool call root trivially satisfies `TerminalRootAppendSound` for any `env`. -/
theorem terminalRootAppendSound_of_nonPool
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (hNe : ix.program_id ≠ pool) :
    TerminalRootAppendSound env pool masterBytes (.call ix infos sg b a ok body) :=
  fun hEq => False.elim (hNe hEq)

/-- Every successful `AS8I` (`initialize`) root unconditionally satisfies `TerminalRootAppendSound`
for any `env` (zero SDK rows; `initialize_load_terminal_ne`). -/
theorem terminalRootAppendSound_of_initialize {R : Type}
    (env : InvocationSyscalls7)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (rent : solana_rent.Rent) (rt rtOut : R)
    (hInit : pair_forest.process_pair_forest_initialize_with_runtime_v1 inst pool infos ix.data.slice rent rt =
      .ok (.Ok (), rtOut)) :
    TerminalRootAppendSound env pool masterBytes (.call ix infos sg b a ok body) := by
  intro _ _ _ inputs _ _ _ _ _ _ _ _ _ _ _ _ _ hLoad _ _ _ _
  exact False.elim (initialize_load_terminal_ne inst pool infos ix.data.slice rent rt rtOut hInit inputs hLoad)

/-- Every successful `AS8D` (`deposit`) root unconditionally satisfies `TerminalRootAppendSound`
for any `env` (zero SDK rows; `deposit_load_terminal_ne`). -/
theorem terminalRootAppendSound_of_deposit {R : Type}
    (env : InvocationSyscalls7)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (rent : solana_rent.Rent) (rt rtOut : R)
    (hDep : pair_forest.process_pair_forest_deposit_with_runtime_v1 inst pool infos ix.data.slice rent rt =
      .ok (.Ok (), rtOut)) :
    TerminalRootAppendSound env pool masterBytes (.call ix infos sg b a ok body) := by
  intro _ _ _ inputs _ _ _ _ _ _ _ _ _ _ _ _ _ hLoad _ _ _ _
  exact False.elim (deposit_load_terminal_ne inst pool infos ix.data.slice rent rt rtOut hDep inputs hLoad)

/-- Every successful `AS8C` (`checkpoint`) root unconditionally satisfies `TerminalRootAppendSound`
for any `env` (zero SDK rows; `checkpoint_load_terminal_ne`). -/
theorem terminalRootAppendSound_of_checkpoint {R : Type}
    (env : InvocationSyscalls7)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (rent : solana_rent.Rent) (rt rtOut : R)
    (hCk : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool infos ix.data.slice rent rt =
      .ok (.Ok (), rtOut)) :
    TerminalRootAppendSound env pool masterBytes (.call ix infos sg b a ok body) := by
  intro _ _ _ inputs _ _ _ _ _ _ _ _ _ _ _ _ _ hLoad _ _ _ _
  exact False.elim (checkpoint_load_terminal_ne inst pool infos ix.data.slice rent rt rtOut hCk inputs hLoad)

/-- **Forward-run discharge of `TerminalRootAppendSound`**:
Because every stage (`env.clock`, `env.rent`, `load_terminal_inputs_v1`, `prepareTrace`
which runs `plan_pair_forest_spend_layout_v1`, `verifyTrace`, and
`AuthenticatedPairForestResultV1::value`) is deterministic on the root's own `(env, infos, ix.data.slice)`,
establishing `TerminalAppendVerified` on the SINGLE forward run immediately discharges
`TerminalRootAppendSound env` for that root! -/
theorem terminalRootAppendSound_of_forward_run
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (clock : solana_clock.Clock) (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
    (created : Option Usize) (rt1 : Unit) (l1 : List (Entry Unit))
    (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l2 : List (Entry Unit))
    (result : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (hClock : env.clock = .ok (.Ok clock))
    (hRent : env.rent = .ok (.Ok rent))
    (hLoad : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs))
    (hPrep : prepareTrace solana pool infos inputs rent () [] =
      .ok ((.Ok (layout, marker, plan, feePlan, created), rt1), l1))
    (hVer : verifyTrace pool infos inputs layout clock.slot () l1 =
      .ok ((.Ok verified, host1), l2))
    (hAuth : pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated =
      .ok result)
    (hAppend : TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate) :
    TerminalRootAppendSound env pool masterBytes (.call ix infos sg b a ok body) := by
  intro _ clock' rent' inputs' layout' marker' plan' feePlan' created' rt1' l1'
    verified' host1' l2' result' hClock' hRent' hLoad' _ hPrep' hVer' hAuth'
  have hC : clock' = clock := core.result.Result.Ok.inj (Result.ok_injective (hClock'.symm.trans hClock))
  have hR : rent' = rent := core.result.Result.Ok.inj (Result.ok_injective (hRent'.symm.trans hRent))
  have hI : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
  subst clock'; subst rent'; subst inputs'
  have hP := Result.ok_injective (hPrep'.symm.trans hPrep)
  have hPT := core.result.Result.Ok.inj (Prod.mk.inj (Prod.mk.inj hP).1).1
  have hL1 : l1' = l1 := (Prod.mk.inj hP).2
  cases hPT; subst l1'
  have hV := Result.ok_injective (hVer'.symm.trans hVer)
  have hVT : verified' = verified := core.result.Result.Ok.inj (Prod.mk.inj (Prod.mk.inj hV).1).1
  subst verified'
  have hRes : result' = result := Result.ok_injective (hAuth'.symm.trans hAuth)
  subst result'
  exact hAppend

/-- **Unconditional concrete satisfiability of `TerminalAppendVerified`**:
For ANY valid lane `lane` with `lane.tree.next_leaf_index.val < 2 ^ 20` and ANY terminal request
`req` (`PrivateTransfer` or `Withdrawal`) with canonical output pair leaf, there exists an explicit
concrete `afterstate : PoolV1PairVerifiedAfterstateV1` satisfying `TerminalAppendVerified lane req afterstate`. -/
theorem terminalAppendVerified_satisfiable_concrete
    (lane : Lane12)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (hCap : lane.tree.next_leaf_index.val < 2 ^ 20)
    (hCan : CanonicalWords11 (terminalOutputPairDigest req)) :
    ∃ afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1,
      TerminalAppendVerified lane req afterstate := by
  let prev := toIncrTree lane.tree
  let pair := terminalOutputPairDigest req
  let c := carryLevel 20 prev.nextIdx
  let fFn : Fin 20 → Digest12 := fun level =>
    if level.val = c then
      appendPathPrefix poolCompress poolEmptyLeaf prev.nextIdx prev.frontier pair c
    else if level.val < c ∨ bitAt prev.nextIdx level.val = false then
      emptyNode poolCompress poolEmptyLeaf level.val
    else
      prev.frontier level
  let afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1 := {
    next_pair_index := UScalar.ofNatCore (prev.nextIdx + 1) (by
      change lane.tree.next_leaf_index.val + 1 < 2 ^ 64; omega)
    next_root := appendPathPrefix poolCompress poolEmptyLeaf prev.nextIdx prev.frontier pair 20
    next_frontier := Array.make 20#usize (List.ofFn fFn)
  }
  refine ⟨afterstate, hCap, hCan, ?_, rfl, ?_, ?_⟩
  · simp [afterstate, prev, toIncrTree]
  · intro hc
    have hAt : frontierAt afterstate.next_frontier ⟨c, hc⟩ = fFn ⟨c, hc⟩ := by
      simp only [afterstate, frontierAt, Array.make_val, List.getElem_ofFn]
    rw [hAt]
    simp only [fFn, ↓reduceIte]
    rfl
  · intro level hNe
    have hAt : frontierAt afterstate.next_frontier level = fFn level := by
      simp only [afterstate, frontierAt, Array.make_val, List.getElem_ofFn]
    rw [hAt]
    simp only [fFn, c, prev, hNe, ↓reduceIte]

/-- **OPEN NAMED INIT-CREATION COPY HYPOTHESIS (`InitializeCreatedCopyFaithful`, NOT adopted)**:
For the initial `AS8I` (`initialize`) root that creates `master` and its 8 genesis lanes,
after `create_initialize_accounts_v1Trace` / `create_native_initialize_accounts_v1Trace` completes
at state `sMid`, the 9 target accounts (`accounts[0]` = master, `accounts[1+i]` = lane `i`) are
Pool-owned with exact lengths `384` (master) and `768` (each lane).
For pre-allocated zeroed Pool accounts (`created[j] = none`), this is already enforced by
`require_initialize_accounts_zeroed_v1`; for System-created accounts (`some copy`), it is the
exact `System::create_account` post-CPI state clause (coordinating with `gm-dsinv6`). -/
def InitializeCreatedCopyFaithful
    (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (before : PhysicalAccountState) : Prop :=
  initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log) →
  ∀ (cpiLog writeLog : List (Entry Unit)),
    log = cpiLog ++ writeLog →
    (∀ e ∈ cpiLog, ∃ c, e = .pool c) →
    (∀ e ∈ writeLog, ∃ acc st sp sl res, e = .WRITE acc st sp sl res) →
    let sMid := fold u s v w before cpiLog
    (∀ a0, Slice.index_usize accounts 0#usize = .ok a0 →
      (sMid a0.key).copied_owner = pool ∧ (sMid a0.key).copied_data.deref.val.length = 384) ∧
    (∀ i : Fin 8, ∀ ai, Slice.index_usize accounts (Usize.ofNatCore (1 + i.val) (by scalar_tac)) = .ok ai →
      (sMid ai.key).copied_owner = pool ∧ (sMid ai.key).copied_data.deref.val.length = 768)

/-- Recorded Pool checkpoint snapshot tying `(globalRoot, checkpointSeq)` to the exact 8-lane
list of leaves held by the Pool's commitment tree at the moment `AS8C` created the checkpoint. -/
structure RecordedForestSnapshot (pool master : solana_pubkey.Pubkey) where
  globalRoot : Digest12
  checkpointSeq : U64
  laneLeaves : Fin 8 → List Digest12
  hGlobal : globalRoot = forestGlobalRoot poolCompress poolEmptyLeaf laneLeaves
  hCap : ∀ i : Fin 8, (laneLeaves i).length ≤ 2 ^ 20

/-- Account `k` is a Pool-owned `ASL8` lane account for `masterBytes` with `lane_id = laneId`,
storing the canonical `laneBytes3` byte image and decoding to `lane` under `EmptyTable`. -/
def LaneAccountDecodesAs (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (laneId : U8) (s : PhysicalAccountState) (k : solana_pubkey.Pubkey) (lane : Lane12) : Prop :=
  (s k).copied_owner = pool ∧
  aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
    (s k).copied_data.deref EmptyTable = .ok (.Ok lane) ∧
  lane.master = masterBytes ∧
  lane.lane_id = laneId ∧
  (s k).copied_data.deref = Array.to_slice (laneBytes3 masterBytes laneId lane.bump lane.tree) ∧
  masterBytes.val ≠ List.replicate 32 (0#u8) ∧
  laneId.val < 8

/-- Pre-initialization cleanliness predicate for `masterBytes`: no pre-existing Pool-owned
`ASC8` checkpoint or `ASL8` lane header for `masterBytes` exists before `initTx`. -/
def PreInitClean (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (s : PhysicalAccountState) : Prop :=
  PreInitNoCheckpoints pool masterBytes s ∧
  (∀ k, (s k).copied_owner = pool →
    ¬ HasMasterLaneHeader masterBytes (s k).copied_data.deref)

/-- **Core M-F1-6 State Invariant (`PoolTreeStateInv`)** on the real `AspisX2` state layout:
tracks the initialized `master` account (Pool-owned nonzero 384 B), its exact 8 lane accounts
`laneKeys 0..7`, the live pair-leaf lists `laneLeaves : Fin 8 → List Digest12`, the cumulative log
of earlier insertion events `events : List InsertedLeafEvent`, and the cumulative list of recorded
checkpoint snapshots `snapshots : List (RecordedForestSnapshot pool master)`. -/
structure PoolTreeStateInv
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent)
    (snapshots : List (RecordedForestSnapshot pool master))
    (s : PhysicalAccountState) : Prop where
  masterPresent : PoolNonzeroAccount pool s master
  masterLen : (s master).copied_data.deref.val.length = 384
  lanesDistinct : (∀ i j : Fin 8, laneKeys i = laneKeys j → i = j) ∧ (∀ i : Fin 8, laneKeys i ≠ master)
  lanesValid : ∀ i : Fin 8, ∃ lane : Lane12,
    LaneAccountDecodesAs pool masterBytes (UScalar.ofNatCore i.val (by scalar_tac)) s (laneKeys i) lane ∧
    IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree lane.tree) (laneLeaves i)
  noOtherMasterLanes : ∀ k,
    (s k).copied_owner = pool →
    HasMasterLaneHeader masterBytes (s k).copied_data.deref →
    ∃ i : Fin 8, k = laneKeys i
  leavesFromEvents : ∀ (i : Fin 8) (x : Digest12), x ∈ laneLeaves i →
    ∃ ev ∈ events, ev.lane = i ∧ ev.pairLeaf = x
  eventsCanonical : ∀ ev ∈ events, CanonicalWords11 ev.pairLeaf
  snapshotsValid : ∀ snap ∈ snapshots, ∀ (i : Fin 8) (x : Digest12), x ∈ snap.laneLeaves i →
    ∃ ev ∈ events, ev.lane = i ∧ ev.pairLeaf = x
  checkpointsBacked : ∀ k ck,
    CheckpointAccountDecodes pool masterBytes s k ck →
    ∃ snap ∈ snapshots, ck.global_root = snap.globalRoot ∧ ck.checkpoint_sequence = snap.checkpointSeq

/-- Any Pool-owned account decoding via `decode_pool_v1_pair_forest_lane_state_v1` for `masterBytes`
under `PoolTreeStateInv` MUST be `laneKeys i` for `i.val = lane.lane_id.val` and equal its live `lane`! -/
theorem poolTreeStateInv_decode_lane_strict_eq
    {pool master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {laneKeys : Fin 8 → solana_pubkey.Pubkey} {laneLeaves : Fin 8 → List Digest12}
    {events : List InsertedLeafEvent} {snapshots : List (RecordedForestSnapshot pool master)}
    {s : PhysicalAccountState}
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots s)
    (k : solana_pubkey.Pubkey) (lane : Lane12)
    (hOwn : (s k).copied_owner = pool)
    (hDec : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
      (s k).copied_data.deref EmptyTable = .ok (.Ok lane))
    (hM : lane.master = masterBytes) :
    ∃ i : Fin 8, lane.lane_id.val = i.val ∧ k = laneKeys i ∧
      LaneAccountDecodesAs pool masterBytes (UScalar.ofNatCore i.val (by scalar_tac)) s (laneKeys i) lane ∧
      IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree lane.tree) (laneLeaves i) := by
  have hHdr := hasMasterLaneHeader_of_decode_lane _ EmptyTable lane hDec
  rw [hM] at hHdr
  obtain ⟨i, rfl⟩ := hInv.noOtherMasterLanes k hOwn hHdr
  obtain ⟨lLive, hLiveDec, hLiveValid⟩ := hInv.lanesValid i
  have hEq : lane = lLive := core.result.Result.Ok.inj (Result.ok_injective (hDec.symm.trans hLiveDec.2.1))
  subst hEq
  refine ⟨i, ?_, rfl, hLiveDec, hLiveValid⟩
  have hId := hLiveDec.2.2.2.1
  rw [hId]; simp

/-- Any Pool-owned account decoding via `decode_lane_bytes_from_program_invariant_v1` for `master`
under `PoolTreeStateInv` MUST be `laneKeys i` (for `i.val = expected_lane.val`) and equal its live
`lane` (with `IncrTreeValid` for `laneLeaves i`)!
This bridges BOTH `AS8C` (`checkpoint`) and `ASQ8` (`terminal`) to the live forest state! -/
theorem poolTreeStateInv_decode_lane_inv_eq
    {pool master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {laneKeys : Fin 8 → solana_pubkey.Pubkey} {laneLeaves : Fin 8 → List Digest12}
    {events : List InsertedLeafEvent} {snapshots : List (RecordedForestSnapshot pool master)}
    {s : PhysicalAccountState}
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots s)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (k : solana_pubkey.Pubkey) (expected_lane bump : U8) (laneInv : Lane12)
    (hOwn : (s k).copied_owner = pool)
    (hDecInv : pair_forest.decode_lane_bytes_from_program_invariant_v1
      (s k).copied_data.deref master expected_lane bump = .ok (.Ok laneInv)) :
    ∃ i : Fin 8, expected_lane.val = i.val ∧ k = laneKeys i ∧
      LaneAccountDecodesAs pool masterBytes (UScalar.ofNatCore i.val (by scalar_tac)) s (laneKeys i) laneInv ∧
      IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree laneInv.tree) (laneLeaves i) := by
  obtain ⟨hHdr, hIdx5, hIdx72⟩ :=
    hasMasterLaneHeader_of_decode_lane_inv _ master masterBytes expected_lane bump laneInv hMasterBytes hDecInv
  obtain ⟨i, rfl⟩ := hInv.noOtherMasterLanes k hOwn hHdr
  obtain ⟨lLive, hLiveDec, hLiveValid⟩ := hInv.lanesValid i
  have ⟨_, _, hLM, hLI, hBytesEq, hMNz, hLidLt⟩ := hLiveDec
  have hParts := lane_parts3 masterBytes (UScalar.ofNatCore i.val (by scalar_tac)) lLive.bump lLive.tree
  rw [hBytesEq] at hIdx5 hIdx72 hDecInv
  have hExpEq : expected_lane = UScalar.ofNatCore i.val (by scalar_tac) :=
    Result.ok_injective (hIdx5.symm.trans hParts.2.2.1)
  have hBmpEq : bump = lLive.bump :=
    Result.ok_injective (hIdx72.symm.trans hParts.2.2.2.2.2.2.2.2.1)
  rw [hExpEq, hBmpEq] at hDecInv
  have hLeavesCan : ∀ x ∈ laneLeaves i, CanonicalWords11 x := fun x hx => by
    obtain ⟨ev, hEvM, _, rfl⟩ := hInv.leavesFromEvents i x hx
    exact hInv.eventsCanonical ev hEvM
  have hExact := decode_lane_inv_on_laneBytes3 master masterBytes
    (UScalar.ofNatCore i.val (by scalar_tac)) lLive.bump lLive.tree (laneLeaves i)
    hMasterBytes hMNz hLidLt hLiveValid hLeavesCan
  have hLaneEq : laneInv = ⟨lLive.bump, masterBytes, UScalar.ofNatCore i.val (by scalar_tac), lLive.tree⟩ :=
    core.result.Result.Ok.inj (Result.ok_injective (hDecInv.symm.trans hExact))
  have hLLiveEq : lLive = ⟨lLive.bump, masterBytes, UScalar.ofNatCore i.val (by scalar_tac), lLive.tree⟩ := by
    cases lLive; simp at hLM hLI; subst hLM; subst hLI; rfl
  have hEq : laneInv = lLive := hLaneEq.trans hLLiveEq.symm
  subst hEq
  exact ⟨i, by rw [hExpEq]; simp, rfl, hLiveDec, hLiveValid⟩

theorem laneAccountDecodesAs_nonzero
    (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (laneId : U8) (s : PhysicalAccountState) (k : solana_pubkey.Pubkey) (lane : Lane12)
    (h : LaneAccountDecodesAs pool masterBytes laneId s k lane) :
    PoolNonzeroAccount pool s k :=
  ⟨h.1, decode_lane_nonzero _ EmptyTable lane h.2.1⟩

theorem poolTreeStateInv_lane_nonzero
    {pool master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {laneKeys : Fin 8 → solana_pubkey.Pubkey} {laneLeaves : Fin 8 → List Digest12}
    {events : List InsertedLeafEvent} {snapshots : List (RecordedForestSnapshot pool master)}
    {s : PhysicalAccountState}
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots s)
    (i : Fin 8) :
    PoolNonzeroAccount pool s (laneKeys i) := by
  obtain ⟨lane, hDec, _⟩ := hInv.lanesValid i
  exact laneAccountDecodesAs_nonzero pool masterBytes _ s (laneKeys i) lane hDec

theorem poolTreeStateInv_lane_len
    {pool master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {laneKeys : Fin 8 → solana_pubkey.Pubkey} {laneLeaves : Fin 8 → List Digest12}
    {events : List InsertedLeafEvent} {snapshots : List (RecordedForestSnapshot pool master)}
    {s : PhysicalAccountState}
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots s)
    (i : Fin 8) :
    (s (laneKeys i)).copied_data.deref.val.length = 768 := by
  obtain ⟨lane, hDec, _⟩ := hInv.lanesValid i
  exact decode_lane_len_768 _ EmptyTable lane hDec.2.1

theorem poolTreeStateInv_of_data_owner_eq
    {pool master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {laneKeys : Fin 8 → solana_pubkey.Pubkey} {laneLeaves : Fin 8 → List Digest12}
    {events : List InsertedLeafEvent} {snapshots : List (RecordedForestSnapshot pool master)}
    {s1 s2 : PhysicalAccountState}
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots s1)
    (hSame : ∀ k, (s2 k).copied_owner = (s1 k).copied_owner ∧ (s2 k).copied_data = (s1 k).copied_data) :
    PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots s2 where
  masterPresent := by
    have ⟨hO, hD⟩ := hSame master
    exact ⟨hO.trans hInv.masterPresent.1, hD.symm ▸ hInv.masterPresent.2⟩
  masterLen := by
    have ⟨_, hD⟩ := hSame master
    rw [hD]; exact hInv.masterLen
  lanesDistinct := hInv.lanesDistinct
  lanesValid := by
    intro i
    obtain ⟨lane, ⟨hLO, hLD, hLM, hLI, hLB, hMNz, hLLt⟩, hLV⟩ := hInv.lanesValid i
    have ⟨hO, hD⟩ := hSame (laneKeys i)
    exact ⟨lane, ⟨hO.trans hLO, hD.symm ▸ hLD, hLM, hLI, hD.symm ▸ hLB, hMNz, hLLt⟩, hLV⟩
  noOtherMasterLanes := by
    intro k hO hHdr
    have ⟨hOk, hDk⟩ := hSame k
    exact hInv.noOtherMasterLanes k (hOk.symm.trans hO) (hDk ▸ hHdr)
  leavesFromEvents := hInv.leavesFromEvents
  eventsCanonical := hInv.eventsCanonical
  snapshotsValid := hInv.snapshotsValid
  checkpointsBacked := by
    intro k ck hCk
    have ⟨hOk, hDk⟩ := hSame k
    exact hInv.checkpointsBacked k ck ⟨hOk.symm.trans hCk.1, hDk ▸ hCk.2.1, hCk.2.2⟩

/-- Generic foreign-CPI preservation of `PoolTreeStateInv` across a list of foreign `.pool` calls
(adopted `PoolCpiOwnerWriteRow` + open `ForeignZeroAssignCpi`, via `fold_preserves_unwritten_pool_key`). -/
theorem foreign_cpis_preserve_tree_inv {R : Type}
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (es : List (Entry R)) (before : PhysicalAccountState)
    (hForeign : ∀ e ∈ es, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool)
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots before) :
    PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots
      (fold u s v w before es) := by
  have hUnwr : ∀ k,
      ((before k).copied_owner = pool →
        (fold u s v w before es k).copied_owner = pool ∧
        (fold u s v w before es k).copied_data = (before k).copied_data) ∧
      ((before k).copied_owner ≠ pool →
        (fold u s v w before es k).copied_owner = pool →
        ∀ x ∈ (fold u s v w before es k).copied_data.deref.val, x = 0#u8) := by
    intro k
    exact fold_preserves_unwritten_pool_key pool u s v w ownerRow zeroAssign writeFrame before es k
      (fun e he => by obtain ⟨c, rfl, hNe⟩ := hForeign e he; exact hNe)
  refine {
    masterPresent := by
      obtain ⟨hO, hD⟩ := (hUnwr master).1 hInv.masterPresent.1
      exact ⟨hO, hD.symm ▸ hInv.masterPresent.2⟩
    masterLen := by
      obtain ⟨_, hD⟩ := (hUnwr master).1 hInv.masterPresent.1
      rw [hD]; exact hInv.masterLen
    lanesDistinct := hInv.lanesDistinct
    lanesValid := by
      intro i
      obtain ⟨lane, ⟨hLO, hLD, hLM, hLI, hLB, hMNz, hLLt⟩, hV⟩ := hInv.lanesValid i
      obtain ⟨hO, hD⟩ := (hUnwr (laneKeys i)).1 hLO
      exact ⟨lane, ⟨hO, hD.symm ▸ hLD, hLM, hLI, hD.symm ▸ hLB, hMNz, hLLt⟩, hV⟩
    noOtherMasterLanes := by
      intro k hAO hAHdr
      by_cases hBO : (before k).copied_owner = pool
      · obtain ⟨_, hD⟩ := (hUnwr k).1 hBO
        exact hInv.noOtherMasterLanes k hBO (hD ▸ hAHdr)
      · obtain ⟨x, hxM, hxN⟩ := hasMasterLaneHeader_nonzero masterBytes _ hAHdr
        exact False.elim (hxN ((hUnwr k).2 hBO hAO x hxM))
    leavesFromEvents := hInv.leavesFromEvents
    eventsCanonical := hInv.eventsCanonical
    snapshotsValid := hInv.snapshotsValid
    checkpointsBacked := by
      intro k ck hCk
      by_cases hBO : (before k).copied_owner = pool
      · obtain ⟨_, hD⟩ := (hUnwr k).1 hBO
        exact hInv.checkpointsBacked k ck ⟨hBO, hD ▸ hCk.2.1, hCk.2.2⟩
      · obtain ⟨x, hxM, hxN⟩ := decode_checkpoint_nonzero _ ck hCk.2.1
        exact False.elim (hxN ((hUnwr k).2 hBO hCk.1 x hxM))
  }

/-- `rootWrites` (either `AppendOne` on an 8256 B page, or `OneRootPrefix`/`TwoRootPrefix` with
byte 2 = `80#u8` `'P'` on a page disjoint from `master` and `laneKeys`) preserves `PoolTreeStateInv`! -/
theorem rootWrites_preserves_tree_inv {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (page : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1) (len1 : Usize)
    (l0 l1 : List (Entry R)) (st : PhysicalAccountState)
    (hFits : pair_forest.root_page_write_fits_v1 pw len1 = .ok true)
    (hRW : rootWrites page pw l0 = .ok (.Ok (), l1))
    (hPageSafe :
      (page.key ≠ master ∧ ∀ i : Fin 8, page.key ≠ laneKeys i) ∧
      (∀ app, pw = .AppendOne app → (st page.key).copied_data.deref.val.length = 8256) ∧
      (∀ pref, pw = .OneRootPrefix pref → (Array.to_slice pref).val[2]? = some 80#u8) ∧
      (∀ pref, pw = .TwoRootPrefix pref → (Array.to_slice pref).val[2]? = some 80#u8))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots st) :
    ∃ rwLog, l1 = l0 ++ rwLog ∧
      (WriteLogInBounds u s v w st rwLog →
        PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots
          (fold u s v w st rwLog)) := by
  have hNeM := hPageSafe.1.1
  have hNeL := hPageSafe.1.2
  cases pw with
  | AppendOne app =>
    have hLen8256 := hPageSafe.2.1 app rfl
    unfold rootWrites AspisRefine.Pool.Combined30.write at hRW
    try dsimp only at hRW
    obtain ⟨s0, hs0, hRW⟩ := trace_lift_inv _ _ _ _ hRW
    obtain ⟨r1, hr1, hRW⟩ := trace_emit_inv _ _ _ _ _ hRW
    cases r1 with
    | Err _ => dsimp only at hRW; obtain ⟨hE, _⟩ := trace_pure_ok_inv _ _ _ _ hRW; cases hE
    | Ok _ =>
    try dsimp only at hRW
    obtain ⟨s1, hs1, hRW⟩ := trace_lift_inv _ _ _ _ hRW
    obtain ⟨hr2, hLogEq⟩ := trace_emit_end _ _ _ _ _ hRW
    have hs0Eq : s0 = Array.to_slice app.root_bytes := (Result.ok_injective hs0).symm
    have hs1Eq : s1 = Array.to_slice app.filled_bytes := (Result.ok_injective hs1).symm
    unfold pair_forest.root_page_write_fits_v1 at hFits
    simp only [lift, bind_ok] at hFits
    obtain ⟨bR, hbR, hFits⟩ := bind_ok_inv _ _ _ hFits
    cases bR with | false => simp at hFits | true =>
    simp only [↓reduceIte] at hFits
    have hW1Bounds : app.root_start.val ≤ app.root_end.val ∧
        app.root_end.val - app.root_start.val = s0.val.length := by
      have hrf := range_facts len1 app.root_start app.root_end (Array.to_slice app.root_bytes) hbR
      rw [hs0Eq]; exact ⟨hrf.1, hrf.2.1⟩
    have hW2Bounds : app.filled_start.val ≤ app.filled_end.val ∧
        app.filled_end.val - app.filled_start.val = s1.val.length := by
      have hrf := range_facts len1 app.filled_start app.filled_end (Array.to_slice app.filled_bytes) hFits
      rw [hs1Eq]; exact ⟨hrf.1, hrf.2.1⟩
    refine ⟨[Entry.WRITE page app.root_start app.root_end s0 (.Ok ()),
             Entry.WRITE page app.filled_start app.filled_end s1 (.Ok ())],
      by simpa [List.append_assoc] using hLogEq, fun hBounds => ?_⟩
    rcases hBounds with ⟨hb1, hb2, _⟩
    simp only [fold, List.foldl, effect] at hb1 hb2 ⊢
    have hwd1 := writeData page app.root_start app.root_end s0 st hW1Bounds.1 hW1Bounds.2 hb1 hr1
    have hLen1 : (w page app.root_start app.root_end s0 st page.key).copied_data.deref.val.length = 8256 := by
      rw [hwd1.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]; omega
    have hwd2 := writeData page app.filled_start app.filled_end s1 (w page app.root_start app.root_end s0 st)
      hW2Bounds.1 hW2Bounds.2 hb2 hr2
    have hLen2 : (w page app.filled_start app.filled_end s1
        (w page app.root_start app.root_end s0 st) page.key).copied_data.deref.val.length = 8256 := by
      rw [hwd2.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]; omega
    have hOther : ∀ k, k ≠ page.key →
        w page app.filled_start app.filled_end s1 (w page app.root_start app.root_end s0 st) k = st k := fun k hk =>
      (hwd2.2.2.2 k hk).trans (hwd1.2.2.2 k hk)
    refine {
      masterPresent := by unfold PoolNonzeroAccount; rw [hOther master (Ne.symm hNeM)]; exact hInv.masterPresent
      masterLen := by rw [hOther master (Ne.symm hNeM)]; exact hInv.masterLen
      lanesDistinct := hInv.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨lane, hD, hV⟩ := hInv.lanesValid i
        exact ⟨lane, by unfold LaneAccountDecodesAs; rw [hOther (laneKeys i) (Ne.symm (hNeL i))]; exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = page.key
        · subst hk; have := hAHdr.1; omega
        · rw [hOther k hk] at hAO hAHdr; exact hInv.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hInv.leavesFromEvents
      eventsCanonical := hInv.eventsCanonical
      snapshotsValid := hInv.snapshotsValid
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = page.key
        · subst hk; have := decode_checkpoint_len_192 _ ck hCk.2.1; omega
        · have hS := hOther k hk; exact hInv.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
  | OneRootPrefix pref =>
    have hByte80 := hPageSafe.2.2.1 pref rfl
    unfold rootWrites AspisRefine.Pool.Combined30.write at hRW
    try dsimp only at hRW
    obtain ⟨s0, hs0, hRW⟩ := trace_lift_inv _ _ _ _ hRW
    have hs0Eq : s0 = Array.to_slice pref := (Result.ok_injective hs0).symm; subst hs0Eq
    obtain ⟨sz, hSz, hRW⟩ := trace_lift_inv _ _ _ _ hRW
    obtain ⟨hr1, hLogEq⟩ := trace_emit_end _ _ _ _ _ hRW
    have hSz96 : sz = 96#usize := by
      unfold history.ROOT_PAGE_ONE_ROOT_PREFIX_BYTES history.PAGE_ROOTS_OFFSET at hSz
      exact Result.ok_injective (hSz.symm.trans (AspisRefine.Parser.usize_add_result 64#usize 32#usize 96#usize (by scalar_tac)))
    subst hSz96
    refine ⟨[Entry.WRITE page 0#usize 96#usize (Array.to_slice pref) (.Ok ())],
      by simpa [List.append_assoc] using hLogEq, fun hBounds => ?_⟩
    rcases hBounds with ⟨hb1, _⟩
    simp only [fold, List.foldl, effect] at hb1 ⊢
    have hwd := writeData page 0#usize 96#usize (Array.to_slice pref) st (by scalar_tac) (by simp) hb1 hr1
    refine {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwd.2.2.2 master (Ne.symm hNeM)]; exact hInv.masterPresent
      masterLen := by rw [hwd.2.2.2 master (Ne.symm hNeM)]; exact hInv.masterLen
      lanesDistinct := hInv.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨lane, hD, hV⟩ := hInv.lanesValid i
        exact ⟨lane, by unfold LaneAccountDecodesAs; rw [hwd.2.2.2 (laneKeys i) (Ne.symm (hNeL i))]; exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = page.key
        · subst hk
          exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes page 96#usize (Array.to_slice pref)
            st (by simp) hb1 hr1 ⟨80#u8, hByte80, by decide⟩ hAHdr)
        · rw [hwd.2.2.2 k hk] at hAO hAHdr; exact hInv.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hInv.leavesFromEvents
      eventsCanonical := hInv.eventsCanonical
      snapshotsValid := hInv.snapshotsValid
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = page.key
        · subst hk
          exact False.elim (write_zero_non_checkpoint_byte2_not_checkpoint w writeData page 96#usize (Array.to_slice pref)
            st (by simp) hb1 hr1 ⟨80#u8, hByte80, by decide⟩ ck hCk.2.1)
        · have hS := hwd.2.2.2 k hk; exact hInv.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
  | TwoRootPrefix pref =>
    have hByte80 := hPageSafe.2.2.2 pref rfl
    unfold rootWrites AspisRefine.Pool.Combined30.write at hRW
    try dsimp only at hRW
    obtain ⟨s0, hs0, hRW⟩ := trace_lift_inv _ _ _ _ hRW
    have hs0Eq : s0 = Array.to_slice pref := (Result.ok_injective hs0).symm; subst hs0Eq
    obtain ⟨sz, hSz, hRW⟩ := trace_lift_inv _ _ _ _ hRW
    obtain ⟨hr1, hLogEq⟩ := trace_emit_end _ _ _ _ _ hRW
    have hSz128 : sz = 128#usize := by
      unfold history.ROOT_PAGE_TWO_ROOT_PREFIX_BYTES history.PAGE_ROOTS_OFFSET at hSz
      exact Result.ok_injective (hSz.symm.trans (AspisRefine.Parser.usize_add_result 64#usize 64#usize 128#usize (by scalar_tac)))
    subst hSz128
    refine ⟨[Entry.WRITE page 0#usize 128#usize (Array.to_slice pref) (.Ok ())],
      by simpa [List.append_assoc] using hLogEq, fun hBounds => ?_⟩
    rcases hBounds with ⟨hb1, _⟩
    simp only [fold, List.foldl, effect] at hb1 ⊢
    have hwd := writeData page 0#usize 128#usize (Array.to_slice pref) st (by scalar_tac) (by simp) hb1 hr1
    refine {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwd.2.2.2 master (Ne.symm hNeM)]; exact hInv.masterPresent
      masterLen := by rw [hwd.2.2.2 master (Ne.symm hNeM)]; exact hInv.masterLen
      lanesDistinct := hInv.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨lane, hD, hV⟩ := hInv.lanesValid i
        exact ⟨lane, by unfold LaneAccountDecodesAs; rw [hwd.2.2.2 (laneKeys i) (Ne.symm (hNeL i))]; exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = page.key
        · subst hk
          exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes page 128#usize (Array.to_slice pref)
            st (by simp) hb1 hr1 ⟨80#u8, hByte80, by decide⟩ hAHdr)
        · rw [hwd.2.2.2 k hk] at hAO hAHdr; exact hInv.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hInv.leavesFromEvents
      eventsCanonical := hInv.eventsCanonical
      snapshotsValid := hInv.snapshotsValid
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = page.key
        · subst hk
          exact False.elim (write_zero_non_checkpoint_byte2_not_checkpoint w writeData page 128#usize (Array.to_slice pref)
            st (by simp) hb1 hr1 ⟨80#u8, hByte80, by decide⟩ ck hCk.2.1)
        · have hS := hwd.2.2.2 k hk; exact hInv.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }

end AspisE2E.LeafTreeCore
end
