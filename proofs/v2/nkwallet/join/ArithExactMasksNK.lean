import nkwallet.join.ArithPrefixNK
import nkwallet.join.ArithLogNK
import nkwallet.join.FieldOrderNK
import nkwallet.arith.ArithModelBalanceNK
import nkwallet.arith.ArithBalancedNK
import nkwallet.arith.ArithNoiseNK

/-!
# V2-PIN-8 Exact `beforeHelpersNK` Mask Coordinates and C1 Agreement (`ArithExactMasksNK`)

Ports `docs/v2-128/arith/ArithExactMasks.lean` onto V2-PIN-8 (`AspisV2ProverPin8`, `NKSPLIT`,
`FieldOrderNK.layoutNK`):
- `beforeHelpersNK_exact_d_pad`: exact coordinate formulas for `u.d` (balancing at row `960`),
  `u.pad1` (balancing at row `1023`), and `u.pad2` (balancing at row `1023`) from
  `ArithBalancedNK.{derive_balanced_d_exact_nk, derive_balanced_h_padding_exact_nk}`.
- `maskCorrectedNK_eq_arith` & `correctedNK_spare_eq_drawNK`: exact coordinate formula for
  `(RealArithNK.correctedNK pts (takeNK (Ydraw e₀ (layoutNK raw)))).val.1 k`.
- `jointVecNK_block2_eq_dc`: exact agreement between block `2` of `jointVecNK` and `absF u.dc[j]`.
- `c1Col32_eq_firstNK`: exact equality `c1Col32 u.coeffs u.dc = (realArithNK e₀ a t actOf).first (W.expansion i)`.
-/

noncomputable section
namespace V2.NKWallet.Join.ArithExactMasksNK

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online Wire Wire.Joint
open V2.MultiRho3 V2.Coupling.R3.FieldOrder
open V2.Coupling.Fifteen.Arith
open V2Model.NK V2Model.NK.Rank
open V2.NKWallet.Mask.RealArithNK
open V2.NKWallet.Arith V2.NKWallet.Arith.ProverLeaf
open V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.FieldOrderNK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.ArithPrefixNK V2.NKWallet.Join.ArithLogNK
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open aspis_core.field.quintic aspis_core.state_only_hiding f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => Cost2.v2EquivF_comp

/-! ### 1. Exact coordinate formulas for `u.d`, `u.pad1`, `u.pad2` from `beforeHelpersNK` -/

private theorem maskDDom_eq' : ProverRefine2.bytes maskDDomain.val = seedDomain ⟨4, by decide⟩ := by
  unfold maskDDomain seedDomain Forest.Derivation.text; decide

private theorem h1PadDom_eq' : ProverRefine2.bytes h1PadDom.val = seedDomain ⟨2, by decide⟩ := by
  unfold h1PadDom seedDomain Forest.Derivation.text; decide

private theorem h2PadDom_eq' : ProverRefine2.bytes h2PadDom.val = seedDomain ⟨3, by decide⟩ := by
  unfold h2PadDom seedDomain Forest.Derivation.text; decide

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : Std.bind m f = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b :=
  V2.Prover8.Term.bind_result h

attribute [local irreducible] colRowDraw drawAt rustRunningSeq
  AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
  aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
  modelLeafSalt

theorem usableNK_of_ok (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : (MultiRho3.permSeed layoutNK e₀ p (H (List.ofFn p.bytes)) H s).ok i = true) :
    usable e₀ (layoutNK (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))) := by
  simp only [MultiRho3.permSeed] at ok
  split at ok
  next h => exact h.2.2.2
  next => contradiction

theorem allRowsNK (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layoutNK (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (j : Fin 3072) : (drawAt H p s i j).isSome :=
  allRows H p s i ((sameTestNK e₀ _).mp ok) j

/-- Exact coordinate formulas for `u.d` (balancing at logical row `960`), `u.pad1` (balancing at
`1023`), and `u.pad2` (balancing at `1023`) produced by `AspisV2ProverPin8.beforeHelpersNK`. -/
theorem beforeHelpersNK_exact_d_pad {H_t : Type}
    (inst : aspis_core.digest.Digest32 H_t) (hash : H_t)
    (H : MultiRho3.Hash) (hO : DigestSpec inst hash (V2.Coupling.block ∘ H))
    (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (hless : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (hfresh : FreshBTreeSetInsertSpec) (hwrap : ZeroizingSpec)
    (hgeom : LegacyGeometry)
    (pub : PairForestTerminalStatement24) (pub_bytes : alloc.vec.Vec U8)
    (hpub : pub.encode_public_bytes = Result.ok (.Ok pub_bytes))
    (hpub_bytes : ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val = List.ofFn p.bytes)
    (fp : p.fingerprints = pinnedFingerprints)
    (tr : Trace24) (hwf : Trace24WF tr)
    (lo hi : SharedLoPoints)
    (ok : (MultiRho3.permSeed layoutNK e₀ p (H (List.ofFn p.bytes)) H s).ok i = true)
    (u : HelpersIn)
    (hbh : AspisV2ProverPin8.beforeHelpersNK inst pub tr lo hi hash
      (V2.Coupling.block (MultiRho3.attemptSeed H s i)) = Result.ok (.Ok u)) :
    let husable := usableNK_of_ok H p s i ok
    (∀ r : Fin 1024,
      absF (u.d.val[r.val]'(by rw [u.d.property]; exact r.isLt)) =
        if r.val = 960 then
          (drawAt H p s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H p s i husable _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24NK t.val),
              (drawAt H p s i ⟨2048 + t.val, by omega⟩).get (allRowsNK H p s i husable _)
        else (drawAt H p s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H p s i husable _)) ∧
    (∀ r : Fin 1024,
      absF (u.pad1.val[r.val]'(by rw [u.pad1.property]; exact r.isLt)) =
        if isActiveMask24NK r.val = true then 0
        else if r.val = 1023 then
          (drawAt H p s i ⟨r.val, by omega⟩).get (allRowsNK H p s i husable _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24NK t.val),
              (drawAt H p s i ⟨t.val, by omega⟩).get (allRowsNK H p s i husable _)
        else (drawAt H p s i ⟨r.val, by omega⟩).get (allRowsNK H p s i husable _)) ∧
    (∀ r : Fin 1024,
      absF (u.pad2.val[r.val]'(by rw [u.pad2.property]; exact r.isLt)) =
        if isActiveMask24NK r.val = true then 0
        else if r.val = 1023 then
          (drawAt H p s i ⟨1024 + r.val, by omega⟩).get (allRowsNK H p s i husable _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24NK t.val),
              (drawAt H p s i ⟨1024 + t.val, by omega⟩).get (allRowsNK H p s i husable _)
        else (drawAt H p s i ⟨1024 + r.val, by omega⟩).get (allRowsNK H p s i husable _)) := by
  intro husable
  let O := V2.Coupling.block ∘ H
  let seed := V2.Coupling.block (MultiRho3.attemptSeed H s i)
  have okL : (MultiRho3.permSeed layout e₀ p (H (List.ofFn p.bytes)) H s).ok i = true := by
    rwa [← permSeed_layoutNK_ok]
  obtain ⟨hd, hn, hl, he⟩ := derived_blks H p s i _ hpub_bytes
  have hb := binding_blk H p s i fp _ hpub_bytes
  obtain ⟨hn1, hn2, hn3⟩ := nonzero_blks H p s i okL
  have hmat8 :
      ∃ mat, AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
        inst
        AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        hash (rowBlk H p s i 4) (attemptContext (stmtBlk H p) (rowBlk H p s i 1)) (rowBlk H p s i 2)
        { statement_digest := stmtBlk H p, mask_nonce := rowBlk H p s i 1, consumed := false } =
        Result.ok (core.result.Result.Ok mat,
          { statement_digest := stmtBlk H p, mask_nonce := rowBlk H p s i 1, consumed := true }) := by
    rw [V2.NKWallet.Join.ArithPrefixNK.eq_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref]
    obtain ⟨enc, _, henc, hbytes⟩ := context_encode_refines (stmtBlk H p) (rowBlk H p s i 1)
    obtain ⟨v, hv⟩ := mask_consecutive_of_ok H p s i e₀ okL
    have hseed_eq :
        (V2.Coupling.block ∘ H) (keyBytes (Array.to_slice (Array.make 4#usize [
          aspis_prover.state_only_hiding.MASK_SEED_DOMAIN,
          Array.to_slice (rowBlk H p s i 4),
          Array.to_slice enc,
          Array.to_slice (rowBlk H p s i 2) ]))) =
        V2.Coupling.block (MultiRho3.expandSeed H p (H (List.ofFn p.bytes)) s (i, 0)) := by
      have dom : ProverRefine2.bytes aspis_prover.state_only_hiding.MASK_SEED_DOMAIN.val =
          seedDomain 0 := by
        rw [mask_seed_domain_eq]; rfl
      simp only [key_four, Array.val_to_slice, hbytes, dom, ← octets_value,
        stmtBlk, rowBlk, V2.Coupling.roundtrip,
        MultiRho3.expandSeed, ZK3.Hybrid.Lazy.Forest.Derivation.values,
        MultiRho3.rowAt, Function.comp_apply, ← fp]
      rfl
    exact build_mask_material_generic inst hash O hO
      (rowBlk H p s i 4) (stmtBlk H p) (rowBlk H p s i 1) (rowBlk H p s i 2)
      hn2 hgeom enc henc v (by simpa only [O, hseed_eq] using hv)
  obtain ⟨mat, hmat⟩ := hmat8
  obtain ⟨cnt, hseq⟩ := noise_sequence_of_ok H p s i okL
  obtain ⟨hd_ok, hh1_ok, hh2_ok⟩ := colRowDraw_isSome_of_ok H p s i fp okL
  obtain ⟨enc, hctx_mk, henc, henc_bytes⟩ := context_encode_refines (stmtBlk H p) (rowBlk H p s i 1)
  have henc_ctx : ProverRefine2.bytes enc.val = ctxBytesOf H p s i := by
    rw [henc_bytes]; rfl
  have hstmt_dig : inst.digest hash (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref pub_bytes])) =
      Result.ok (stmtBlk H p) := by
    rw [hO.1, key_one, hd]; rfl
  have hfix1 : f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
      (alloc.vec.Vec.deref pub_bytes) fixtureMaskNonceDom = Result.ok (rowBlk H p s i 1) := by
    rw [fixture_secret_refines inst hash O hO]; simp [O, Array.val_to_slice, hn, seed]
  have hfix2 : f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
      (alloc.vec.Vec.deref pub_bytes) fixtureFieldEntropyDom = Result.ok (rowBlk H p s i 2) := by
    rw [fixture_secret_refines inst hash O hO]; simp [O, Array.val_to_slice, he, seed]
  have hfix3 : f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
      (alloc.vec.Vec.deref pub_bytes) fixtureLeafSeedDom = Result.ok (rowBlk H p s i 3) := by
    rw [fixture_secret_refines inst hash O hO]; simp [O, Array.val_to_slice, hl, seed]
  have hbind_dig : inst.digest hash (Array.to_slice (Array.make 4#usize
      [privateAttemptDom, alloc.vec.Vec.deref pub_bytes, Array.to_slice (Array.make 1#usize [2#u8]),
       Array.to_slice enc])) = Result.ok (rowBlk H p s i 4) := by
    rw [hO.1, key_four, Array.val_to_slice, Array.val_to_slice, Array.make_val, henc_ctx]
    have h2b : ProverRefine2.bytes [2#u8] = [2] := rfl
    rw [h2b]; exact congrArg Result.ok hb.symm
  obtain ⟨wrap, store0, store1, reserved, hstore0, hres_ok, hmn, hpb, hctx_r, hls, hnew, hasref⟩ :=
    reserve_and_build_fresh_store_ok_nk inst hash O hO hfresh hwrap
      (stmtBlk H p) (rowBlk H p s i 1) (rowBlk H p s i 2) (rowBlk H p s i 3) (rowBlk H p s i 4)
      mat ⟨_, hmat, rfl⟩
  have hdet : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
      (rowBlk H p s i 1) (rowBlk H p s i 2) (rowBlk H p s i 3) =
      Result.ok (aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.mk
        (rowBlk H p s i 1) (wrap (rowBlk H p s i 2)) (wrap (rowBlk H p s i 3))) := by
    obtain ⟨w', hnew', hdet'⟩ := deterministic_spend_fixture_ok hwrap
      (rowBlk H p s i 1) (rowBlk H p s i 2) (rowBlk H p s i 3) hn1 hn2 hn3
    have hw_eq : ∀ b, w' b = wrap b := fun b =>
      Result.ok_injective ((hnew' b).symm.trans (hnew b))
    simpa only [hw_eq] using hdet'
  have hls126 := derive_pool_v1_leaf_salt_refines inst hash O hO wrap hasref reserved
    (rowBlk H p s i 4) (stmtBlk H p) (rowBlk H p s i 1) (rowBlk H p s i 3) hmn hpb hctx_r hls 126#u8 0#u32
  have hls127 := derive_pool_v1_leaf_salt_refines inst hash O hO wrap hasref reserved
    (rowBlk H p s i 4) (stmtBlk H p) (rowBlk H p s i 1) (rowBlk H p s i 3) hmn hpb hctx_r hls 127#u8 0#u32
  have hnoise_salt : saltBlk H p s i 126#u8 = V2.Coupling.block (tagWord H p (H (List.ofFn p.bytes)) s (i, 0)) :=
    taggedSalt_eq H p s i fp 0
  obtain ⟨noised, hnoised_eq, _, _, _⟩ :=
    apply_hiding_noise_24_full_refines_nk inst hash O hO (saltBlk H p s i 126#u8) tr hwf _ cnt
      (by rw [hnoise_salt]; exact hseq)
  have hkey_eq (dom : Slice U8) : O (fColSeedKey dom (saltBlk H p s i 127#u8) (Array.to_slice enc)) =
      colSeedBlk H p s i dom := by
    unfold fColSeedKey colSeedBlk O
    simp only [Function.comp_apply, Array.val_to_slice, henc_ctx]
  obtain ⟨d_ex, hd_ex_run, _, hd_ex_val⟩ := derive_balanced_d_exact_nk inst hash O hO hless hrc
    (saltBlk H p s i 127#u8) (Array.to_slice enc) (by rw [hkey_eq]; exact hd_ok)
  obtain ⟨p1_ex, hp1_ex_run, _, hp1_ex_val⟩ := derive_balanced_h_padding_exact_nk inst hash O hO hless
    h1PadDom (saltBlk H p s i 127#u8) (Array.to_slice enc) (by rw [hkey_eq]; exact hh1_ok)
  obtain ⟨p2_ex, hp2_ex_run, _, hp2_ex_val⟩ := derive_balanced_h_padding_exact_nk inst hash O hO hless
    h2PadDom (saltBlk H p s i 127#u8) (Array.to_slice enc) (by rw [hkey_eq]; exact hh2_ok)
  have htag_s2 : transport.Variant.tag transport.Variant.S2 = Result.ok 2#u8 := rfl
  have hmap_ok : ∀ {A B E F : Type} {f : core.ops.function.FnOnce F E B} (x : A) (g : F),
      core.result.Result.map_err f (core.result.Result.Ok x) g = Result.ok (core.result.Result.Ok x) :=
    fun _ _ => rfl
  have hbr_ok : ∀ {A : Type} (x : A),
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) x) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue x) := fun _ => rfl
  unfold AspisV2ProverPin8.beforeHelpersNK at hbh
  simp only [eq_aspis_core_field_M31_Insts_CoreCloneClone, eq_aspis_core_field_M31_Insts_CoreFmtDebug,
    eq_aspis_core_field_M31_ZERO, eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy,
    eq_aspis_core_r0_merkle_C1_TAG, eq_aspis_core_r0_merkle_C2_TAG,
    eq_aspis_core_state_only_hiding_StateOnlyHidingContext_encode,
    eq_aspis_core_state_only_hiding_StateOnlyHidingContext_pool_v1_pair_forest_v1,
    eq_aspis_prover_state_only_entropy_ReservedStateOnlyAttemptSecrets_derive_pool_v1_leaf_salt_with_digest,
    eq_aspis_prover_state_only_entropy_StateOnlyAttemptSecrets_deterministic_spend_fixture,
    eq_aspis_prover_state_only_hiding_InMemoryStateOnlyMaskNonceStore_Insts_Aspis_proverState_only_hidingStateOnlyMaskNonceStore,
    eq_aspis_prover_state_only_hiding_InMemoryStateOnlyMaskNonceStore_Insts_CoreDefaultDefault_default,
    eq_aspis_statement_pool_v1_f5w24_trace_Trace24_Insts_CoreCloneClone_clone,
    eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes,
    eq_f5w24_prover_commit_c1_f5, eq_f5w24_prover_derive_salt_seed,
    eq_f5w24_prover_prove_f5w24_attempt_fixture_secret, eq_f5w24_prover_prove_f5w24_attempt_loop,
    eq_transport_Variant_coefficients, eq_transport_Variant_tag,
    show AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24 = activeMasksPin8 from rfl] at hbh
  rw [hpub, bind_ok, hmap_ok, bind_ok, hbr_ok, bind_ok] at hbh
  dsimp only at hbh
  rw [bind_lift, hstmt_dig, bind_ok, bind_lift, bind_lift] at hbh
  change Std.bind (f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
    (alloc.vec.Vec.deref pub_bytes) fixtureMaskNonceDom) _ = _ at hbh
  rw [hfix1, bind_ok, hctx_mk, bind_ok, henc, bind_ok, bind_lift, htag_s2, bind_ok,
    bind_lift, bind_lift, bind_lift] at hbh
  change Std.bind (inst.digest hash (Array.to_slice (Array.make 4#usize
    [privateAttemptDom, alloc.vec.Vec.deref pub_bytes, Array.to_slice (Array.make 1#usize [2#u8]),
     Array.to_slice enc]))) _ = _ at hbh
  rw [hbind_dig, bind_ok, bind_lift, bind_lift] at hbh
  change Std.bind (f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
    (alloc.vec.Vec.deref pub_bytes) fixtureFieldEntropyDom) _ = _ at hbh
  rw [hfix2, bind_ok, bind_lift, bind_lift] at hbh
  change Std.bind (f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
    (alloc.vec.Vec.deref pub_bytes) fixtureLeafSeedDom) _ = _ at hbh
  rw [hfix3, bind_ok, hdet, bind_ok, hstore0, bind_ok] at hbh
  change Std.bind (AspisV2ProverPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
    inst aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
    _ hash (rowBlk H p s i 4) (attemptContext (stmtBlk H p) (rowBlk H p s i 1)) store0) _ = _ at hbh
  rw [hres_ok, prod_bind_ok, hmap_ok, bind_ok, hbr_ok, bind_ok] at hbh
  dsimp only [attemptContext] at hls126 hls127
  change Std.bind (aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
    inst reserved hash
    { statement_digest := stmtBlk H p, mask_nonce := rowBlk H p s i 1,
      mask_layout_fingerprint := aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1,
      layout_factor_fingerprint := aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 }
    126#u8 0#u32) _ = _ at hbh
  rw [hls126, bind_ok, hmap_ok, bind_ok, hbr_ok, bind_ok] at hbh
  dsimp only at hbh
  rw [hls127, bind_ok, hmap_ok, bind_ok, hbr_ok, bind_ok] at hbh
  dsimp only at hbh
  dsimp only [saltBlk] at hnoised_eq hd_ex_run hp1_ex_run hp2_ex_run
  rw [trace24_clone_refines tr, bind_ok, hnoised_eq, bind_ok, bind_lift] at hbh
  change Std.bind (AspisV2ProverPin8.f5w24_prover.derive_balanced_d inst hash
    (modelLeafSalt O (rowBlk H p s i 4) (stmtBlk H p) (rowBlk H p s i 1) (rowBlk H p s i 3) 127#u8 0#u32)
    (Array.to_slice enc) activeMasksPin8) _ = _ at hbh
  rw [hd_ex_run, bind_ok, hbr_ok, bind_ok] at hbh
  dsimp only at hbh
  rw [bind_lift, bind_lift] at hbh
  change Std.bind (AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding inst hash h1PadDom
    (modelLeafSalt O (rowBlk H p s i 4) (stmtBlk H p) (rowBlk H p s i 1) (rowBlk H p s i 3) 127#u8 0#u32)
    (Array.to_slice enc) activeMasksPin8) _ = _ at hbh
  rw [hp1_ex_run, bind_ok, hbr_ok, bind_ok] at hbh
  dsimp only at hbh
  rw [bind_lift, bind_lift] at hbh
  change Std.bind (AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding inst hash h2PadDom
    (modelLeafSalt O (rowBlk H p s i 4) (stmtBlk H p) (rowBlk H p s i 1) (rowBlk H p s i 3) 127#u8 0#u32)
    (Array.to_slice enc) activeMasksPin8) _ = _ at hbh
  rw [hp2_ex_run, bind_ok, hbr_ok, bind_ok] at hbh
  dsimp only at hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
  obtain ⟨cf7, _, hbh⟩ := bind_ok_inv hbh
  cases cf7 with
  | Break e =>
    cases e with
    | Ok inf => cases inf
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hbh
  | Continue val7 =>
    obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
    obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
    obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
    obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
    obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
    obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
    obtain ⟨_, _, hbh⟩ := bind_ok_inv hbh
    obtain ⟨cf8, _, hbh⟩ := bind_ok_inv hbh
    cases cf8 with
    | Break e =>
      cases e with
      | Ok inf => cases inf
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hbh
    | Continue val8 =>
      have hu := core.result.Result.Ok.inj (Result.ok_injective hbh)
      subst hu
      have hd_eq : ∀ r : Fin 1024,
          (colRowDraw O (O (fColSeedKey maskDDomain (saltBlk H p s i 127#u8) (Array.to_slice enc))) r).get
            (by rw [hkey_eq]; exact hd_ok r) =
          (drawAt H p s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H p s i husable _) := by
        intro r
        have h1 : colRowDraw O (O (fColSeedKey maskDDomain (saltBlk H p s i 127#u8) (Array.to_slice enc))) r =
            drawAt H p s i ⟨2048 + r.val, by omega⟩ := by
          rw [hkey_eq]
          exact colRowDraw_eq_drawAt H p s i fp 2 maskDDomain maskDDom_eq' r
        exact Option.some.inj ((Option.some_get _).trans (h1.trans (Option.some_get _).symm))
      have hp1_eq : ∀ r : Fin 1024,
          (colRowDraw O (O (fColSeedKey h1PadDom (saltBlk H p s i 127#u8) (Array.to_slice enc))) r).get
            (by rw [hkey_eq]; exact hh1_ok r) =
          (drawAt H p s i ⟨r.val, by omega⟩).get (allRowsNK H p s i husable _) := by
        intro r
        have h1 : colRowDraw O (O (fColSeedKey h1PadDom (saltBlk H p s i 127#u8) (Array.to_slice enc))) r =
            drawAt H p s i ⟨r.val, by omega⟩ := by
          rw [hkey_eq]
          simpa using colRowDraw_eq_drawAt H p s i fp 0 h1PadDom h1PadDom_eq' r
        exact Option.some.inj ((Option.some_get _).trans (h1.trans (Option.some_get _).symm))
      have hp2_eq : ∀ r : Fin 1024,
          (colRowDraw O (O (fColSeedKey h2PadDom (saltBlk H p s i 127#u8) (Array.to_slice enc))) r).get
            (by rw [hkey_eq]; exact hh2_ok r) =
          (drawAt H p s i ⟨1024 + r.val, by omega⟩).get (allRowsNK H p s i husable _) := by
        intro r
        have h1 : colRowDraw O (O (fColSeedKey h2PadDom (saltBlk H p s i 127#u8) (Array.to_slice enc))) r =
            drawAt H p s i ⟨1024 + r.val, by omega⟩ := by
          rw [hkey_eq]
          simpa using colRowDraw_eq_drawAt H p s i fp 1 h2PadDom h2PadDom_eq' r
        exact Option.some.inj ((Option.some_get _).trans (h1.trans (Option.some_get _).symm))
      refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
      · simpa only [hd_eq] using hd_ex_val r
      · simpa only [hp1_eq] using hp1_ex_val r
      · simpa only [hp2_eq] using hp2_ex_val r

/-! ### 2. Exact `jointVecNK` coordinate matching for `D` (balancing at row `960` / coeff `15`) -/

private theorem swap_15_eq_960 : Payment.swapDigits (15 : Fin 1024) = 960 := by decide
private theorem swap_960_eq_15 : Payment.swapDigits (960 : Fin 1024) = 15 := by decide

private theorem logical_block_nk' (b : Fin 3) (j : Fin 1024) :
    logical ⟨1024 * b.val + j.val, by omega⟩ =
      ⟨1024 * b.val + (Payment.swapDigits j).val, by omega⟩ := by
  apply Fin.ext
  unfold logical
  have hdiv : (1024 * b.val + j.val) / 1024 = b.val := by omega
  have hmod : (1024 * b.val + j.val) % 1024 = j.val := by omega
  dsimp only
  rw [hdiv]
  congr 1
  have hfin : (⟨(1024 * b.val + j.val) % 1024, Nat.mod_lt _ (by decide)⟩ : Fin 1024) = j := Fin.ext hmod
  rw [hfin]

private theorem selected_imp_maskCol5 (j : Fin 1024) (hsel : V2.ZK5.Concrete.selected j.val = true) :
    ∃ k : Fin 280, (V2.ZK5.Concrete.maskCol k).val = 2048 + j.val := by
  have hj : (((64 ≤ j.val ∧ j.val < 320) ∨ 960 ≤ j.val) ∧ j.val % 16 < 14) := by
    simpa [V2.ZK5.Concrete.selected] using hsel
  have hj_lt := j.isLt
  let i : ℕ := if j.val < 320 then (j.val - 64) / 32 else 8 + (j.val - 960) / 32
  let r : ℕ := if j.val < 320 then (j.val - 64) % 32 else (j.val - 960) % 32
  let h : ℕ := if r < 14 then r else r - 2
  have hi_lt : i < 10 := by dsimp [i]; split_ifs <;> omega
  have hr_range : r < 14 ∨ (16 ≤ r ∧ r < 30) := by dsimp [r]; split_ifs <;> omega
  have hh_lt : h < 28 := by dsimp [h]; split_ifs <;> omega
  have hmi : V2.ZK5.Concrete.maskIndex i h = j.val := by
    unfold V2.ZK5.Concrete.maskIndex; dsimp [i, h, r]; split_ifs <;> omega
  let k : Fin 280 := if hh0 : h = 0 then ⟨270 + i, by omega⟩ else ⟨27 * i + (h - 1), by omega⟩
  refine ⟨k, ?_⟩
  change 2048 + V2.ZK5.Concrete.maskIndex _ _ = 2048 + j.val
  congr 1
  by_cases hh0 : h = 0
  · simp only [k, dite_eq_left hh0, show ¬ (270 + i < 270) by omega, ite_false,
      show 270 + i - 270 = i by omega, ← hh0]; exact hmi
  · simp only [k, dite_eq_right hh0, show 27 * i + (h - 1) < 270 by omega, ite_true,
      show (27 * i + (h - 1)) / 27 = i by omega, show (27 * i + (h - 1)) % 27 + 1 = h by omega]; exact hmi

private theorem scatter_eq_single_nk {n : ℕ} (f : Fin n → Fin 3072)
    (v : V F n) (idx : Fin 3072) :
    scatterNK f v idx = ∑ k : Fin n, if idx = f k then v k else 0 := by
  simp only [scatterNK, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

theorem maskCorrectedNK_eq_arith (pts : V2.ZK5.Concrete.Points)
    (v : (Fin 2362 → F) × (Fin 280 → F)) :
    (V2.NKWallet.Mask.RealArithNK.correctedNK pts v).val =
      V2.NKWallet.Arith.correctedNK pts v := by
  apply Prod.ext
  · funext k
    change v.1 k - (V2.NKWallet.Mask.RealArithNK.adjustNK
      (V2.ZK5.Concrete.balance ((blocksNK pts).random v))).1 k =
      v.1 k - ∑ m : Fin 3, if k = V2.NKWallet.Arith.lastSlotNK m then balanceNK pts v m else 0
    congr 1
    unfold V2.NKWallet.Mask.RealArithNK.adjustNK
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    apply Finset.sum_congr rfl; intro m _
    have hls : V2.NKWallet.Mask.RealArithNK.lastSlotNK m = V2.NKWallet.Arith.lastSlotNK m := by
      apply spareColNK_inj
      apply Fin.ext
      exact ((V2.NKWallet.Mask.RealArithNK.correctionSiteNK m).choose_spec).trans
        (V2.NKWallet.Arith.lastSlotNK_site m).symm
    rw [hls]
    have hbal : V2.ZK5.Concrete.balance ((blocksNK pts).random v) m = balanceNK pts v m := rfl
    rw [hbal]
    by_cases hkm : k = V2.NKWallet.Arith.lastSlotNK m
    · rw [ite_eq_left hkm, ite_eq_left hkm, mul_one]
    · rw [ite_eq_right hkm, ite_eq_right hkm, mul_zero]
  · exact V2.NKWallet.Mask.RealArithNK.selectedUnchangedNK pts v

theorem correctedNK_spare_eq_drawNK (H : MultiRho3.Hash) (p : Forest.Derivation.Public)
    (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layoutNK (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (pts : V2.ZK5.Concrete.Points) (k : Fin 2362) :
    let raw := fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j)
    let g : Fin 3072 → F := fun r => (drawAt H p s i r).get (allRowsNK H p s i ok r)
    (V2.NKWallet.Mask.RealArithNK.correctedNK pts (takeNK (Ydraw e₀ (layoutNK raw)))).val.1 k =
      if (spareColNK k).val % 1024 =
          V2.NKWallet.Arith.correctionRowNK ⟨(spareColNK k).val / 1024, by have := (spareColNK k).isLt; omega⟩
      then
        g (logical (spareColNK k)) -
          ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24NK t.val),
            g ⟨1024 * ((spareColNK k).val / 1024) + t.val, by have := (spareColNK k).isLt; omega⟩
      else g (logical (spareColNK k)) := by
  intro raw g
  have htake : takeNK (Ydraw e₀ (layoutNK raw)) =
      (fun m : Fin 2362 => g (logical (spareColNK m)),
       fun m : Fin 280 => g (logical (V2.ZK5.Concrete.maskCol m))) := by
    apply Prod.ext <;> funext m
    · have h1 := spareNK H p s i ok m
      exact Option.some.inj (h1.symm.trans (Option.some_get _).symm)
    · have h1 := selectedValueNK H p s i ok m
      exact Option.some.inj (h1.symm.trans (Option.some_get _).symm)
  rw [maskCorrectedNK_eq_arith, htake]
  exact V2.NKWallet.Arith.correctedNK_spare_eq pts g k

/-- Exact coordinate formula for `jointVecNK` at block `2` (the `D` mask column):
equals `absF u.dc[j]` for every `j : Fin 1024`. -/
theorem jointVecNK_block2_eq_dc
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layoutNK (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (d_rows d_coeffs : Array Quintic 1024#usize)
    (hd_exact : ∀ r : Fin 1024,
      absF (d_rows.val[r.val]'(by rw [d_rows.property]; exact r.isLt)) =
        if r.val = 960 then
          (drawAt H p s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H p s i ok _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24NK t.val),
              (drawAt H p s i ⟨2048 + t.val, by omega⟩).get (allRowsNK H p s i ok _)
        else (drawAt H p s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H p s i ok _))
    (hd_coeff : ∀ j : Fin 1024,
      d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt) =
        d_rows.val[(Payment.swapDigits j).val]'(by rw [d_rows.property]; exact (Payment.swapDigits j).isLt))
    (act : V F 430) (j : Fin 1024) :
    let raw := fun k => expansionWord H p (H (List.ofFn p.bytes)) s (i, k)
    jointVecNK e₀ (layoutNK raw) act (atCol 2 j) =
      absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)) := by
  intro raw
  let pts : V2.ZK5.Concrete.Points := defaultPointsNK
  rw [← jointVecNK_eq e₀ pts (layoutNK raw) act]
  unfold togetherNK
  simp only [Pi.add_apply, scatter_eq_single_nk]
  have hact0 : (∑ k : Fin 430, if atCol 2 j = activeColNK k then act k else 0) = 0 := by
    apply Finset.sum_eq_zero; intro k _
    have hlt : (activeColNK k).val < 2048 := by
      unfold activeColNK
      dsimp only
      have hspec := (V2.ZK5.Concrete.column_spec (fun m => !inactiveBoolNK m) (k.val % 215)).1
      have hdiv : k.val / 215 < 2 := by omega
      omega
    have hne : atCol 2 j ≠ activeColNK k := fun h => by
      have := congrArg Fin.val h; simp [atCol] at this; omega
    rw [ite_eq_right hne]
  rw [hact0, add_zero, hd_coeff j, hd_exact (Payment.swapDigits j)]
  by_cases hsel : V2.ZK5.Concrete.selected j.val = true
  · obtain ⟨k0, hk0⟩ := selected_imp_maskCol5 j hsel
    have hm_eq : atCol 2 j = V2.ZK5.Concrete.maskCol k0 := Fin.ext (by simp [atCol, hk0])
    have hsp0 : (∑ k : Fin 2362, if atCol 2 j = spareColNK k then
        (V2.NKWallet.Mask.RealArithNK.correctedNK pts (takeNK (Ydraw e₀ (layoutNK raw)))).val.1 k else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      rw [ite_eq_right (fun h => separate_nk k k0 (h.symm.trans hm_eq))]
    rw [hsp0, zero_add, Finset.sum_eq_single k0]
    · rw [ite_eq_left hm_eq]
      have hu2 : (V2.NKWallet.Mask.RealArithNK.correctedNK pts (takeNK (Ydraw e₀ (layoutNK raw)))).val.2 k0 =
          (takeNK (Ydraw e₀ (layoutNK raw))).2 k0 := congrFun (selectedUnchangedNK _ _) k0
      rw [hu2]
      have hselv := selectedValueNK H p s i ok k0
      have hval : (takeNK (Ydraw e₀ (layoutNK raw))).2 k0 =
          (drawAt H p s i (logical (V2.ZK5.Concrete.maskCol k0))).get (allRowsNK H p s i ok _) :=
        Option.some.inj (hselv.symm.trans (Option.some_get (allRowsNK H p s i ok _)).symm)
      have hj_ne960 : (Payment.swapDigits j).val ≠ 960 := by
        intro hz
        have h15 : j = 15 := by
          have := congrArg Payment.swapDigits (Fin.ext hz : Payment.swapDigits j = 960)
          rw [Payment.involution, swap_960_eq_15] at this; exact this
        subst h15; simp [V2.ZK5.Concrete.selected] at hsel
      have hlog : logical (V2.ZK5.Concrete.maskCol k0) = ⟨2048 + (Payment.swapDigits j).val, by omega⟩ := by
        rw [← hm_eq]; exact logical_block_nk' 2 j
      rw [hval, ite_eq_right hj_ne960]
      simp only [hlog]
    · intro k _ hne; rw [ite_eq_right (fun h => hne (maskCol5_inj (h.symm.trans hm_eq)))]
    · intro h; exact absurd (Finset.mem_univ k0) h
  · have hnot : (!V2.ZK5.Concrete.selected j.val) = true := by simp [hsel]
    obtain ⟨idx, hidx⟩ := V2.ZK5.Concrete.member V2.ZK5.Concrete.spareSize j.isLt hnot
    let k0 : Fin 2362 := ⟨1618 + idx.val, by omega⟩
    have hsp_eq : atCol 2 j = spareColNK k0 := by
      apply Fin.ext
      simp only [atCol, spareColNK, k0, dite_eq_right (show ¬ (1618 + idx.val < 1618) by omega),
        V2.ZK5.Concrete.spareIndex, Nat.add_sub_cancel_left, hidx]
      rfl
    have hm0 : (∑ k : Fin 280, if atCol 2 j = V2.ZK5.Concrete.maskCol k then
        (V2.NKWallet.Mask.RealArithNK.correctedNK pts (takeNK (Ydraw e₀ (layoutNK raw)))).val.2 k else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      rw [ite_eq_right (fun h => separate_nk k0 k (hsp_eq.symm.trans h))]
    rw [hm0, add_zero, Finset.sum_eq_single k0]
    · rw [ite_eq_left hsp_eq, correctedNK_spare_eq_drawNK H p s i ok pts k0]
      have hdiv : (spareColNK k0).val / 1024 = 2 := by rw [← hsp_eq]; simp [atCol]; omega
      have hmod : (spareColNK k0).val % 1024 = j.val := by rw [← hsp_eq]; simp [atCol]; omega
      have hcr : V2.NKWallet.Arith.correctionRowNK ⟨(spareColNK k0).val / 1024, by have := (spareColNK k0).isLt; omega⟩ = 15 := by
        have hb2 : (⟨(spareColNK k0).val / 1024, by have := (spareColNK k0).isLt; omega⟩ : Fin 3) = 2 := Fin.ext hdiv
        rw [hb2]; rfl
      have hlog : logical (spareColNK k0) = ⟨2048 + (Payment.swapDigits j).val, by omega⟩ := by
        rw [← hsp_eq]; exact logical_block_nk' 2 j
      have hj15_iff : (j.val = 15) ↔ ((Payment.swapDigits j).val = 960) := by
        constructor
        · intro h; have : j = 15 := Fin.ext h; subst this; decide
        · intro h; have : Payment.swapDigits j = 960 := Fin.ext h
          have := congrArg Payment.swapDigits this
          rw [Payment.involution, swap_960_eq_15] at this; exact congrArg Fin.val this
      have hcond : ((spareColNK k0).val % 1024 = 15) ↔ ((Payment.swapDigits j).val = 960) := by
        rw [hmod]; exact hj15_iff
      dsimp only
      rw [hcr]
      by_cases hz : (Payment.swapDigits j).val = 960
      · rw [ite_eq_left (hcond.mpr hz), ite_eq_left hz]
        simp only [hlog, hdiv]
      · rw [ite_eq_right (mt hcond.mp hz), ite_eq_right hz]
        simp only [hlog]
    · intro k _ hne; rw [ite_eq_right (fun h => hne (spareColNK_inj (h.symm.trans hsp_eq)))]
    · intro h; exact absurd (Finset.mem_univ k0) h

/-- Exact equality `c1Col32 u.coeffs u.dc = (realArithNK e₀ a t actOf).first (W.expansion i)`. -/
theorem c1Col32_eq_firstNK
    (H : MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (actOf : ActiveFnNK)
    (ok : usable e₀ (layoutNK (fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k))))
    (tr : Trace24) (u : HelpersIn)
    (hnoised : ∀ c r, rawRows u.noised c r =
      (Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr))) +
        V2.NKWallet.Mask.RealArithNK.freeMapNK
          (Wire.Joint.X (layoutNK (fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)))))
        c (IOP.Payment.rowOrder r))
    (hbase : ∀ c : ℕ, (hc : c < 27) → ∀ r : Fin 1024,
      (u.coeffs.val[c]'(by rw [u.coeffs.property]; exact hc)).val[r.val]'(by
        rw [(u.coeffs.val[c]'(by rw [u.coeffs.property]; exact hc)).property]; exact r.isLt) =
        traceCell u.noised c (Payment.swapDigits r).val)
    (hd_exact : ∀ r : Fin 1024,
      absF (u.d.val[r.val]'(by rw [u.d.property]; exact r.isLt)) =
        if r.val = 960 then
          (drawAt H a.bytes s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H a.bytes s i ok _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24NK t.val),
              (drawAt H a.bytes s i ⟨2048 + t.val, by omega⟩).get (allRowsNK H a.bytes s i ok _)
        else (drawAt H a.bytes s i ⟨2048 + r.val, by omega⟩).get (allRowsNK H a.bytes s i ok _))
    (hd_coeff : ∀ j : Fin 1024, u.dc.val[j.val]'(by rw [u.dc.property]; exact j.isLt) =
      u.d.val[(Payment.swapDigits j).val]'(by rw [u.d.property]; exact (Payment.swapDigits j).isLt)) :
    let t := Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr)))
    let W := permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s
    c1Col32 u.coeffs u.dc = (realArithNK e₀ a t actOf).first (W.expansion i) := by
  intro t W
  funext c j
  unfold c1Col32 realArithNK
  dsimp only
  by_cases hc : c.val < 27
  · rw [dite_eq_left hc, dite_eq_left hc]
    rw [hbase c.val hc j]
    change rawRows u.noised ⟨c.val, hc⟩ (Payment.swapDigits j) = _
    rw [hnoised ⟨c.val, hc⟩ (Payment.swapDigits j)]
    have hord : Payment.rowOrder (Payment.swapDigits j) = Payment.number.symm j := by
      change Payment.perm (Payment.number.symm (Payment.swapDigits j)) = Payment.number.symm j
      rw [ZK3.P15.perm_number_symm, Payment.involution]
    have hW : W.expansion i = layoutNK (fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)) := rfl
    rw [hord, Online.Wire.coeffs, add_comm, ← hW]
  · rw [dite_eq_right hc, dite_eq_right hc]
    rw [Online.Wire.coeffs, face, Equiv.apply_symm_apply]
    have hW : W.expansion i = layoutNK (fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)) := rfl
    rw [hW, jointVecNK_block2_eq_dc H a.bytes s i ok u.d u.dc hd_exact hd_coeff 0 j]
    let q := u.dc.val[j.val]'(by rw [u.dc.property]; exact j.isLt)
    let k : Fin 5 := ⟨c.val - 27, by omega⟩
    change absM31 (q.val[k.val]'(by rw [q.property]; exact k.isLt)) = V2.ZK5.Concrete.Fibre.Base.proj k (absF q)
    have hbasis : ∀ {f : Polynomial M} (h : f ≠ 0) {n : ℕ} (d : f.natDegree = n) (x : Fin n → M),
        (Payload.basis h d).symm x =
          ∑ i : Fin n, algebraMap M (AdjoinRoot f) (x i) * AdjoinRoot.root f ^ i.val := by
      intro f h n d x
      let b := AdjoinRoot.powerBasis h
      have eq : b.dim = n := (AdjoinRoot.powerBasis_dim h).trans d
      let e := finCongr eq
      change b.basis.equivFun.symm (fun i => x (e i)) = _
      rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro i _
      rw [PowerBasis.basis_eq_pow, Algebra.smul_def]; rfl
    have hpb : Payload.quinticBasis (absF q) = fun r : Fin 5 => absM31 (ProverRefine2.limb q r.val) := by
      apply Payload.quinticBasis.symm.injective
      rw [Equiv.symm_apply_apply, Payload.quinticBasis, hbasis]
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Nat.reduceAdd,
        pow_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      unfold absF eval5; simp only [← add_assoc]
    have hk := congrFun hpb k
    change _ = Payload.quinticBasis (absF q) k
    rw [hk]; unfold ProverRefine2.limb
    rw [List.getElem?_eq_getElem (by rw [q.property]; exact k.isLt)]; rfl

#print axioms beforeHelpersNK_exact_d_pad
#print axioms jointVecNK_block2_eq_dc
#print axioms c1Col32_eq_firstNK

end V2.NKWallet.Join.ArithExactMasksNK
