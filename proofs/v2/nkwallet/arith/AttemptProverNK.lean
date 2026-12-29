import nkwallet.arith.ArithBalancedNK
import nkwallet.arith.ArithNoiseNK
import nkwallet.arith.CommitHelpersProverNK
import nkwallet.arith.OpeningProverNK
import AttemptComposeRefine

/-!
# V2-PIN-8 Single-Attempt Prover Refinement (`AttemptProverNK`)

Refines `AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt` end-to-end against
`AspisV2ProverPin8/Funs.lean` (`4c82b27d`), composing:
1. `reserve_and_build_fresh_store_ok_nk` (parameterized by the `mask`-lane
   `build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref` contract),
2. `prove_f5w24_attempt_nk_refines_to_commit_helpers` (wiring `ArithNoiseNK`,
   `ArithBalancedNK`, and `CheckpointsNK.beforeHelpersNK`),
3. `prove_f5w24_attempt_nk_refines_wire` (composing with `CommitHelpersProverNK` and
   `OpeningProverNK` into the exact abort-or-65,372-byte wire theorem).
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.Helper3
open V2.NKWallet.Arith.ProverLeaf
open V2.ZK V2.ZK3.Concrete V2.ZK3.Honest.Trial
open V2.ZK.Hybrid.Lazy.Forest V2.ZK.Hybrid.Lazy.Forest.Derivation
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic AspisV2Prover.aspis_core.field.decic
open AspisV2Prover.aspis_statement.pool_v1.f5w24_types
open AspisV2Prover.aspis_statement.pool_v1.f5w24_trace
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open AspisV2Prover.aspis_prover.state_only_hiding
open AspisV2Prover.aspis_prover.state_only_entropy
open AspisV2Prover.f5w24_prover AspisV2Prover.f5w24_format AspisV2Prover.f5w24_verify AspisV2Prover.r1_wire
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest
  c1Col32 c2Col10 foldedCol10 certSumcheckTrace modelLeafSalt

private theorem rbind_ok {α β : Type} (x : α) (f : α → Aeneas.Std.Result β) :
    (Aeneas.Std.Result.ok x >>= f) = f x := bind_ok x f

private theorem rbind_lift {α β : Type} (x : α) (f : α → Aeneas.Std.Result β) :
    (lift x >>= f) = f x := bind_lift x f

private theorem spec_elim {α : Type} {x : Result α} {P : α → Prop}
    (h : x ⦃ a => P a ⦄) : ∃ a, x = Result.ok a ∧ P a := by
  cases x with
  | ret a => exact ⟨a, rfl, (Aeneas.Std.WP.spec_ok a).mp h⟩
  | vis e k => exact absurd h (by simp [Aeneas.Std.WP.spec_vis])
  | div => exact absurd h (by simp [Aeneas.Std.WP.spec_div])

private theorem len_1024 {α : Type} (a : Array α 1024#usize) : a.val.length = 1024 := a.property

private theorem canonF_fin5 (q : Quintic) (hq : CanonF q) (k : Fin 5) :
    CanonM31 (q.val[k.val]'(by rw [q.property]; exact k.isLt)) := by
  unfold CanonF limb at hq
  fin_cases k
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 0 < q.val.length)] using hq.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 1 < q.val.length)] using hq.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 2 < q.val.length)] using hq.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 3 < q.val.length)] using hq.2.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 4 < q.val.length)] using hq.2.2.2.2

private theorem partialEqArray_u8_eq {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = Result.ok (decide (a = b)) := by
  have hall : ∀ (l1 l2 : List U8), l1.length = l2.length →
      List.allM (fun (p : U8 × U8) => do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne p.1 p.2; Result.ok (decide (¬ b)))
        (List.zip l1 l2) = Result.ok (decide (l1 = l2)) := by
    intro l1; induction l1 with
    | nil => intro l2 hlen; cases l2 with | nil => rfl | cons _ _ => simp at hlen
    | cons x l1t ih =>
      intro l2 hlen; cases l2 with | nil => simp at hlen | cons y l2t =>
        have hlen' : l1t.length = l2t.length := by simpa using hlen
        have hne : liftFun2 core.cmp.impls.PartialEqU8.ne x y = Result.ok (decide (x ≠ y)) := by
          simp [core.cmp.impls.PartialEqU8.ne, liftFun2]
        simp only [List.zip_cons_cons, List.allM]
        rw [show (do let b_1 ← liftFun2 core.cmp.impls.PartialEqU8.ne x y; Result.ok (decide (¬ b_1 = true))) =
            Result.ok (decide (x = y)) by rw [hne, bind_ok]; by_cases h : x = y <;> simp [h]]
        refine (bind_ok (decide (x = y)) _).trans ?_
        by_cases h : x = y
        · subst h; simp only [decide_true]; rw [ih l2t hlen']; simp [List.cons.injEq]
        · simp [h]; rfl
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.length = b.length := by change a.val.length = b.val.length; rw [a.property, b.property]
  rw [ite_eq_left hlen]
  have hres := hall a.val b.val (by rw [a.property, b.property])
  have heq : (a = b) ↔ (a.val = b.val) := ⟨congrArg (fun x : Array U8 N => x.val), Aeneas.Std.Array.ext a b⟩
  rw [show decide (a = b) = decide (a.val = b.val) from decide_eq_decide.mpr heq]
  exact hres

private theorem partialEqArray_u8_ne (a b : Block) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = Result.ok (decide (a ≠ b)) := by
  unfold core.array.equality.PartialEqArray.ne
  rw [partialEqArray_u8_eq, rbind_ok]
  by_cases h : a = b <;> simp [h]

private theorem vec_from_elem_27_ok (a : Array M31 1024#usize) :
    ∃ v : alloc.vec.Vec (Array M31 1024#usize),
      alloc.vec.from_elem (core.clone.CloneArray 1024#usize M31.Insts.CoreCloneClone) a 27#usize =
        Result.ok v ∧ v.val.length = 27 := by
  have hm31 : ∀ x : M31, M31.Insts.CoreCloneClone.clone x = Result.ok x := fun _ => rfl
  have ha : (core.clone.CloneArray 1024#usize M31.Insts.CoreCloneClone).clone a = Result.ok a := by
    unfold core.clone.CloneArray; dsimp only
    obtain ⟨a', ha', heq⟩ := spec_elim (core.array.CloneArray.clone_spec M31.Insts.CoreCloneClone a (fun x _ => hm31 x))
    rw [ha', ← heq]
  obtain ⟨v, hv, hrep⟩ := spec_elim (alloc.vec.from_elem_spec
    (core.clone.CloneArray 1024#usize M31.Insts.CoreCloneClone) a 27#usize ha)
  exact ⟨v, hv, hrep.2⟩

def sumInputNK {H : Type} (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (pub : PairForestTerminalStatement24) (lo hi : SharedLoPoints) (u : HelpersIn) :=
  AspisV2ProverPin8.beforeSumNK inst pub hash true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded
    u.noised u.base u.d u.pad1 u.pad2

def replayInputNK {H : Type} (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (pub : PairForestTerminalStatement24) (lo hi : SharedLoPoints) (u : HelpersIn) :=
  continueAt (AspisV2ProverPin8.beforeOpeningNK inst pub hash true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs
    u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2) fun v =>
      AspisV2ProverPin8.beforeReplayNK inst pub hash true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs
        u.dc v.c2 v.a1 v.a2 v.sem v.state v.alpha v.z0 v.z1 v.z2

theorem reserve_and_build_fresh_store_ok_nk {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H) (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (hbt : FreshBTreeSetInsertSpec) (hz : ZeroizingSpec)
    (stmt_digest mask_nonce field_entropy leaf_seed binding : Block)
    (mat : AspisV2Prover.aspis_prover.state_only_hiding.StateOnlyMaskMaterial)
    (hmat : ∃ pr : AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce,
      AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
        inst
        AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        hash binding (attemptContext stmt_digest mask_nonce) field_entropy
        { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
        Result.ok (core.result.Result.Ok mat, pr) ∧
      pr.consumed = true) :
    ∃ (wrap : Block → zeroize.Zeroizing Block)
      (store0 store1 : AspisV2Prover.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore)
      (reserved : AspisV2Prover.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets),
      AspisV2Prover.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default =
        Result.ok store0 ∧
      AspisV2ProverPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
        inst
        AspisV2Prover.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        { mask_nonce, field_mask_entropy := wrap field_entropy, leaf_salt_seed := wrap leaf_seed }
        hash binding (attemptContext stmt_digest mask_nonce) store0 =
        Result.ok (core.result.Result.Ok (reserved, mat), store1) ∧
      reserved.mask_nonce = mask_nonce ∧
      reserved.precommit_binding = binding ∧
      reserved.reserved_context = attemptContext stmt_digest mask_nonce ∧
      reserved.leaf_salt_seed = wrap leaf_seed ∧
      (∀ x, zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) x = Result.ok (wrap x)) ∧
      (∀ x, zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (wrap x) =
        Result.ok (Array.to_slice x)) := by
  rcases hz with ⟨wrap, hnew, hderef, hasref, hzero⟩
  obtain ⟨store0, store1, hdef, hres⟩ :=
    in_memory_nonce_store_accepts_any_fresh_pair hbt stmt_digest mask_nonce
  obtain ⟨pr, hpr_eq, hpr_cons⟩ := hmat
  obtain ⟨enc, _, henc, _⟩ := context_encode_refines stmt_digest mask_nonce
  let ctx := attemptContext stmt_digest mask_nonce
  let s3 := Array.to_slice (Array.make 4#usize [
    AspisV2Prover.aspis_prover.state_only_entropy.POOL_V1_SOURCE_SEED_DOMAIN,
    Array.to_slice binding, Array.to_slice enc, Array.to_slice field_entropy])
  obtain ⟨_, hzero_ok⟩ := hzero field_entropy
  let reserved : AspisV2Prover.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets :=
    { mask_nonce := mask_nonce
      precommit_binding := binding
      reserved_context := ctx
      leaf_salt_seed := wrap leaf_seed
      source_mask_seed := wrap (O (keyBytes s3)) }
  refine ⟨wrap, store0, store1, reserved, hdef, ?_, rfl, rfl, rfl, rfl, hnew, hasref⟩
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
  simp only [eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1, eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1, eq_aspis_prover_state_only_entropy_PreReservedNonce_Insts_Aspis_proverState_only_hidingStateOnlyMaskNonceStore, eq_aspis_core_state_only_hiding_StateOnlyHidingContext_encode, eq_aspis_prover_state_only_entropy_POOL_V1_SOURCE_SEED_DOMAIN]
  dsimp only [attemptContext]
  rw [partialEqArray_u8_ne mask_nonce mask_nonce, bind_ok]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  change (do
    let (b1, nonce_store1) ←
      AspisV2Prover.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
        store0 stmt_digest mask_nonce
    if b1 then do
      let a ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref _ (wrap field_entropy)
      let (r, pre_reserved) ←
        AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
          inst
          AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
          hash binding ctx a
          ({ statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } : AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if pre_reserved.consumed then do
          let s ← lift (Array.to_slice binding)
          let a1 ← AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.encode ctx
          let s1 ← lift (Array.to_slice a1)
          let s2 ← zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref _ _ (wrap field_entropy)
          let s3' ← lift (Array.to_slice (Array.make 4#usize [AspisV2Prover.aspis_prover.state_only_entropy.POOL_V1_SOURCE_SEED_DOMAIN, s, s1, s2]))
          let a2 ← inst.digest hash s3'
          let source_mask_seed ← zeroize.Zeroizing.new _ a2
          let _ ← zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize _ (wrap field_entropy)
          Result.ok (core.result.Result.Ok (({ mask_nonce, precommit_binding := binding, reserved_context := ctx, leaf_salt_seed := wrap leaf_seed, source_mask_seed } : AspisV2Prover.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets), val), nonce_store1)
        else Result.ok (core.result.Result.Err AspisV2Prover.aspis_prover.state_only_hiding.StateOnlyMaskBuildError.ReusedMaskNonce, nonce_store1)
      | core.ops.control_flow.ControlFlow.Break res_err =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (AspisV2Prover.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets × AspisV2Prover.aspis_prover.state_only_hiding.StateOnlyMaskMaterial)
          (core.convert.FromSame AspisV2Prover.aspis_prover.state_only_hiding.StateOnlyMaskBuildError) res_err
        Result.ok (r1, nonce_store1)
    else Result.ok (core.result.Result.Err AspisV2Prover.aspis_prover.state_only_hiding.StateOnlyMaskBuildError.ReusedMaskNonce, nonce_store1)) = _
  rw [hres, rbind_ok]
  simp only [↓reduceIte]
  rw [hderef field_entropy, rbind_ok, hpr_eq, rbind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, rbind_ok, hpr_cons, ↓reduceIte, rbind_lift]
  have henc' : AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.encode ctx = Result.ok enc := henc
  rw [henc', rbind_ok, hasref field_entropy, rbind_ok, hO.1, rbind_ok,
    hnew (O (keyBytes s3)), rbind_ok, hzero_ok, rbind_ok]

theorem prove_f5w24_attempt_nk_refines_to_commit_helpers {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (hlt : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (hbt : FreshBTreeSetInsertSpec) (hz : ZeroizingSpec) (hbox : BoxArray27InitSpec)
    («public» : AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (pub_bytes : alloc.vec.Vec U8)
    (hpub : AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes «public» =
      Result.ok (core.result.Result.Ok pub_bytes))
    (trace : Trace24) (hwf : Trace24WF trace)
    (shared1024 shared256 : AspisV2Prover.f5w24_prover.SharedLoPoints) (seed : Block) :
    let pub_s := alloc.vec.Vec.deref pub_bytes
    let stmt_digest := O (bytes pub_s.val)
    let mask_nonce := O (bytes fixtureMaskNonceDom.val ++ bytes seed.val ++ bytes pub_s.val ++ [2])
    let field_entropy := O (bytes fixtureFieldEntropyDom.val ++ bytes seed.val ++ bytes pub_s.val ++ [2])
    let leaf_seed := O (bytes fixtureLeafSeedDom.val ++ bytes seed.val ++ bytes pub_s.val ++ [2])
    let ctxBytes := [1] ++ octets (value stmt_digest) ++
      (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints)
    let binding := O (bytes privateAttemptDom.val ++ bytes pub_s.val ++ [2] ++ ctxBytes)
    let noise_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 126#u8 0#u32
    let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
    let salt_root := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 125#u8 0#u32
    mask_nonce ≠ zeroBlk → field_entropy ≠ zeroBlk → leaf_seed ≠ zeroBlk →
    ∀ (mat : AspisV2Prover.aspis_prover.state_only_hiding.StateOnlyMaskMaterial),
      (∃ pr : AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce,
        AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
          inst
          AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
          hash binding (attemptContext stmt_digest mask_nonce) field_entropy
          { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
          Result.ok (core.result.Result.Ok mat, pr) ∧
        pr.consumed = true) →
    ∀ (ms : List M) (cnt_end : ℕ),
      rustRunningSeq O noise_seed 8246 0 = some (ms, cnt_end) →
      (∀ j : Fin 1024, (colRowDraw O (O (bytes maskDDomain.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome) →
      (∀ j : Fin 1024, (colRowDraw O (O (bytes h1PadDom.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome) →
      (∀ j : Fin 1024, (colRowDraw O (O (bytes h2PadDom.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome) →
    ∃ (noised : Trace24)
      (base_rows1 base_coeffs1 : Array (Array M31 1024#usize) 27#usize)
      (d_rows d_coeffs h1_pad_rows h2_pad_rows : Array Quintic 1024#usize),
      let c1_salt := O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte AspisV2Prover.aspis_core.r0.merkle.C1_TAG])
      let c2_salt := O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte AspisV2Prover.aspis_core.r0.merkle.C2_TAG])
      let fold_salt := O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte 114#u8])
      Trace24WF noised ∧
      (∀ c r : ℕ, c < 27 → r < 1023 →
        if isFreeCell r c = true then
          absM31 (traceCell noised c r) = ms[freeCellIndex c r]?.getD 0
        else traceCell noised c r = traceCell trace c r) ∧
      (∀ c : ℕ, c < 27 →
        (∑ r : Fin 1024,
          if V2Model.NK.Rank.inactiveBoolNK (Payment.swapDigits r).val then absM31 (traceCell noised c r.val) else 0) = 0) ∧
      (∀ c : ℕ, (hc : c < 27) → ∀ r : Fin 1024,
        (base_rows1.val[c]'(by rw [base_rows1.property]; exact hc)).val[r.val]'(by rw [len_1024]; exact r.isLt) =
          traceCell noised c r.val ∧
        (base_coeffs1.val[c]'(by rw [base_coeffs1.property]; exact hc)).val[r.val]'(by rw [len_1024]; exact r.isLt) =
          traceCell noised c (Payment.swapDigits r).val) ∧
      (∀ j : Fin 1024,
        d_coeffs.val[j.val]'(by rw [len_1024]; exact j.isLt) =
          d_rows.val[(Payment.swapDigits j).val]'(by rw [len_1024]; exact (Payment.swapDigits j).isLt)) ∧
      (∀ k : ℕ, (hk : k < 1024) →
        CanonF (d_rows.val[k]'(by rw [len_1024]; exact hk)) ∧
        CanonF (h1_pad_rows.val[k]'(by rw [len_1024]; exact hk)) ∧
        CanonF (h2_pad_rows.val[k]'(by rw [len_1024]; exact hk))) ∧
      (∀ k : ℕ, (hk : k < 1024) → isActiveMask24NK k = true →
        absF (h1_pad_rows.val[k]'(by rw [len_1024]; exact hk)) = 0 ∧
        absF (h2_pad_rows.val[k]'(by rw [len_1024]; exact hk)) = 0) ∧
      AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt inst «public» trace shared1024 shared256 hash seed =
        (do
          let r15 ← AspisV2Prover.f5w24_prover.commit_c1_f5 inst hash true shared1024 base_coeffs1 d_coeffs c1_salt
          let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r15
          match cf8 with
          | core.ops.control_flow.ControlFlow.Continue val8 =>
            AspisV2ProverPin8.f5w24_prover.commit_helpers inst «public» hash true shared1024 shared256
              c1_salt c2_salt fold_salt val8 base_coeffs1 d_coeffs pub_bytes
              noised base_rows1 d_rows h1_pad_rows h2_pad_rows
          | core.ops.control_flow.ControlFlow.Break res_err =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((alloc.vec.Vec U8) × (Array Usize 4#usize))
              (core.convert.FromSame AspisV2Prover.verifier.Error) res_err) ∧
      (∀ tree, AspisV2Prover.f5w24_prover.commit_c1_f5 inst hash true shared1024 base_coeffs1 d_coeffs c1_salt =
          Result.ok (core.result.Result.Ok tree) →
        AspisV2ProverPin8.beforeHelpersNK inst «public» trace shared1024 shared256 hash seed =
          Result.ok (core.result.Result.Ok ⟨tree, base_coeffs1, d_coeffs, pub_bytes, noised,
            base_rows1, d_rows, h1_pad_rows, h2_pad_rows, c1_salt, c2_salt, fold_salt⟩)) := by
  dsimp only
  intro hn1 hn2 hn3 mat hmat ms cnt_end hseq hd_ok hh1_ok hh2_ok
  let pub_s := alloc.vec.Vec.deref pub_bytes
  let stmt_digest := O (bytes pub_s.val)
  let mask_nonce := O (bytes fixtureMaskNonceDom.val ++ bytes seed.val ++ bytes pub_s.val ++ [2])
  let field_entropy := O (bytes fixtureFieldEntropyDom.val ++ bytes seed.val ++ bytes pub_s.val ++ [2])
  let leaf_seed := O (bytes fixtureLeafSeedDom.val ++ bytes seed.val ++ bytes pub_s.val ++ [2])
  obtain ⟨enc, hctx_mk, henc, henc_bytes⟩ := context_encode_refines stmt_digest mask_nonce
  let ctxBytes := [1] ++ octets (value stmt_digest) ++
    (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints)
  let binding := O (bytes privateAttemptDom.val ++ bytes pub_s.val ++ [2] ++ ctxBytes)
  have hstmt_dig : inst.digest hash (Array.to_slice (Array.make 1#usize [pub_s])) = Result.ok stmt_digest := by
    rw [hO.1, key_one]
  have hfix1 : AspisV2Prover.f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed) pub_s fixtureMaskNonceDom =
      Result.ok mask_nonce := by
    rw [fixture_secret_refines inst hash O hO]; simp [mask_nonce, Array.val_to_slice]
  have hfix2 : AspisV2Prover.f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed) pub_s fixtureFieldEntropyDom =
      Result.ok field_entropy := by
    rw [fixture_secret_refines inst hash O hO]; simp [field_entropy, Array.val_to_slice]
  have hfix3 : AspisV2Prover.f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed) pub_s fixtureLeafSeedDom =
      Result.ok leaf_seed := by
    rw [fixture_secret_refines inst hash O hO]; simp [leaf_seed, Array.val_to_slice]
  have htag_s2 : AspisV2Prover.transport.Variant.tag AspisV2Prover.transport.Variant.S2 = Result.ok 2#u8 := by
    unfold AspisV2Prover.transport.Variant.tag; rfl
  have hbind_dig : inst.digest hash (Array.to_slice (Array.make 4#usize
      [privateAttemptDom, pub_s, Array.to_slice (Array.make 1#usize [2#u8]), Array.to_slice enc])) =
      Result.ok binding := by
    rw [hO.1]; congr 1
    rw [key_four, Array.val_to_slice, Array.val_to_slice, Array.make_val, henc_bytes]
    have h2b : ProverRefine2.bytes [2#u8] = [2] := rfl
    rw [h2b]
  obtain ⟨wrap, store0, store1, reserved, hstore0, hres_ok, hmn, hpb, hctx_r, hls, hnew, hasref⟩ :=
    reserve_and_build_fresh_store_ok_nk inst hash O hO hbt hz stmt_digest mask_nonce field_entropy
      leaf_seed binding mat hmat
  have hn1' : mask_nonce ≠ zeroBlk := hn1
  have hn2' : field_entropy ≠ zeroBlk := hn2
  have hn3' : leaf_seed ≠ zeroBlk := hn3
  have hdet : AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
      mask_nonce field_entropy leaf_seed =
      Result.ok { mask_nonce, field_mask_entropy := wrap field_entropy, leaf_salt_seed := wrap leaf_seed } := by
    unfold AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
    have hz0 : Array.repeat 32#usize 0#u8 = zeroBlk := rfl
    rw [hz0]; dsimp only
    rw [partialEqArray_u8_eq mask_nonce zeroBlk, bind_ok]
    simp only [hn1', decide_false, Bool.false_eq_true, not_false_eq_true, massert, ↓reduceIte, bind_ok]
    rw [partialEqArray_u8_eq field_entropy zeroBlk, bind_ok]
    simp only [hn2', decide_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
    rw [partialEqArray_u8_eq leaf_seed zeroBlk, bind_ok]
    simp only [hn3', decide_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
    rw [hnew field_entropy, bind_ok, hnew leaf_seed, bind_ok]
  let noise_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 126#u8 0#u32
  let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
  let salt_root := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 125#u8 0#u32
  have hls126 := derive_pool_v1_leaf_salt_refines inst hash O hO wrap hasref reserved
    binding stmt_digest mask_nonce leaf_seed hmn hpb hctx_r hls 126#u8 0#u32
  have hls127 := derive_pool_v1_leaf_salt_refines inst hash O hO wrap hasref reserved
    binding stmt_digest mask_nonce leaf_seed hmn hpb hctx_r hls 127#u8 0#u32
  have hls125 := derive_pool_v1_leaf_salt_refines inst hash O hO wrap hasref reserved
    binding stmt_digest mask_nonce leaf_seed hmn hpb hctx_r hls 125#u8 0#u32
  obtain ⟨noised, hnoised_eq, hnoised_wf, hnoised_cells, hnoised_bal_phys⟩ :=
    apply_hiding_noise_24_full_refines_nk inst hash O hO noise_seed trace hwf ms cnt_end hseq
  have hnoised_bal : ∀ c : ℕ, c < 27 →
      (∑ r : Fin 1024,
        if V2Model.NK.Rank.inactiveBoolNK (Payment.swapDigits r).val then absM31 (traceCell noised c r.val) else 0) = 0 := by
    intro c hc
    exact hnoised_bal_phys c hc
  have hkey_eq (dom : Slice U8) : fColSeedKey dom helper_seed (Array.to_slice enc) =
      bytes dom.val ++ bytes helper_seed.val ++ ctxBytes := by
    unfold fColSeedKey; rw [Array.val_to_slice, henc_bytes]
  have hd_ok' : ∀ j : Fin 1024, (colRowDraw O (O (fColSeedKey maskDDomain helper_seed (Array.to_slice enc))) j).isSome := by
    rw [hkey_eq maskDDomain]; exact hd_ok
  obtain ⟨d_rows, hrd_eq, hd_c, _⟩ :=
    derive_balanced_d_exact_nk inst hash O hO hlt hrc helper_seed (Array.to_slice enc) hd_ok'
  rw [eq_f5w24_prover_derive_balanced_d] at hrd_eq
  have hh1_ok' : ∀ j : Fin 1024, (colRowDraw O (O (fColSeedKey h1PadDom helper_seed (Array.to_slice enc))) j).isSome := by
    rw [hkey_eq h1PadDom]; exact hh1_ok
  obtain ⟨h1_pad_rows, hrh1_eq, hh1_c, hh1_v⟩ :=
    derive_balanced_h_padding_exact_nk inst hash O hO hlt h1PadDom helper_seed (Array.to_slice enc) hh1_ok'
  rw [eq_f5w24_prover_derive_balanced_h_padding] at hrh1_eq
  have hh2_ok' : ∀ j : Fin 1024, (colRowDraw O (O (fColSeedKey h2PadDom helper_seed (Array.to_slice enc))) j).isSome := by
    rw [hkey_eq h2PadDom]; exact hh2_ok
  obtain ⟨h2_pad_rows, hrh2_eq, hh2_c, hh2_v⟩ :=
    derive_balanced_h_padding_exact_nk inst hash O hO hlt h2PadDom helper_seed (Array.to_slice enc) hh2_ok'
  rw [eq_f5w24_prover_derive_balanced_h_padding] at hrh2_eq
  have hh1_z : ∀ k : ℕ, (hk : k < 1024) → isActiveMask24NK k = true →
      absF (h1_pad_rows.val[k]'(by rw [len_1024]; exact hk)) = 0 := fun k hk ha => by
    simpa [ha] using hh1_v ⟨k, hk⟩
  have hh2_z : ∀ k : ℕ, (hk : k < 1024) → isActiveMask24NK k = true →
      absF (h2_pad_rows.val[k]'(by rw [len_1024]; exact hk)) = 0 := fun k hk ha => by
    simpa [ha] using hh2_v ⟨k, hk⟩
  obtain ⟨v0, hv0_eq, hv0_len⟩ := vec_from_elem_27_ok (Array.repeat 1024#usize M31.ZERO)
  obtain ⟨s21, br0, hs21, htf21, _⟩ := hbox v0 hv0_len
  obtain ⟨base_rows1, base_coeffs1, hloop_eq, hloop_spec⟩ :=
    prove_f5w24_attempt_loop_refines noised hnoised_wf 0#usize (by decide) br0 br0 (fun _ hc => by change _ < 0 at hc; omega)
  obtain ⟨d_coeffs, hd_coeffs_eq, hd_coeffs_spec⟩ :=
    variant_coefficients_s2_refines Quintic.Insts.CoreMarkerCopy d_rows
  have hc1_s := derive_salt_seed_refines inst hash O hO salt_root (Array.to_slice enc) AspisV2Prover.aspis_core.r0.merkle.C1_TAG
  have hc2_s := derive_salt_seed_refines inst hash O hO salt_root (Array.to_slice enc) AspisV2Prover.aspis_core.r0.merkle.C2_TAG
  have hfl_s := derive_salt_seed_refines inst hash O hO salt_root (Array.to_slice enc) 114#u8
  rw [Array.val_to_slice, henc_bytes] at hc1_s hc2_s hfl_s
  refine ⟨noised, base_rows1, base_coeffs1, d_rows, d_coeffs, h1_pad_rows, h2_pad_rows,
    hnoised_wf, hnoised_cells, hnoised_bal, hloop_spec, hd_coeffs_spec,
    fun k hk => ⟨hd_c ⟨k, hk⟩, hh1_c ⟨k, hk⟩, hh2_c ⟨k, hk⟩⟩,
    fun k hk ha => ⟨hh1_z k hk ha, hh2_z k hk ha⟩, ?_⟩
  have hstmt' : inst.digest hash (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref pub_bytes])) =
      Result.ok stmt_digest := hstmt_dig
  have hfix1' : AspisV2Prover.f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
      (alloc.vec.Vec.deref pub_bytes) fixtureMaskNonceDom = Result.ok mask_nonce := hfix1
  have hfix2' : AspisV2Prover.f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
      (alloc.vec.Vec.deref pub_bytes) fixtureFieldEntropyDom = Result.ok field_entropy := hfix2
  have hfix3' : AspisV2Prover.f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
      (alloc.vec.Vec.deref pub_bytes) fixtureLeafSeedDom = Result.ok leaf_seed := hfix3
  have hbind' : inst.digest hash (Array.to_slice (Array.make 4#usize
      [privateAttemptDom, alloc.vec.Vec.deref pub_bytes, Array.to_slice (Array.make 1#usize [2#u8]),
       Array.to_slice enc])) = Result.ok binding := hbind_dig
  have hmap_ok : ∀ {A B E F : Type} {f : core.ops.function.FnOnce F E B} (x : A) (g : F),
      core.result.Result.map_err f (core.result.Result.Ok x) g = Result.ok (core.result.Result.Ok x) :=
    fun _ _ => rfl
  have hbr_ok : ∀ {A E : Type} (x : A),
      core.result.Result.Insts.CoreOpsTry.branch (E := E) (core.result.Result.Ok x) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue x) :=
    fun _ => rfl
  have hunw_ok : ∀ {T E : Type} {dbg : core.fmt.Debug E} (x : T),
      core.result.Result.unwrap dbg (core.result.Result.Ok x) = Result.ok x :=
    fun _ => rfl
  constructor
  case' left => unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt
  case' right =>
    intro tree htree
    unfold AspisV2ProverPin8.beforeHelpersNK
  -- Reduce both prefixes with the same helper equations.
  all_goals
    simp only [eq_aspis_core_field_M31_Insts_CoreCloneClone, eq_aspis_core_field_M31_Insts_CoreFmtDebug, eq_aspis_core_field_M31_ZERO, eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy, eq_aspis_core_r0_merkle_C1_TAG, eq_aspis_core_r0_merkle_C2_TAG, eq_aspis_core_state_only_hiding_StateOnlyHidingContext_encode, eq_aspis_core_state_only_hiding_StateOnlyHidingContext_pool_v1_pair_forest_v1, eq_aspis_prover_state_only_entropy_ReservedStateOnlyAttemptSecrets_derive_pool_v1_leaf_salt_with_digest, eq_aspis_prover_state_only_entropy_StateOnlyAttemptSecrets_deterministic_spend_fixture, eq_aspis_prover_state_only_hiding_InMemoryStateOnlyMaskNonceStore_Insts_Aspis_proverState_only_hidingStateOnlyMaskNonceStore, eq_aspis_prover_state_only_hiding_InMemoryStateOnlyMaskNonceStore_Insts_CoreDefaultDefault_default, eq_aspis_statement_pool_v1_f5w24_trace_Trace24_Insts_CoreCloneClone_clone, eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes, eq_f5w24_prover_commit_c1_f5, eq_f5w24_prover_derive_balanced_d, eq_f5w24_prover_derive_balanced_h_padding, eq_f5w24_prover_derive_salt_seed, eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError, eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError, eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError, eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError, eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError, eq_f5w24_prover_prove_f5w24_attempt_fixture_secret, eq_f5w24_prover_prove_f5w24_attempt_loop, eq_transport_Variant_coefficients, eq_transport_Variant_tag, show AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24 = activeMasksPin8 from rfl]
    rw [hpub, bind_ok]
    simp only [hmap_ok, hbr_ok, bind_ok, bind_lift]
    rw [hstmt', bind_ok]
    unfold fixtureMaskNonceDom at hfix1'
    rw [hfix1', bind_ok, hctx_mk, bind_ok, henc, bind_ok, htag_s2, bind_ok]
    unfold privateAttemptDom at hbind'
    rw [hbind', bind_ok]
    unfold fixtureFieldEntropyDom at hfix2'
    rw [hfix2', bind_ok]
    unfold fixtureLeafSeedDom at hfix3'
    dsimp only [attemptContext] at hres_ok hls126 hls127 hls125
    rw [hfix3', bind_ok, hdet, bind_ok, hstore0, bind_ok, hres_ok, bind_ok]
    simp only [Aeneas.Std.uncurry, hmap_ok, hbr_ok, bind_ok]
    rw [hls126, bind_ok]
    simp only [hmap_ok, hbr_ok, bind_ok]
    rw [hls127, bind_ok]
    simp only [hmap_ok, hbr_ok, bind_ok]
    rw [trace24_clone_refines, bind_ok, hnoised_eq, bind_ok, hrd_eq, bind_ok]
    simp only [hbr_ok, bind_ok]
    unfold h1PadDom at hrh1_eq
    rw [hrh1_eq, bind_ok]
    simp only [hbr_ok, bind_ok]
    unfold h2PadDom at hrh2_eq
    rw [hrh2_eq, bind_ok]
    simp only [hbr_ok, bind_ok]
    rw [hv0_eq, bind_ok, hs21, bind_ok, htf21, bind_ok]
    simp only [hunw_ok, bind_ok]
    rw [hs21, bind_ok, htf21, bind_ok]
    simp only [hunw_ok, bind_ok]
    rw [hloop_eq, bind_ok]
    simp only [Aeneas.Std.uncurry]
    rw [hd_coeffs_eq, bind_ok, hls125, bind_ok]
    simp only [hmap_ok, hbr_ok, bind_ok]
    rw [hc1_s, bind_ok, hc2_s, bind_ok, hfl_s, bind_ok]
  case left => rfl
  case right => rw [htree, bind_ok, hbr_ok, bind_ok]

theorem prove_f5w24_attempt_nk_refines_wire {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : OraclePair inst hash O)
    -- Explicit Rust stdlib external specifications:
    (hlt : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (hbt : FreshBTreeSetInsertSpec) (hz : ZeroizingSpec) (hbox : BoxArray27InitSpec)
    (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec)
    (hclr : VecClearSpec) (hie : ResultIsErrSpec) (hsort : SliceSortUnstableU32Spec) (hdedup : VecDedupU32Spec)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    -- Public statement (discharges `hpub` via `PublicBytesRefine.encode_public_bytes_ok`):
    (pub : PairForestTerminalStatement24) (_hv : PaymentPublic24Valid pub.payment)
    -- Mathematical statement, witness, and terminal constraint:
    (s : V2.Sound.IOP.Payment.Statement) (t : V2.Sound.IOP.Witness M) (x : V2.ZK3.V M 8246)
    (hvar : match pub.payment with
      | .PrivateTransfer _ => rustVariantOf s = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
      | .Withdrawal _ => rustVariantOf s = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal)
    (happ : s.appendIndex = pub.transition.live_snapshot.next_pair_index.val)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (hterm : TerminalF5W24SpecNK pub termFn)
    -- Trace, precomputed shared lo-points, and per-attempt seed:
    (trace : Trace24) (hwf : Trace24WF trace)
    (shared1024 shared256 : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (hsh1024 : SharedLoPointsInv 1024 shared1024)
    (hsh256 : SharedLoPointsInv 256 shared256)
    (seed : Block)
    -- Derived per-attempt salts and masks:
    (pub_bytes : alloc.vec.Vec U8)
    (hpub_eq : PairForestTerminalStatement24.encode_public_bytes pub =
      Result.ok (core.result.Result.Ok pub_bytes))
    (hpub_len : pub_bytes.val.length = 2037)
    (stmt_digest mask_nonce leaf_seed field_entropy : Block)
    (hstmt : stmt_digest = O (bytes (alloc.vec.Vec.deref pub_bytes).val))
    (hmn : mask_nonce = O (bytes fixtureMaskNonceDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (hls : leaf_seed = O (bytes fixtureLeafSeedDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (hfe : field_entropy = O (bytes fixtureFieldEntropyDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (ctxBytes : Bytes)
    (hctx : ctxBytes = [1] ++ octets (value stmt_digest) ++ (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints))
    (binding : Block)
    (hbind : binding = O (bytes privateAttemptDom.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2] ++ ctxBytes))
    (salt_root c1_salt c2_salt fold_salt : Block)
    (hsr : salt_root = modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 125#u8 0#u32)
    (hc1s : c1_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte AspisV2Prover.aspis_core.r0.merkle.C1_TAG]))
    (hc2s : c2_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte AspisV2Prover.aspis_core.r0.merkle.C2_TAG]))
    (hfs : fold_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte 114#u8]))
    (hn1 : mask_nonce ≠ zeroBlk)
    (hn2 : field_entropy ≠ zeroBlk)
    (hn3 : leaf_seed ≠ zeroBlk)
    -- Mask-material premise (discharges `hmat` and `hn2` via `mask_material_success_sets_consumed`):
    (mat : StateOnlyMaskMaterial) (pr : PreReservedNonce)
    (hmat_run :
      AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
        inst
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        hash binding (attemptContext stmt_digest mask_nonce) field_entropy
        { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
        Result.ok (core.result.Result.Ok mat, pr))
    (hpr_cons : pr.consumed = true)
    -- Successful sequential running-counter noise draw and helper-column draws:
    (ms : List M) (cnt_end : ℕ)
    (hseq :
      rustRunningSeq O (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 126#u8 0#u32) 8246 0 =
        some (ms, cnt_end))
    (hd_ok :
      let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw O (O (bytes maskDDomain.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome)
    (hh1_ok :
      let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw O (O (bytes h1PadDom.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome)
    (hh2_ok :
      let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw O (O (bytes h2PadDom.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome)
    (htr_ref : ∀ u, AspisV2ProverPin8.beforeHelpersNK inst pub trace shared1024 shared256 hash seed =
        Result.ok (core.result.Result.Ok u) →
      TraceStateRefines u.noised.state
        (V2.Sound.IOP.Payment.base (realTraceNK t x)))
    (hsum_zero : SumAt termFn (continueAt
      (AspisV2ProverPin8.beforeHelpersNK inst pub trace shared1024 shared256 hash seed)
      (sumInputNK inst hash pub shared1024 shared256)))
    (hrep : ReplayAtNK inst pub hash (continueAt
      (AspisV2ProverPin8.beforeHelpersNK inst pub trace shared1024 shared256 hash seed)
      (replayInputNK inst hash pub shared1024 shared256))) :
    ∃ (res : core.result.Result ((alloc.vec.Vec U8) × (Array Usize 4#usize)) AspisV2Prover.verifier.Error),
      AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt inst pub trace shared1024 shared256 hash seed = Result.ok res ∧
      -- Explicit abort-or-wire-exact disjunction:
      (res = core.result.Result.Err AspisV2Prover.verifier.Error.Rejected ∨
       res = core.result.Result.Err AspisV2Prover.verifier.Error.Transcript ∨
       ∃ (proof : alloc.vec.Vec U8) (ranks : Array Usize 4#usize)
         (base_coeffs : Array (Array M31 1024#usize) 27#usize)
         (d_coeffs h1_coeffs h2_coeffs : Array Quintic 1024#usize)
         (sem_bytes : alloc.vec.Vec U8)
         (ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b : Bytes)
         (folded_root : Block)
         (q1 : alloc.vec.Vec Decic) (hq1_l : q1.val.length = 256)
         (is : Fin 21 → Line₁),
         res = core.result.Result.Ok (proof, ranks) ∧
         AttemptWireOk O c1_salt c2_salt fold_salt proof base_coeffs d_coeffs h1_coeffs h2_coeffs
           sem_bytes ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b folded_root q1 hq1_l is) := by
  subst hstmt hmn hls hfe hctx hbind hsr hc1s hc2s hfs
  have hmat_ex : ∃ pr' : PreReservedNonce,
      AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref inst
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore hash
        _ (attemptContext _ _) _
        { statement_digest := _, mask_nonce := _, consumed := false } =
        Result.ok (core.result.Result.Ok mat, pr') ∧
      pr'.consumed = true :=
    ⟨pr, hmat_run, hpr_cons⟩
  -- Step 2: Chain `AttemptRefine.prove_f5w24_attempt_nk_refines_to_commit_helpers`.
  obtain ⟨noised, base_rows1, base_coeffs1, d_rows, d_coeffs, h1_pad_rows, h2_pad_rows,
      hnoised_wf, hnoised_cells, _, hb_eq, hd_eq, hcan, hpad_z, hattempt, hbefore⟩ :=
    prove_f5w24_attempt_nk_refines_to_commit_helpers inst hash O hO.digest
      hlt hrc hbt hz hbox pub pub_bytes hpub_eq trace hwf shared1024 shared256 seed
      hn1 hn2 hn3 mat hmat_ex ms cnt_end hseq hd_ok hh1_ok hh2_ok
  -- Step 3: Canonicality proofs for `commit_c1_f5_refines` and `commit_helpers_nk_refines_to_prove_opening`.
  have hbase_c : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs1.val[c.val]'(by rw [base_coeffs1.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs1.val[c.val]'(by rw [base_coeffs1.property]; exact c.isLt)).property]; exact j.isLt)) :=
    fun c j => by
      rw [(hb_eq c.val c.isLt j).2]
      exact hnoised_wf.2.2 c.val _ c.isLt (Fin.isLt _)
  have hbase_r : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_rows1.val[c.val]'(by rw [base_rows1.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_rows1.val[c.val]'(by rw [base_rows1.property]; exact c.isLt)).property]; exact j.isLt)) :=
    fun c j => by
      rw [(hb_eq c.val c.isLt j).1]
      exact hnoised_wf.2.2 c.val j.val c.isLt j.isLt
  have hd_c : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)) :=
    fun j => by
      rw [hd_eq j]
      exact (hcan _ (Fin.isLt _)).1
  have hd_c5 : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).property]; exact k.isLt)) :=
    fun j k => canonF_fin5 _ (hd_c j) k
  -- Step 4: Chain `CommitC1C2Refine.commit_c1_f5_refines`.
  obtain ⟨c1_tree, hc1_ok, hc1_comm⟩ :=
    commit_c1_f5_refines inst hash O hO htr htrunc hrev hrev8 shared1024 hsh1024
      base_coeffs1 d_coeffs hbase_c hd_c5 _
  have hinputs := hbefore c1_tree hc1_ok
  rw [hinputs, continueAt_ok] at hsum_zero hrep
  unfold sumInputNK at hsum_zero
  unfold replayInputNK at hrep
  rw [hc1_ok, bind_ok] at hattempt
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := AspisV2Prover.verifier.Error) c1_tree) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue c1_tree) from rfl, bind_ok] at hattempt
  -- Step 5: Chain `CommitHelpersRefine.commit_helpers_nk_refines_to_prove_opening`.
  obtain ⟨out, hh1_c, hh2_c, ha1_c, ha2_c, _, _, _, hc2_comm, hα_c, _, _, hch⟩ :=
    commit_helpers_nk_refines_to_prove_opening inst hash O hO optionTry_ok htr htrunc hclr hrev hrev8 drop_ok
      pub s t x hvar happ termFn hterm shared1024 shared256 hsh1024
      _ _ _ c1_tree _
      hc1_comm base_coeffs1 d_coeffs hbase_c hd_c pub_bytes (by omega)
      noised (htr_ref _ hinputs) base_rows1 d_rows h1_pad_rows h2_pad_rows
      hbase_r (fun j => (hcan j.val j.isLt).1)
      (fun r hr => (hcan r hr).2.1) (fun r hr => (hcan r hr).2.2)
      (fun r hr ha => (hpad_z r hr ha).1) (fun r hr ha => (hpad_z r hr ha).2)
      hsum_zero
  rcases hch with ⟨_, hch_err⟩ | ⟨ood, _, hz0x, hz0y, hz1x, hz1y, hz2x, hz2y, ⟨_, _, _, hp0, hp1, hp2⟩, hopen, hsem10_len, _, _, hch_po⟩
  · -- Branch A: `sample_ood_f_simul` returned `none` -> `Err Rejected`.
    refine ⟨core.result.Result.Err AspisV2Prover.verifier.Error.Rejected, hattempt.trans hch_err, Or.inl rfl⟩
  · -- Branch B: `commit_helpers` stepped to `AspisV2Prover.f5w24_prover.prove_opening`.
    obtain ⟨ts, hzs_param⟩ := sampled_triple hp0 hp1 hp2
    rw [hopen, continueAt_ok] at hrep
    obtain ⟨res, hpo_ok, ood_b, inact_b, c0_b, c1_b, fin_b, folded_root,
        gp, kappa, alpha0, alpha1, q1, hq1_l, u_q, v_q, last_blk, d_q,
        hood_l, hinact_l, hc0_l, hc1_l, hfin_l, _, _, hbranch⟩ :=
      prove_opening_nk_refines inst hash O hO htr htrunc hclr hrc hie drop_ok hsort hdedup hrev hrev8
        pub shared1024 shared256 hsh1024 hsh256 _ _ _
        c1_tree out.c2_tree base_coeffs1 d_coeffs out.a1 out.a2
        hbase_c hd_c ha1_c ha2_c hc1_comm hc2_comm
        ood.sem_bytes10 hsem10_len ood.state31 out.alpha hα_c
        ood.z0 ood.z1 ood.z2 ⟨hz0x, hz0y⟩ ⟨hz1x, hz1y⟩ ⟨hz2x, hz2y⟩
        ts hzs_param hrep
    refine ⟨res, hattempt.trans (hch_po.trans hpo_ok), ?_⟩
    rcases hbranch with ⟨_, hres_tr⟩ | ⟨_, is, _, hguard⟩
    · exact Or.inr (Or.inl hres_tr)
    · rcases hguard with ⟨_, hres_rej⟩ | ⟨_, _, proof, ranks, cert_b, hres_ok, hproof_l, hcert_l, hbytes⟩
      · exact Or.inl hres_rej
      · exact Or.inr (Or.inr ⟨proof, ranks, base_coeffs1, d_coeffs, out.a1, out.a2,
          ood.sem_bytes10, ood_b, inact_b, c0_b, c1_b, fin_b, cert_b, folded_root, q1, hq1_l, is,
          hres_ok, hproof_l, hsem10_len, hood_l, hinact_l, hc0_l, hc1_l, hfin_l, hcert_l, hbytes⟩)

#print axioms reserve_and_build_fresh_store_ok_nk
#print axioms prove_f5w24_attempt_nk_refines_to_commit_helpers
#print axioms prove_f5w24_attempt_nk_refines_wire

end V2.NKWallet.Arith
