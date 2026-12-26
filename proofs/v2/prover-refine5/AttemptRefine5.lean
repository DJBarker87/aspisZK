import Checkpoints6
import ProverBase
import SeedDerivation
import QuinticArith
import CopyHelperRefine5
import TraceNoiseFull
import ErrorSurface5

namespace V2.ProverRefine3
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.ProverRefine2 V2.ProverRefine5 V2.Helper3 V2.ZK V2.ZK3.Concrete
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK.Hybrid.Lazy.Forest V2.ZK.Hybrid.Lazy.Forest.Derivation
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_statement.pool_v1.f5w24_trace
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## A5d part 2 & A4 in-body: per-attempt nonce store, `prove_f5w24_attempt`, and `commit_helpers`

Directly against `AspisV2Prover/Funs.lean` (`4dced9af`), this module proves:
1. **A4 in-body nonce-store refinement** (`deterministic_spend_fixture_ok`,
   `reserve_and_build_fresh_store_ok`, `derive_pool_v1_leaf_salt_refines`): `prove_f5w24_attempt`
   instantiates a fresh `InMemoryStateOnlyMaskNonceStore::default()` on every attempt, reserves
   `(statement_digest, mask_nonce)` once (succeeding unconditionally under
   `FreshBTreeSetInsertSpec`), immediately discards both the updated store and the unused
   `StateOnlyMaskMaterial`, and derives the three domain-separated leaf salts (`tree_tag = 126`
   for `TRACE-NOISE`, `127` for helper/D sampling, `125` for Merkle leaf-salt seeds) matching
   `Priv.P7.Seeds` (`Forest.domain`) and `Priv.P8.Derivation` byte-for-byte.
2. **Balanced `D` and `H1`/`H2` padding columns** (`inactive_sum_f_refines`,
   `derive_balanced_d_refines`, `derive_balanced_h_padding_refines`): using
   `ErrorSurface.derive_f5_column_semantic_iff_failedSeed`, proves that `derive_balanced_d`
   balances the inactive sum to `0` and `derive_balanced_h_padding` zeroes every active row while
   balancing the inactive sum to `0` (returning `Err verifier.Error.Semantic` iff some row of
   `derive_f5_column` double-rejects).
3. **`transport.Variant.row S2` = `Payment.swapDigits` & `Variant.coefficients`**
   (`variant_row_s2_refines`, `variant_coefficients_s2_refines`,
   `prove_f5w24_attempt_loop_refines`): proves directly against the 5-iteration base-4 digit
   permutation loop that `Variant.coefficients S2 rows` maps `j ↦ rows[Payment.swapDigits j]`,
   and refines the 27-column `prove_f5w24_attempt_loop` extracting `base_rows` and `base_coeffs`
   from `noised`.
4. **Full prefix of `prove_f5w24_attempt` through `commit_c1_f5` → `commit_helpers`**
   (`prove_f5w24_attempt_refines_to_commit_helpers`): connects `encode_public_bytes`,
   `fixture_secret`, `StateOnlyHidingContext`, fresh `InMemoryStateOnlyMaskNonceStore::default()`
   (created and dropped per attempt), `derive_pool_v1_leaf_salt_with_digest`,
   `apply_hiding_noise_24` (wiring `TraceNoiseFull.apply_hiding_noise_24_full_refines`),
   `derive_balanced_d`, `derive_balanced_h_padding`, `prove_f5w24_attempt_loop`,
   `derive_salt_seed` (`C1_TAG`, `C2_TAG`, `114#u8`), `commit_c1_f5`, and delegation to
   `commit_helpers`.
5. **`commit_helpers` prefix wiring `CopyHelperRefine` (`rustActOf`) and `absorb_sample`/`empty_rows`**
   (`absorb_sample_refines`, `empty_rows_ok`, `commit_helpers_padded_helpers_eq_rustActOf`): proves
   that `absorb_sample` (rows `0..4, 5..15, 16`) and `empty_rows` never return `Err Error.Semantic`,
   and that both `PrivateTransfer` and `Withdrawal` branches of `commit_helpers` pass
   `h1_rows = add_padding h1_active h1_pad_rows` and `h2_rows = add_padding h2_active h2_pad_rows`
   whose 426 active entries equal `rustActOf` for every challenge including denominator poles.
-/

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

private theorem usize_lt_pow (n : ℕ) (hn : n ≤ 100000) : n < 2 ^ UScalarTy.Usize.numBits := by
  cases System.Platform.numBits_eq with
  | inl h => rw [UScalarTy.numBits, h]; omega
  | inr h => rw [UScalarTy.numBits, h]; omega

private theorem usize_max_ge (n : ℕ) (hn : n ≤ 100000) : n ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]; omega
  | inr h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]; omega

private theorem len_1024 {α : Type} (a : Array α 1024#usize) : a.val.length = 1024 := a.property

private theorem listN_fromList_toList {α : Type} (xs : List α) :
    (Data.ListN.ListN.fromList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]

private theorem usize_shr_val (x : Usize) (k : U32) (hk : k.val < 32) :
    (Usize.wrapping_shr x k).val = x.val >>> k.val := by
  have hmod : k.val % UScalarTy.Usize.numBits = k.val := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; omega
    | inr h => rw [UScalarTy.numBits, h]; omega
  change (x.bv >>> (k.val % UScalarTy.Usize.numBits)).toNat = x.val >>> k.val
  rw [hmod, BitVec.toNat_ushiftRight]; rfl

private theorem usize_shl_val (x : Usize) (k : U32) (hk : k.val < 32) (hbd : x.val <<< k.val < 100000) :
    (Usize.wrapping_shl x k).val = x.val <<< k.val := by
  have hmod : k.val % UScalarTy.Usize.numBits = k.val := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; omega
    | inr h => rw [UScalarTy.numBits, h]; omega
  have hpow : 100000 < 2 ^ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> simp_all
  change (x.bv <<< (k.val % UScalarTy.Usize.numBits)).toNat = x.val <<< k.val
  rw [hmod, BitVec.toNat_shiftLeft]
  have hxv : x.bv.toNat = x.val := rfl
  rw [hxv]
  rw [Nat.shiftLeft_eq] at hbd ⊢
  exact Nat.mod_eq_of_lt (by omega)

private theorem u16_shl_val (x : U16) (k : U32) (hk : k.val < 16) (hbd : x.val <<< k.val < 65536) :
    (U16.wrapping_shl x k).val = x.val <<< k.val := by
  have hmod : k.val % 16 = k.val := Nat.mod_eq_of_lt hk
  change (x.bv <<< (k.val % 16)).toNat = x.val <<< k.val
  rw [hmod, BitVec.toNat_shiftLeft]
  exact Nat.mod_eq_of_lt hbd

/-! ### Exact external-library specifications for opaque externs in `prove_f5w24_attempt` -/

/-- Exact specification of `zeroize::Zeroizing<[u8; 32]>` (`FunsExternal.lean:369-401`):
wrapping a 32-byte array is lossless under `deref` and `as_ref`, and `zeroize` succeeds. -/
def ZeroizingSpec : Prop :=
  ∃ wrap : Block → zeroize.Zeroizing Block,
    (∀ x : Block,
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) x = Result.ok (wrap x)) ∧
    (∀ x : Block,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (wrap x) = Result.ok x) ∧
    (∀ x : Block,
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (wrap x) =
        Result.ok (Array.to_slice x)) ∧
    (∀ x : Block,
      ∃ z', zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (wrap x) = Result.ok z')

/-- Exact specification of `core::ops::range::Range<usize>::contains` (`FunsExternal.lean:131`). -/
def RangeContainsUsizeSpec : Prop :=
  ∀ (r : core.ops.range.Range Usize) (x : Usize),
    core.ops.range.Range.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize r x = Result.ok (decide (r.start.val ≤ x.val ∧ x.val < r.«end».val))

/-- Exact specification of the two `vec![[M31::ZERO; 1024]; 27].into_boxed_slice().try_into()`
heap allocations at lines 39832–39856 of `prove_f5w24_attempt`. -/
def BoxArray27InitSpec : Prop :=
  ∀ (v : alloc.vec.Vec (Array M31 1024#usize)),
    v.val.length = 27 →
    ∃ (s : Slice (Array M31 1024#usize)) (a : Array (Array M31 1024#usize) 27#usize),
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = Result.ok s ∧
      BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 27#usize s =
        Result.ok (core.result.Result.Ok a) ∧
      a.val = v.val

/-- Exact specification of `core::mem::drop` (`FunsExternal.lean:110`): no-op returning `Ok ()`. -/
def CoreMemDropSpec : Prop :=
  ∀ {T : Type} (x : T), core.mem.drop x = Result.ok ()

/-! ### Helper lemmas for Aeneas stdlib primitives (`PartialEqArray`, `Range.next`) -/

private theorem list_allM_u8_eq : ∀ (xs ys : List U8), xs.length = ys.length →
    List.allM (fun (p : U8 × U8) => do let b ← core.cmp.PartialEqU8.ne p.1 p.2; Result.ok (!b))
      (List.zip xs ys) = Result.ok (decide (xs = ys)) := by
  intro xs; induction xs with
  | nil =>
    intro ys hlen; cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro ys hlen; cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM]
      have hne : liftFun2 core.cmp.impls.PartialEqU8.ne x y = Result.ok (decide (x ≠ y)) := rfl
      rw [hne, bind_ok]
      by_cases hxy : x = y
      · subst hxy
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.not_false, rbind_ok]
        rw [ih ys (by simpa using hlen)]
        simp
      · simp only [ne_eq, hxy, not_false_eq_true, decide_true, Bool.not_true, rbind_ok, pure,
          List.cons.injEq, false_and, decide_false]

private theorem array_eq_of_val_eq {T : Type} {N : Usize} {a b : Array T N} (h : a.val = b.val) :
    a = b := by
  apply Aeneas.Std.Array.ext; exact h

private theorem array_index_get {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = Result.ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

private theorem array_update_set {T : Type} {n : Usize} (a : Array T n) (i : Usize) (v : T)
    (hi : i.val < n.val) :
    ∃ a', Array.update a i v = Result.ok a' ∧ a'.val = a.val.set i.val v := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨Aeneas.Std.Array.set a i v, ?_, by simp⟩
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hlen]

private theorem usize_and_val (x y : Usize) : (x &&& y).val = x.val &&& y.val :=
  BitVec.toNat_and x.bv y.bv

private theorem usize_or_val (x y : Usize) : (x ||| y).val = x.val ||| y.val :=
  BitVec.toNat_or x.bv y.bv

private theorem u16_and_val (x y : U16) : (x &&& y).val = x.val &&& y.val :=
  BitVec.toNat_and x.bv y.bv

/-- The all-zero 32-byte block (`[0u8; 32]`). -/
def zeroBlk : Block := Array.repeat 32#usize 0#u8

private theorem partialEqArray_u8_eq {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      Result.ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.length = b.length := by
    change a.val.length = b.val.length; rw [a.property, b.property]
  rw [ite_eq_left hlen]
  have hall := list_allM_u8_eq a.val b.val hlen
  have hconv : decide (a.val = b.val) = decide (a = b) := by
    by_cases h : a = b
    · subst h; simp
    · have hv : a.val ≠ b.val := fun hv => h (array_eq_of_val_eq hv)
      simp [h, hv]
  rw [← hconv]; exact hall

private theorem partialEqArray_u8_ne {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b =
      Result.ok (decide (a ≠ b)) := by
  unfold core.array.equality.PartialEqArray.ne
  rw [partialEqArray_u8_eq a b, rbind_ok]
  by_cases h : a = b <;> simp [h]

private theorem range_next_lt (s e : Usize) (h : s.val < e.val) (he : e.val ≤ 2048) :
    ∃ s1 : Usize,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
        Result.ok (some s, { start := s1, «end» := e }) ∧
      s1.val = s.val + 1 := by
  let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow (s.val + 1) (by omega))
  refine ⟨s1, ?_, rfl⟩
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  rw [hlt, bind_ok]
  simp only [↓reduceIte]
  rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize = Result.ok (some s1) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hltmax : s.val < UScalar.max .Usize := by
      have h1 : (2048 : ℕ) < UScalar.max .Usize := by
        cases System.Platform.numBits_eq <;> simp_all [UScalar.max, UScalarTy.numBits]
      omega
    simp [hltmax, s1]
  rw [hfc, bind_ok]

private theorem range_next_ge (s e : Usize) (h : ¬ s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
      Result.ok (none, { start := s, «end» := e }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  rw [hlt, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-! ### Part 1: A4 in-body per-attempt nonce store and domain-separated leaf salts -/

/-- The canonical `StateOnlyHidingContext` constructed inside `prove_f5w24_attempt`. -/
def attemptContext (stmt_digest mask_nonce : Block) :
    aspis_core.state_only_hiding.StateOnlyHidingContext :=
  { statement_digest := stmt_digest
    mask_nonce := mask_nonce
    mask_layout_fingerprint :=
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
    layout_factor_fingerprint :=
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 }

theorem deterministic_spend_fixture_ok (hz : ZeroizingSpec)
    (mask_nonce field_entropy leaf_seed : Block)
    (hn1 : mask_nonce ≠ zeroBlk) (hn2 : field_entropy ≠ zeroBlk) (hn3 : leaf_seed ≠ zeroBlk) :
    ∃ wrap : Block → zeroize.Zeroizing Block,
      (∀ x, zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) x = Result.ok (wrap x)) ∧
      aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
        mask_nonce field_entropy leaf_seed =
        Result.ok { mask_nonce, field_mask_entropy := wrap field_entropy, leaf_salt_seed := wrap leaf_seed } := by
  rcases hz with ⟨wrap, hnew, _, _, _⟩
  refine ⟨wrap, hnew, ?_⟩
  unfold aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
  have hz0 : Array.repeat 32#usize 0#u8 = zeroBlk := rfl
  rw [hz0]; dsimp only
  rw [partialEqArray_u8_eq mask_nonce zeroBlk, bind_ok]
  simp only [hn1, decide_false, Bool.false_eq_true, not_false_eq_true, massert, ↓reduceIte, bind_ok]
  rw [partialEqArray_u8_eq field_entropy zeroBlk, bind_ok]
  simp only [hn2, decide_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  rw [partialEqArray_u8_eq leaf_seed zeroBlk, bind_ok]
  simp only [hn3, decide_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  rw [hnew field_entropy, bind_ok, hnew leaf_seed, bind_ok]

/-- **A4 in-body nonce-store reservation**: starting from `InMemoryStateOnlyMaskNonceStore::default()`,
`reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest` reserves `(stmt_digest, mask_nonce)`
once in the fresh store (always returning `true` under `FreshBTreeSetInsertSpec`), invokes
`build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref` on the `PreReservedNonce` wrapper,
and returns `(Ok (reserved, mat), store1)` with `reserved.mask_nonce = mask_nonce`,
`reserved.precommit_binding = binding`, `reserved.reserved_context = attemptContext stmt_digest mask_nonce`,
and `reserved.leaf_salt_seed = wrap leaf_seed`. -/
theorem reserve_and_build_fresh_store_ok {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H) (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (hbt : FreshBTreeSetInsertSpec) (hz : ZeroizingSpec)
    (stmt_digest mask_nonce field_entropy leaf_seed binding : Block)
    (mat : aspis_prover.state_only_hiding.StateOnlyMaskMaterial)
    (hmat : ∃ pr : aspis_prover.state_only_entropy.PreReservedNonce,
      aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
        inst
        aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        hash binding (attemptContext stmt_digest mask_nonce) field_entropy
        { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
        Result.ok (core.result.Result.Ok mat, pr) ∧
      pr.consumed = true) :
    ∃ (wrap : Block → zeroize.Zeroizing Block)
      (store0 store1 : aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore)
      (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets),
      aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default =
        Result.ok store0 ∧
      aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
        inst
        aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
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
    aspis_prover.state_only_entropy.POOL_V1_SOURCE_SEED_DOMAIN,
    Array.to_slice binding, Array.to_slice enc, Array.to_slice field_entropy])
  obtain ⟨_, hzero_ok⟩ := hzero field_entropy
  let reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets :=
    { mask_nonce := mask_nonce
      precommit_binding := binding
      reserved_context := ctx
      leaf_salt_seed := wrap leaf_seed
      source_mask_seed := wrap (O (keyBytes s3)) }
  refine ⟨wrap, store0, store1, reserved, hdef, ?_, rfl, rfl, rfl, rfl, hnew, hasref⟩
  unfold aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
  dsimp only [attemptContext]
  rw [partialEqArray_u8_ne mask_nonce mask_nonce, bind_ok]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  change (do
    let (b1, nonce_store1) ←
      aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
        store0 stmt_digest mask_nonce
    if b1 then do
      let a ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref _ (wrap field_entropy)
      let (r, pre_reserved) ←
        aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
          inst
          aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
          hash binding ctx a
          ({ statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } : aspis_prover.state_only_entropy.PreReservedNonce)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if pre_reserved.consumed then do
          let s ← lift (Array.to_slice binding)
          let a1 ← aspis_core.state_only_hiding.StateOnlyHidingContext.encode ctx
          let s1 ← lift (Array.to_slice a1)
          let s2 ← zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref _ _ (wrap field_entropy)
          let s3' ← lift (Array.to_slice (Array.make 4#usize [aspis_prover.state_only_entropy.POOL_V1_SOURCE_SEED_DOMAIN, s, s1, s2]))
          let a2 ← inst.digest hash s3'
          let source_mask_seed ← zeroize.Zeroizing.new _ a2
          let _ ← zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize _ (wrap field_entropy)
          Result.ok (core.result.Result.Ok (({ mask_nonce, precommit_binding := binding, reserved_context := ctx, leaf_salt_seed := wrap leaf_seed, source_mask_seed } : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets), val), nonce_store1)
        else Result.ok (core.result.Result.Err aspis_prover.state_only_hiding.StateOnlyMaskBuildError.ReusedMaskNonce, nonce_store1)
      | core.ops.control_flow.ControlFlow.Break res_err =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets × aspis_prover.state_only_hiding.StateOnlyMaskMaterial)
          (core.convert.FromSame aspis_prover.state_only_hiding.StateOnlyMaskBuildError) res_err
        Result.ok (r1, nonce_store1)
    else Result.ok (core.result.Result.Err aspis_prover.state_only_hiding.StateOnlyMaskBuildError.ReusedMaskNonce, nonce_store1)) = _
  rw [hres, rbind_ok]
  simp only [↓reduceIte]
  rw [hderef field_entropy, rbind_ok, hpr_eq, rbind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, rbind_ok, hpr_cons, ↓reduceIte, rbind_lift]
  have henc' : aspis_core.state_only_hiding.StateOnlyHidingContext.encode ctx = Result.ok enc := henc
  rw [henc', rbind_ok, hasref field_entropy, rbind_ok, hO.1, rbind_ok,
    hnew (O (keyBytes s3)), rbind_ok, hzero_ok, rbind_ok]

/-- Exact model digest for `derive_pool_v1_leaf_salt_with_digest`, matching `Priv.P7.Seeds`
(`Forest.domain`) and `Priv.P8.Derivation` (`bindDomain`, `descriptor`) byte-for-byte. -/
def modelLeafSalt (O : Bytes → Block) (binding stmt_digest mask_nonce leaf_seed : Block)
    (tree_tag : U8) (leaf_index : U32) : Block :=
  let ctxBytes := [1] ++ octets (value stmt_digest) ++
    (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints)
  let attempt_binding := O (Derivation.bindDomain ++ octets (value binding) ++
    (ctxBytes ++ Derivation.descriptor))
  O (V2.ZK.Hybrid.Lazy.Forest.domain ++ octets (value attempt_binding) ++
    octets (value mask_nonce) ++ [byte tree_tag] ++ le32 leaf_index.val ++
    octets (value leaf_seed))

theorem derive_pool_v1_leaf_salt_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H) (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (wrap : Block → zeroize.Zeroizing Block)
    (hasref : ∀ x, zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (wrap x) =
      Result.ok (Array.to_slice x))
    (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (binding stmt_digest mask_nonce leaf_seed : Block)
    (hmn : reserved.mask_nonce = mask_nonce)
    (hpb : reserved.precommit_binding = binding)
    (hctx : reserved.reserved_context = attemptContext stmt_digest mask_nonce)
    (hls : reserved.leaf_salt_seed = wrap leaf_seed)
    (tree_tag : U8) (leaf_index : U32) :
    aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
      inst reserved hash (attemptContext stmt_digest mask_nonce) tree_tag leaf_index =
      Result.ok (core.result.Result.Ok (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed tree_tag leaf_index)) := by
  let ctx := attemptContext stmt_digest mask_nonce
  have hval_ctx : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context
      reserved ctx = Result.ok (core.result.Result.Ok ()) := by
    unfold aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context
    rw [hctx, hmn]
    have hctx_eq : aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext.eq
        ctx ctx = Result.ok true := by
      unfold aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext.eq
      simp only [↓reduceIte, partialEqArray_u8_eq, decide_true, bind_ok]
    have hne_ctx : core.cmp.PartialEq.ne.trait_default
        aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext
        ctx ctx = Result.ok false := by
      unfold core.cmp.PartialEq.ne.trait_default
      change (do let b ← aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext.eq ctx ctx; Result.ok (!b)) = _
      rw [hctx_eq, rbind_ok]; rfl
    have hleg : (aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1 =
        aspis_core.state_only_hiding.PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT) = False := by
      unfold aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
        aspis_core.state_only_hiding.PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT
      decide
    dsimp only [ctx, attemptContext] at hne_ctx ⊢
    simp only [hleg, ↓reduceIte, decide_true, bind_ok, hne_ctx, Bool.false_eq_true,
      partialEqArray_u8_ne, ne_eq, not_true_eq_false, decide_false]
  have hab := attempt_binding_refines inst hash O hO binding stmt_digest mask_nonce
  unfold aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
  rw [hval_ctx, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hpb, hmn, hls]
  dsimp only [attemptContext] at hab ⊢
  rw [hab, bind_ok]
  simp only [bind_lift, hasref leaf_seed, bind_ok, hO.1]
  congr 2
  unfold modelLeafSalt keyBytes
  simp only [Array.val_to_slice, Array.make_val, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    leafSaltDomain_eq, octets_value, word_bytes, List.append_assoc]
  rfl

/-! ### Part 2: `inactive_sum_f`, `derive_balanced_h_padding`, and `derive_balanced_d` -/

/-- Active-row predicate matching the exact bit-mask test on `ACTIVE_ROW_MASKS_24` (computable `Bool`!). -/
def isActiveMask24 (r : ℕ) : Bool :=
  if h : r / 16 < 64 then
    let w := (ACTIVE_ROW_MASKS_24.val[r / 16]'(by rw [ACTIVE_ROW_MASKS_24.property]; exact h)).val
    ((w >>> (r % 16)) % 2) == 1
  else false

private theorem isActiveMask24_13 : isActiveMask24 13 = false := by
  unfold isActiveMask24 ACTIVE_ROW_MASKS_24; decide

private theorem isActiveMask24_1023 : isActiveMask24 1023 = false := by
  unfold isActiveMask24 ACTIVE_ROW_MASKS_24; decide

private theorem len_64_masks : ACTIVE_ROW_MASKS_24.val.length = 64 := ACTIVE_ROW_MASKS_24.property

private theorem mask_bit_eval (row : Usize) (hr : row.val < 1024) :
    let hi := Usize.wrapping_shr row 4#u32
    let w := ACTIVE_ROW_MASKS_24.val[row.val / 16]'(by rw [len_64_masks]; omega)
    let bit := w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row &&& 15#usize))
    hi.val = row.val / 16 ∧
    Array.index_usize ACTIVE_ROW_MASKS_24 hi = Result.ok w ∧
    (bit != 0#u16) = isActiveMask24 row.val ∧
    (bit = 0#u16 ↔ isActiveMask24 row.val = false) := by
  have hi_val : (Usize.wrapping_shr row 4#u32).val = row.val / 16 := by
    rw [usize_shr_val row 4#u32 (by decide), Nat.shiftRight_eq_div_pow]; rfl
  have hi_lt : (Usize.wrapping_shr row 4#u32).val < 64 := by omega
  have hidx : Array.index_usize ACTIVE_ROW_MASKS_24 (Usize.wrapping_shr row 4#u32) =
      Result.ok (ACTIVE_ROW_MASKS_24.val[row.val / 16]'(by rw [len_64_masks]; omega)) := by
    rw [array_index_get ACTIVE_ROW_MASKS_24 (Usize.wrapping_shr row 4#u32) (by change _ < 64; exact hi_lt)]
    congr 1; simp only [hi_val]
  have hi2_val : (row &&& 15#usize).val = row.val % 16 := by
    rw [usize_and_val]
    have h15 : (15#usize).val = 15 := rfl
    rw [h15]
    exact Nat.and_two_pow_sub_one_eq_mod row.val 4
  have hi3_val : (UScalar.cast .U32 (row &&& 15#usize)).val = row.val % 16 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hi2_val]; change row.val % 16 < 2 ^ 32; omega)]
    exact hi2_val
  have h1_u16 : (1#u16).val = 1 := rfl
  have hi4_val : (U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row &&& 15#usize))).val = 2 ^ (row.val % 16) := by
    have hlt16 : (UScalar.cast .U32 (row &&& 15#usize)).val < 16 := by rw [hi3_val]; omega
    have hbd65 : (1#u16).val <<< (UScalar.cast .U32 (row &&& 15#usize)).val < 65536 := by
      rw [h1_u16, hi3_val, Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : row.val % 16 < 16)
    rw [u16_shl_val 1#u16 _ hlt16 hbd65, h1_u16, hi3_val, Nat.shiftLeft_eq, one_mul]
  let w := ACTIVE_ROW_MASKS_24.val[row.val / 16]'(by rw [len_64_masks]; omega)
  let bit := w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row &&& 15#usize))
  have hbit_val : bit.val = w.val &&& (2 ^ (row.val % 16)) := by
    change (w &&& _).val = _; rw [u16_and_val, hi4_val]
  have hne_iff : (bit != 0#u16) = isActiveMask24 row.val := by
    unfold isActiveMask24
    rw [dite_eq_left (by omega : row.val / 16 < 64), Bool.eq_iff_iff, bne_iff_ne, beq_iff_eq]
    have hbit : (w.val &&& 2 ^ (row.val % 16) ≠ 0) ↔ ((w.val >>> (row.val % 16)) % 2 = 1) := by
      have htb : w.val.testBit (row.val % 16) = decide (w.val / 2 ^ (row.val % 16) % 2 = 1) :=
        Nat.testBit_eq_decide_div_mod_eq
      rw [← Nat.shiftRight_eq_div_pow] at htb
      have hiff : ((w.val >>> (row.val % 16)) % 2 = 1) ↔
          w.val.testBit (row.val % 16) = true := by
        rw [htb, decide_eq_true_eq]
      rw [hiff]
      constructor
      · intro hne
        by_contra hf
        have hf' : w.val.testBit (row.val % 16) = false := Bool.eq_false_iff.mpr hf
        apply hne
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hi : row.val % 16 = i
        · subst hi; simp [hf']
        · simp [hi]
      · intro ht heq
        have := congrArg (fun n => n.testBit (row.val % 16)) heq
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit] at this
        simp [ht] at this
    rw [← hbit]
    constructor
    · intro hne heq; apply hne; apply UScalar.val_eq_imp; rw [hbit_val]; exact heq
    · intro hne heq; apply hne; have := congrArg UScalar.val heq; rwa [hbit_val] at this
  refine ⟨hi_val, hidx, hne_iff, ?_⟩
  rw [← hne_iff, bne_eq_false_iff_eq]

private theorem inactive_sum_f_loop_refines (values : Array Quintic 1024#usize)
    (hvals : ∀ r : ℕ, (hr : r < 1024) → CanonF (values.val[r]'(by rw [len_1024]; exact hr)))
    (s : Usize) (hs : s.val ≤ 1024) (acc : Quintic) (hacc_c : CanonF acc) :
    ∃ res : Quintic,
      f5w24_prover.inactive_sum_f_loop { start := s, «end» := 1024#usize } values ACTIVE_ROW_MASKS_24 acc =
        Result.ok res ∧
      CanonF res ∧
      absF res = absF acc +
        ∑ r ∈ (Finset.Ico s.val 1024).filter (fun r => !isActiveMask24 r),
          if hr : r < 1024 then absF (values.val[r]'(by rw [len_1024]; exact hr)) else 0 := by
  generalize hrem : 1024 - s.val = rem
  induction rem generalizing s acc with
  | zero =>
    have hge : ¬ s.val < (1024#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    have hemp : Finset.Ico s.val 1024 = ∅ := Finset.Ico_eq_empty (by omega)
    refine ⟨acc, ?_, hacc_c, by simp [hemp]⟩
    have hbody : f5w24_prover.inactive_sum_f_loop.body values ACTIVE_ROW_MASKS_24
        { start := s, «end» := 1024#usize } acc = Result.ok (ControlFlow.done acc) := by
      unfold f5w24_prover.inactive_sum_f_loop.body
      rw [range_next_ge s 1024#usize hge, bind_ok]; rfl
    unfold f5w24_prover.inactive_sum_f_loop; rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : s.val < (1024#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    have hlt' : s.val < 1024 := hlt
    obtain ⟨s1, hnext, hs1⟩ := range_next_lt s 1024#usize hlt (by decide)
    obtain ⟨_, hidx_m, _, hbit_zero⟩ := mask_bit_eval s hlt'
    have hico : Finset.Ico s.val 1024 = insert s.val (Finset.Ico s1.val 1024) := by
      rw [hs1, ← Finset.insert_Ico_add_one_left_eq_Ico hlt']
    have hnotmem : s.val ∉ Finset.Ico s1.val 1024 := by simp [Finset.mem_Ico, hs1]
    have hfilt : (Finset.Ico s.val 1024).filter (fun r => !isActiveMask24 r) =
        if !isActiveMask24 s.val then
          insert s.val ((Finset.Ico s1.val 1024).filter (fun r => !isActiveMask24 r))
        else (Finset.Ico s1.val 1024).filter (fun r => !isActiveMask24 r) := by
      rw [hico, Finset.filter_insert]
    cases hact : isActiveMask24 s.val with
    | false =>
      have hbz := hbit_zero.mpr hact
      have hidx : Array.index_usize values s = Result.ok (values.val[s.val]'(by rw [len_1024]; exact hlt')) :=
        array_index_get values s hlt
      obtain ⟨acc1, hadd, hacc1_c, hacc1_v⟩ := f_add acc (values.val[s.val]'(by rw [len_1024]; exact hlt'))
        hacc_c (hvals s.val hlt')
      obtain ⟨res, hloop, hres_c, hres_v⟩ := ih s1 (by omega) acc1 hacc1_c (by omega)
      have hbody : f5w24_prover.inactive_sum_f_loop.body values ACTIVE_ROW_MASKS_24 { start := s, «end» := 1024#usize } acc =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 1024#usize }, acc1)) := by
        unfold f5w24_prover.inactive_sum_f_loop.body
        rw [hnext, bind_ok]
        change (do
          let i ← lift (Usize.wrapping_shr s 4#u32)
          let i1 ← Array.index_usize ACTIVE_ROW_MASKS_24 i
          let i2 ← lift (s &&& 15#usize)
          let i3 ← lift (UScalar.cast .U32 i2)
          let i4 ← lift (U16.wrapping_shl 1#u16 i3)
          let i5 ← lift (i1 &&& i4)
          if i5 = 0#u16 then do
            let q ← Array.index_usize values s
            let acc' ← Quintic.add acc q
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize), acc'))
          else
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize), acc))) = _
        rw [rbind_lift, hidx_m, rbind_ok, rbind_lift, rbind_lift, rbind_lift, rbind_lift,
          ite_eq_left hbz, hidx, rbind_ok, hadd, rbind_ok]
      refine ⟨res, ?_, hres_c, ?_⟩
      · unfold f5w24_prover.inactive_sum_f_loop at hloop ⊢; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop
      · rw [hres_v, hacc1_v, hfilt, hact]
        simp only [Bool.not_false, ↓reduceIte,
          Finset.sum_insert (show s.val ∉ (Finset.Ico s1.val 1024).filter (fun r => !isActiveMask24 r) from
            fun hm => hnotmem (Finset.mem_filter.mp hm).1),
          dite_eq_left hlt']
        ring
    | true =>
      have hbnz : ¬ ((ACTIVE_ROW_MASKS_24.val[s.val / 16]'(by rw [len_64_masks]; omega) &&&
          U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) = 0#u16) := by
        intro h; have := hbit_zero.mp h; rw [hact] at this; cases this
      obtain ⟨res, hloop, hres_c, hres_v⟩ := ih s1 (by omega) acc hacc_c (by omega)
      have hbody : f5w24_prover.inactive_sum_f_loop.body values ACTIVE_ROW_MASKS_24 { start := s, «end» := 1024#usize } acc =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 1024#usize }, acc)) := by
        unfold f5w24_prover.inactive_sum_f_loop.body
        rw [hnext, bind_ok]
        change (do
          let i ← lift (Usize.wrapping_shr s 4#u32)
          let i1 ← Array.index_usize ACTIVE_ROW_MASKS_24 i
          let i2 ← lift (s &&& 15#usize)
          let i3 ← lift (UScalar.cast .U32 i2)
          let i4 ← lift (U16.wrapping_shl 1#u16 i3)
          let i5 ← lift (i1 &&& i4)
          if i5 = 0#u16 then do
            let q ← Array.index_usize values s
            let acc' ← Quintic.add acc q
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize), acc'))
          else
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize), acc))) = _
        rw [rbind_lift, hidx_m, rbind_ok, rbind_lift, rbind_lift, rbind_lift, rbind_lift,
          ite_eq_right hbnz]
      refine ⟨res, ?_, hres_c, ?_⟩
      · unfold f5w24_prover.inactive_sum_f_loop at hloop ⊢; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop
      · rw [hres_v, hfilt, hact]; simp

theorem inactive_sum_f_refines (values : Array Quintic 1024#usize)
    (hvals : ∀ r : ℕ, (hr : r < 1024) → CanonF (values.val[r]'(by rw [len_1024]; exact hr))) :
    ∃ res : Quintic,
      f5w24_prover.inactive_sum_f values ACTIVE_ROW_MASKS_24 = Result.ok res ∧
      CanonF res ∧
      absF res = ∑ r ∈ (Finset.range 1024).filter (fun r => !isActiveMask24 r),
        if hr : r < 1024 then absF (values.val[r]'(by rw [len_1024]; exact hr)) else 0 := by
  obtain ⟨res, heq, hc, hv⟩ := inactive_sum_f_loop_refines values hvals 0#usize (by decide)
    Quintic.ZERO quintic_zero_canon
  refine ⟨res, heq, hc, ?_⟩
  rw [hv, quintic_zero_abs, zero_add]
  have hr : Finset.Ico (0#usize).val 1024 = Finset.range 1024 := by
    ext r; simp [Finset.mem_range]
  rw [hr]

private theorem derive_balanced_h_padding_loop_refines
    (s : Usize) (hs : s.val ≤ 1024)
    (pad : Array Quintic 1024#usize)
    (hpad_c : ∀ r : ℕ, (hr : r < 1024) → CanonF (pad.val[r]'(by rw [len_1024]; exact hr)))
    (hpad_z : ∀ r : ℕ, (hr : r < s.val) → isActiveMask24 r = true →
      absF (pad.val[r]'(by rw [len_1024]; omega)) = 0)
    (last_inact : Usize) (hlast_lt : last_inact.val < 1024) :
    ∃ (pad' : Array Quintic 1024#usize) (last' : Usize),
      f5w24_prover.derive_balanced_h_padding_loop { start := s, «end» := 1024#usize }
        ACTIVE_ROW_MASKS_24 pad last_inact = Result.ok (pad', last') ∧
      (∀ r : ℕ, (hr : r < 1024) → CanonF (pad'.val[r]'(by rw [len_1024]; exact hr))) ∧
      (∀ r : ℕ, (hr : r < 1024) → isActiveMask24 r = true →
        absF (pad'.val[r]'(by rw [len_1024]; exact hr)) = 0) ∧
      (s.val ≤ 1023 → last'.val = 1023) := by
  generalize hrem : 1024 - s.val = rem
  induction rem generalizing s pad last_inact with
  | zero =>
    have hge : ¬ s.val < (1024#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    refine ⟨pad, last_inact, ?_, hpad_c, fun r hr => hpad_z r (by omega), fun h => by omega⟩
    have hbody : f5w24_prover.derive_balanced_h_padding_loop.body ACTIVE_ROW_MASKS_24
        { start := s, «end» := 1024#usize } pad last_inact =
        Result.ok (ControlFlow.done (pad, last_inact)) := by
      unfold f5w24_prover.derive_balanced_h_padding_loop.body
      rw [range_next_ge s 1024#usize hge, bind_ok]; rfl
    unfold f5w24_prover.derive_balanced_h_padding_loop; rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : s.val < (1024#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    have hlt' : s.val < 1024 := hlt
    obtain ⟨s1, hnext, hs1⟩ := range_next_lt s 1024#usize hlt (by decide)
    obtain ⟨_, hidx_m, hbit_ne, _⟩ := mask_bit_eval s hlt'
    cases hact : isActiveMask24 s.val with
    | true =>
      rw [hact] at hbit_ne
      obtain ⟨pad1, hupd, hpad1_val⟩ := array_update_set pad s Quintic.ZERO hlt
      have hpad1_c : ∀ r : ℕ, (hr : r < 1024) → CanonF (pad1.val[r]'(by rw [len_1024]; exact hr)) := by
        intro r hr
        have hset : pad1.val[r]'(by rw [len_1024]; exact hr) =
            (pad.val.set s.val Quintic.ZERO)[r]'(by rw [List.length_set, len_1024]; exact hr) := by
          simp [hpad1_val]
        rw [hset]; by_cases heq : r = s.val
        · subst heq; rw [List.getElem_set_self]; exact quintic_zero_canon
        · rw [List.getElem_set_ne (Ne.symm heq)]; exact hpad_c r hr
      have hpad1_z : ∀ r : ℕ, (hr : r < s1.val) → isActiveMask24 r = true →
          absF (pad1.val[r]'(by rw [len_1024]; omega)) = 0 := by
        intro r hr ha
        have hset : pad1.val[r]'(by rw [len_1024]; omega) =
            (pad.val.set s.val Quintic.ZERO)[r]'(by rw [List.length_set, len_1024]; omega) := by
          simp [hpad1_val]
        rw [hset]; by_cases heq : r = s.val
        · subst heq; rw [List.getElem_set_self]; exact quintic_zero_abs
        · rw [List.getElem_set_ne (Ne.symm heq)]; exact hpad_z r (by omega) ha
      obtain ⟨pad', last', hloop, hc', hz', hl'⟩ := ih s1 (by omega) pad1 hpad1_c hpad1_z last_inact hlast_lt (by omega)
      have hbody : f5w24_prover.derive_balanced_h_padding_loop.body ACTIVE_ROW_MASKS_24
          { start := s, «end» := 1024#usize } pad last_inact =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 1024#usize }, pad1, last_inact)) := by
        unfold f5w24_prover.derive_balanced_h_padding_loop.body
        rw [hnext, bind_ok]
        change (do
          let i ← lift (Usize.wrapping_shr s 4#u32)
          let i1 ← Array.index_usize ACTIVE_ROW_MASKS_24 i
          let i2 ← lift (s &&& 15#usize)
          let i3 ← lift (UScalar.cast .U32 i2)
          let i4 ← lift (U16.wrapping_shl 1#u16 i3)
          let i5 ← lift (i1 &&& i4)
          if i5 != 0#u16 then do
            let p' ← Array.update pad s Quintic.ZERO
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize), p', last_inact))
          else
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize), pad, s))) = _
        rw [rbind_lift, hidx_m, rbind_ok, rbind_lift, rbind_lift, rbind_lift, rbind_lift,
          ite_eq_left hbit_ne, hupd, rbind_ok]
      refine ⟨pad', last', ?_, hc', hz', ?_⟩
      · unfold f5w24_prover.derive_balanced_h_padding_loop at hloop ⊢; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop
      · intro hsle
        have hne1023 : s.val ≠ 1023 := by
          intro h1023; rw [h1023, isActiveMask24_1023] at hact; cases hact
        exact hl' (by omega)
    | false =>
      rw [hact] at hbit_ne
      have hpad1_z : ∀ r : ℕ, (hr : r < s1.val) → isActiveMask24 r = true →
          absF (pad.val[r]'(by rw [len_1024]; omega)) = 0 := by
        intro r hr ha
        have hne : r ≠ s.val := by intro heq; subst heq; rw [hact] at ha; cases ha
        exact hpad_z r (by omega) ha
      obtain ⟨pad', last', hloop, hc', hz', hl'⟩ := ih s1 (by omega) pad hpad_c hpad1_z s hlt' (by omega)
      have hbody : f5w24_prover.derive_balanced_h_padding_loop.body ACTIVE_ROW_MASKS_24
          { start := s, «end» := 1024#usize } pad last_inact =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 1024#usize }, pad, s)) := by
        unfold f5w24_prover.derive_balanced_h_padding_loop.body
        rw [hnext, bind_ok]
        change (do
          let i ← lift (Usize.wrapping_shr s 4#u32)
          let i1 ← Array.index_usize ACTIVE_ROW_MASKS_24 i
          let i2 ← lift (s &&& 15#usize)
          let i3 ← lift (UScalar.cast .U32 i2)
          let i4 ← lift (U16.wrapping_shl 1#u16 i3)
          let i5 ← lift (i1 &&& i4)
          if i5 != 0#u16 then do
            let p' ← Array.update pad s Quintic.ZERO
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize), p', last_inact))
          else
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize), pad, s))) = _
        rw [rbind_lift, hidx_m, rbind_ok, rbind_lift, rbind_lift, rbind_lift, rbind_lift,
          ite_eq_right (by rw [hbit_ne]; decide)]
      refine ⟨pad', last', ?_, hc', hz', ?_⟩
      · unfold f5w24_prover.derive_balanced_h_padding_loop at hloop ⊢; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop
      · intro hsle
        by_cases hs1023 : s.val = 1023
        · have hs1_eq : s1.val = 1024 := by omega
          have hrem0 : rem = 0 := by omega
          subst hrem0
          have hterm_body : f5w24_prover.derive_balanced_h_padding_loop.body ACTIVE_ROW_MASKS_24
              { start := s1, «end» := 1024#usize } pad s =
              Result.ok (ControlFlow.done (pad, s)) := by
            unfold f5w24_prover.derive_balanced_h_padding_loop.body
            rw [range_next_ge s1 1024#usize (by change ¬ s1.val < 1024; omega), bind_ok]; rfl
          have hterm : f5w24_prover.derive_balanced_h_padding_loop { start := s1, «end» := 1024#usize }
              ACTIVE_ROW_MASKS_24 pad s = Result.ok (pad, s) := by
            unfold f5w24_prover.derive_balanced_h_padding_loop; rw [loop]; dsimp only
            rw [hterm_body, bind_ok]
          rw [hterm, Result.ok.injEq, Prod.mk.injEq] at hloop
          rw [← hloop.2, hs1023]
        · exact hl' (by omega)

/-- **Balanced helper-padding refinement (`derive_balanced_h_padding`)**:
1. If any row `j < 1024` has `colRowDraw = none`, returns `Err verifier.Error.Semantic`.
2. If all 1,024 rows succeed, returns `Ok pad` with canonical `Quintic` entries,
   **zero on every active row** (`isActiveMask24 r = true → absF pad[r] = 0`), and
   **zero sum across all inactive rows**. -/
theorem derive_balanced_h_padding_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hlt : ArrayLtU64Spec)
    (domain_sep : Slice U8) (nonce : Block) (ctx_bytes : Slice U8) :
    let col_seed := O (fColSeedKey domain_sep nonce ctx_bytes)
    ∃ r : core.result.Result (Array Quintic 1024#usize) verifier.Error,
      f5w24_prover.derive_balanced_h_padding inst hash domain_sep nonce ctx_bytes ACTIVE_ROW_MASKS_24 =
        Result.ok r ∧
      ((∀ j : Fin 1024, (colRowDraw O col_seed j).isSome) →
        ∃ pad, r = core.result.Result.Ok pad ∧
          (∀ k : ℕ, (hk : k < 1024) → CanonF (pad.val[k]'(by rw [len_1024]; exact hk))) ∧
          (∀ k : ℕ, (hk : k < 1024) → isActiveMask24 k = true →
            absF (pad.val[k]'(by rw [len_1024]; exact hk)) = 0) ∧
          (∑ k ∈ (Finset.range 1024).filter (fun k => !isActiveMask24 k),
            if hk : k < 1024 then absF (pad.val[k]'(by rw [len_1024]; exact hk)) else 0) = 0) ∧
      ((∃ j : Fin 1024, colRowDraw O col_seed j = none) →
        r = core.result.Result.Err verifier.Error.Semantic) := by
  intro col_seed
  obtain ⟨rc, hrc, hc_ok, hc_none⟩ :=
    derive_f5_column_semantic_iff_failedSeed inst hash O hO hlt domain_sep nonce ctx_bytes
  cases hrc_val : rc with
  | Err e =>
    refine ⟨core.result.Result.Err e, ?_, ?_, ?_⟩
    · unfold f5w24_prover.derive_balanced_h_padding
      rw [hrc, hrc_val, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, rbind_ok]
    · intro hall; obtain ⟨_, hok, _⟩ := hc_ok hall; rw [hrc_val] at hok; cases hok
    · intro hne; obtain ⟨heq, _⟩ := hc_none hne; rw [hrc_val] at heq; exact heq
  | Ok val =>
    by_cases hall : ∀ j : Fin 1024, (colRowDraw O col_seed j).isSome
    · obtain ⟨val', hval_eq, hval_spec⟩ := hc_ok hall
      rw [hrc_val, core.result.Result.Ok.injEq] at hval_eq; subst hval_eq
      have hvc : ∀ r : ℕ, (hr : r < 1024) → CanonF (val.val[r]'(by rw [len_1024]; exact hr)) := by
        intro r hr
        obtain ⟨q, hq_get, hc, _⟩ := hval_spec ⟨r, hr⟩
        rw [List.getElem?_eq_getElem (by rw [len_1024]; exact hr), Option.some.injEq] at hq_get
        rwa [hq_get]
      obtain ⟨pad, last_inact, hloop, hpad_c, hpad_z, hlast_eq⟩ :=
        derive_balanced_h_padding_loop_refines 0#usize (by decide) val hvc (fun _ hr => by change _ < 0 at hr; omega) 0#usize (by decide)
      have hlast1023 : last_inact.val = 1023 := hlast_eq (by decide)
      have hlast_lt : last_inact.val < 1024 := by omega
      obtain ⟨sumq, hsum_eq, hsum_c, hsum_v⟩ := inactive_sum_f_refines pad hpad_c
      have hidx_l : Array.index_usize pad last_inact =
          Result.ok (pad.val[last_inact.val]'(by rw [len_1024]; exact hlast_lt)) :=
        array_index_get pad last_inact hlast_lt
      obtain ⟨q1, hsub_eq, hq1_c, hq1_v⟩ := f_sub
        (pad.val[last_inact.val]'(by rw [len_1024]; exact hlast_lt)) sumq (hpad_c _ hlast_lt) hsum_c
      obtain ⟨pad1, hupd, hpad1_val⟩ := array_update_set pad last_inact q1 hlast_lt
      refine ⟨core.result.Result.Ok pad1, ?_, ?_, ?_⟩
      · unfold f5w24_prover.derive_balanced_h_padding
        rw [hrc, hrc_val, bind_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        rw [hloop, bind_ok]
        change (do
          let sum ← f5w24_prover.inactive_sum_f pad ACTIVE_ROW_MASKS_24
          let q ← Array.index_usize pad last_inact
          let q1 ← Quintic.sub q sum
          let pad' ← Array.update pad last_inact q1
          Result.ok (core.result.Result.Ok pad')) = _
        rw [hsum_eq, rbind_ok, hidx_l, rbind_ok, hsub_eq, rbind_ok, hupd, rbind_ok]
      · intro _
        refine ⟨pad1, rfl, ?_, ?_, ?_⟩
        · intro k hk
          have hset : pad1.val[k]'(by rw [len_1024]; exact hk) =
              (pad.val.set last_inact.val q1)[k]'(by rw [List.length_set, len_1024]; exact hk) := by
            simp [hpad1_val]
          rw [hset]; by_cases hkeq : k = last_inact.val
          · subst hkeq; rw [List.getElem_set_self]; exact hq1_c
          · rw [List.getElem_set_ne (Ne.symm hkeq)]; exact hpad_c k hk
        · intro k hk ha
          have hset : pad1.val[k]'(by rw [len_1024]; exact hk) =
              (pad.val.set last_inact.val q1)[k]'(by rw [List.length_set, len_1024]; exact hk) := by
            simp [hpad1_val]
          have hne : k ≠ last_inact.val := by
            intro heq; rw [heq, hlast1023, isActiveMask24_1023] at ha; cases ha
          rw [hset, List.getElem_set_ne (Ne.symm hne)]; exact hpad_z k hk ha
        · have hmem : last_inact.val ∈ (Finset.range 1024).filter (fun k => !isActiveMask24 k) := by
            rw [Finset.mem_filter, Finset.mem_range, hlast1023]
            exact ⟨by decide, by rw [isActiveMask24_1023]; rfl⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          have hsum_er : ∑ k ∈ ((Finset.range 1024).filter (fun k => !isActiveMask24 k)).erase last_inact.val,
              (if hk : k < 1024 then absF (pad1.val[k]'(by rw [len_1024]; exact hk)) else 0) =
            ∑ k ∈ ((Finset.range 1024).filter (fun k => !isActiveMask24 k)).erase last_inact.val,
              (if hk : k < 1024 then absF (pad.val[k]'(by rw [len_1024]; exact hk)) else 0) := by
            apply Finset.sum_congr rfl; intro k hk
            have hne := (Finset.mem_erase.mp hk).1
            by_cases hlt_k : k < 1024
            · rw [dite_eq_left hlt_k, dite_eq_left hlt_k]
              have hset : pad1.val[k]'(by rw [len_1024]; exact hlt_k) =
                  (pad.val.set last_inact.val q1)[k]'(by rw [List.length_set, len_1024]; exact hlt_k) := by
                simp [hpad1_val]
              rw [hset, List.getElem_set_ne (Ne.symm hne)]
            · rw [dite_eq_right hlt_k, dite_eq_right hlt_k]
          rw [hsum_er, dite_eq_left hlast_lt]
          have hset_self : pad1.val[last_inact.val]'(by rw [len_1024]; exact hlast_lt) = q1 := by
            simp [hpad1_val, List.getElem_set_self]
          rw [hset_self, hq1_v, hsum_v, ← Finset.add_sum_erase _ _ hmem, dite_eq_left hlast_lt]
          ring
      · intro hne; obtain ⟨heq, _⟩ := hc_none hne; rw [hrc_val] at heq; cases heq
    · exfalso
      have hex : ∃ j : Fin 1024, colRowDraw O col_seed j = none := by
        by_contra hno
        apply hall; intro j
        cases hj : colRowDraw O col_seed j
        · exact absurd ⟨j, hj⟩ hno
        · rfl
      obtain ⟨heq, _⟩ := hc_none hex; rw [hrc_val] at heq; cases heq

/-! ### Part 3: `transport.Variant.row S2` = `Payment.swapDigits`, `Variant.coefficients`, and `prove_f5w24_attempt_loop` -/

/-- Exact base-4 digit-permutation formula computed by `transport.Variant.row Variant.S2`. -/
def tauRowNat (j : ℕ) : ℕ :=
  ((j % 4) * 64) + (((j / 4) % 4) * 256) + (((j / 16) % 4) * 16) +
  (((j / 64) % 4) * 1) + (((j / 256) % 4) * 4)

theorem tauRowNat_lt (j : ℕ) (_hj : j < 1024) : tauRowNat j < 1024 := by
  unfold tauRowNat; omega

theorem tauRowNat_eq_swapDigits (j : Fin 1024) :
    tauRowNat j.val = (Payment.swapDigits j).val := by
  revert j; decide

private def tauValAt (k : ℕ) : ℕ :=
  match k with | 0 => 3 | 1 => 4 | 2 => 2 | 3 => 0 | _ => 1

private theorem tau_val_at (k : Fin 5) :
    (transport.TAU.val[k.val]'(by rw [transport.TAU.property]; exact k.isLt)).val = tauValAt k.val := by
  revert k; unfold transport.TAU tauValAt; decide

private theorem variant_row_s2_step (j : Usize) (hj : j.val < 1024) :
    transport.Variant.row transport.Variant.S2 j =
      Result.ok (UScalar.ofNatCore (tauRowNat j.val)
        (usize_lt_pow (tauRowNat j.val) (by have := tauRowNat_lt j.val hj; omega))) := by
  have hlt_pow := usize_lt_pow 100000 (by decide)
  have hneq_d : transport.Variant.Insts.CoreCmpPartialEqVariant.eq transport.Variant.S2 transport.Variant.D =
      Result.ok false := by
    unfold transport.Variant.Insts.CoreCmpPartialEqVariant.eq transport.Variant.read_discriminant
    simp
  have htau_len : transport.TAU.val.length = 5 := transport.TAU.property
  have hstep (d : Usize) (hd : d.val < 5) (out : Usize) (_hout : out.val < 1024) :
      ∃ out1 : Usize,
        transport.Variant.row_loop.body j { start := d, «end» := 5#usize } out =
          Result.ok (ControlFlow.cont ({ start := UScalar.ofNatCore (d.val + 1) (by omega), «end» := 5#usize }, out1)) ∧
        out1.val = out.val ||| (((j.val >>> (2 * d.val)) &&& 3) <<< (2 * tauValAt d.val)) := by
    obtain ⟨d1, hnext, hd1⟩ := range_next_lt d 5#usize hd (by decide)
    have hd1_eq : d1 = UScalar.ofNatCore (d.val + 1) (by omega) := UScalar.val_eq_imp _ _ hd1
    rw [hd1_eq] at hnext
    have hi_val : (Usize.wrapping_mul 2#usize d).val = 2 * d.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (by change 2 * d.val < _; omega)
    have hi1_val : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d)).val = 2 * d.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hi_val]; change 2 * d.val < 2 ^ 32; omega)]; exact hi_val
    have hi2_val : (Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))).val = j.val >>> (2 * d.val) := by
      rw [usize_shr_val j _ (by rw [hi1_val]; omega), hi1_val]
    have hi3_val : ((Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))) &&& 3#usize).val =
        (j.val >>> (2 * d.val)) &&& 3 := by
      rw [usize_and_val, hi2_val]; rfl
    have hidx : Array.index_usize transport.TAU d = Result.ok (transport.TAU.val[d.val]'(by rw [htau_len]; exact hd)) :=
      array_index_get transport.TAU d hd
    let td := transport.TAU.val[d.val]'(by rw [htau_len]; exact hd)
    have htd_eq : td.val = tauValAt d.val := tau_val_at ⟨d.val, hd⟩
    have htd_lt : td.val < 5 := by
      rw [htd_eq]; unfold tauValAt
      have hdv : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 := by omega
      rcases hdv with h | h | h | h | h <;> simp [h]
    have hi5_val : (Usize.wrapping_mul 2#usize td).val = 2 * td.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (by change 2 * td.val < _; omega)
    have hi6_val : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize td)).val = 2 * td.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hi5_val]; change 2 * td.val < 2 ^ 32; omega)]; exact hi5_val
    have hbd : ((j.val >>> (2 * d.val)) &&& 3) ≤ 3 := by
      have := Nat.and_two_pow_sub_one_eq_mod (j.val >>> (2 * d.val)) 2
      change (j.val >>> (2 * d.val)) &&& 3 = (j.val >>> (2 * d.val)) % 4 at this; omega
    have hsh : ((j.val >>> (2 * d.val)) &&& 3) <<< (2 * td.val) < 1024 := by
      rw [Nat.shiftLeft_eq]
      have hp : 2 ^ (2 * td.val) ≤ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * td.val ≤ 8)
      nlinarith
    have hi7_val : (Usize.wrapping_shl ((Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))) &&& 3#usize)
        (UScalar.cast .U32 (Usize.wrapping_mul 2#usize td))).val =
        ((j.val >>> (2 * d.val)) &&& 3) <<< (2 * td.val) := by
      have hsh_lt : ((Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))) &&& 3#usize).val <<<
          (UScalar.cast .U32 (Usize.wrapping_mul 2#usize td)).val < 100000 := by
        rw [hi3_val, hi6_val]; omega
      rw [usize_shl_val _ _ (by rw [hi6_val]; omega) hsh_lt, hi3_val, hi6_val]
    refine ⟨out ||| Usize.wrapping_shl ((Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))) &&& 3#usize)
        (UScalar.cast .U32 (Usize.wrapping_mul 2#usize td)), ?_, ?_⟩
    · unfold transport.Variant.row_loop.body
      rw [hnext, bind_ok]
      change (do
        let i ← lift (Usize.wrapping_mul 2#usize d)
        let i1 ← lift (UScalar.cast .U32 i)
        let i2 ← lift (Usize.wrapping_shr j i1)
        let i3 ← lift (i2 &&& 3#usize)
        let i4 ← Array.index_usize transport.TAU d
        let i5 ← lift (Usize.wrapping_mul 2#usize i4)
        let i6 ← lift (UScalar.cast .U32 i5)
        let i7 ← lift (Usize.wrapping_shl i3 i6)
        let out' ← lift (out ||| i7)
        Result.ok (ControlFlow.cont (({ start := UScalar.ofNatCore (d.val + 1) (by omega), «end» := 5#usize } : core.ops.range.Range Usize), out'))) = _
      rw [rbind_lift, rbind_lift, rbind_lift, rbind_lift, hidx, rbind_ok, rbind_lift, rbind_lift, rbind_lift, rbind_lift]
    · rw [usize_or_val, hi7_val, htd_eq]
  obtain ⟨o1, hs0, ho1⟩ := hstep 0#usize (by decide) 0#usize (by decide)
  change o1.val = 0 ||| ((j.val >>> 0 &&& 3) <<< 6) at ho1
  have ho1_lt : o1.val < 2 ^ 10 := by
    rw [ho1, Nat.zero_or, Nat.shiftRight_zero, Nat.shiftLeft_eq]
    have : j.val &&& 3 ≤ 3 := by
      change j.val &&& (2 ^ 2 - 1) ≤ 3; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    omega
  obtain ⟨o2, hs1, ho2⟩ := hstep 1#usize (by decide) o1 ho1_lt
  change o2.val = o1.val ||| ((j.val >>> 2 &&& 3) <<< 8) at ho2
  have ho2_lt : o2.val < 2 ^ 10 := by
    rw [ho2]
    have h2 : ((j.val >>> 2 &&& 3) <<< 8) < 2 ^ 10 := by
      rw [Nat.shiftLeft_eq]
      have : (j.val >>> 2) &&& 3 ≤ 3 := by
        change (j.val >>> 2) &&& (2 ^ 2 - 1) ≤ 3; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      omega
    exact Nat.or_lt_two_pow ho1_lt h2
  obtain ⟨o3, hs2, ho3⟩ := hstep 2#usize (by decide) o2 ho2_lt
  change o3.val = o2.val ||| ((j.val >>> 4 &&& 3) <<< 4) at ho3
  have ho3_lt : o3.val < 2 ^ 10 := by
    rw [ho3]
    have h3 : ((j.val >>> 4 &&& 3) <<< 4) < 2 ^ 10 := by
      rw [Nat.shiftLeft_eq]
      have : (j.val >>> 4) &&& 3 ≤ 3 := by
        change (j.val >>> 4) &&& (2 ^ 2 - 1) ≤ 3; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      omega
    exact Nat.or_lt_two_pow ho2_lt h3
  obtain ⟨o4, hs3, ho4⟩ := hstep 3#usize (by decide) o3 ho3_lt
  change o4.val = o3.val ||| ((j.val >>> 6 &&& 3) <<< 0) at ho4
  have ho4_lt : o4.val < 2 ^ 10 := by
    rw [ho4]
    have h4 : ((j.val >>> 6 &&& 3) <<< 0) < 2 ^ 10 := by
      rw [Nat.shiftLeft_eq]
      have : (j.val >>> 6) &&& 3 ≤ 3 := by
        change (j.val >>> 6) &&& (2 ^ 2 - 1) ≤ 3; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      omega
    exact Nat.or_lt_two_pow ho3_lt h4
  obtain ⟨o5, hs4, ho5⟩ := hstep 4#usize (by decide) o4 ho4_lt
  change o5.val = o4.val ||| ((j.val >>> 8 &&& 3) <<< 2) at ho5
  have hdone : transport.Variant.row_loop.body j { start := 5#usize, «end» := 5#usize } o5 =
      Result.ok (ControlFlow.done o5) := by
    unfold transport.Variant.row_loop.body; rw [range_next_ge 5#usize 5#usize (by decide), bind_ok]; rfl
  have hrun5 : transport.Variant.row_loop { start := 5#usize, «end» := 5#usize } j o5 = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hdone, bind_ok]
  have hrun4 : transport.Variant.row_loop { start := 4#usize, «end» := 5#usize } j o4 = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hs4, bind_ok]; exact hrun5
  have hrun3 : transport.Variant.row_loop { start := 3#usize, «end» := 5#usize } j o3 = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hs3, bind_ok]; exact hrun4
  have hrun2 : transport.Variant.row_loop { start := 2#usize, «end» := 5#usize } j o2 = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hs2, bind_ok]; exact hrun3
  have hrun1 : transport.Variant.row_loop { start := 1#usize, «end» := 5#usize } j o1 = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hs1, bind_ok]; exact hrun2
  have hloop_eq : transport.Variant.row_loop { start := 0#usize, «end» := 5#usize } j 0#usize = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hs0, bind_ok]; exact hrun1
  have ho5_eq : o5.val = tauRowNat j.val := by
    rw [ho5, ho4, ho3, ho2, ho1]
    have hfn : ∀ n : Fin 1024,
        ((((0 ||| ((n.val >>> 0 &&& 3) <<< 6)) ||| ((n.val >>> 2 &&& 3) <<< 8)) |||
          ((n.val >>> 4 &&& 3) <<< 4)) ||| ((n.val >>> 6 &&& 3) <<< 0)) |||
          ((n.val >>> 8 &&& 3) <<< 2) = tauRowNat n.val := by decide
    exact hfn ⟨j.val, hj⟩
  unfold transport.Variant.row
  rw [hneq_d, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, hloop_eq, Result.ok.injEq]
  exact UScalar.val_eq_imp _ _ ho5_eq

theorem variant_row_s2_refines (j : Fin 1024) :
    transport.Variant.row transport.Variant.S2
      (UScalar.ofNatCore j.val (usize_lt_pow j.val (by have := j.isLt; omega))) =
      Result.ok (UScalar.ofNatCore (Payment.swapDigits j).val
        (usize_lt_pow (Payment.swapDigits j).val (by have := (Payment.swapDigits j).isLt; omega))) := by
  have hj_u : (UScalar.ofNatCore j.val (usize_lt_pow j.val (by have := j.isLt; omega)) : Usize).val < 1024 := j.isLt
  rw [variant_row_s2_step _ hj_u, Result.ok.injEq]
  exact UScalar.val_eq_imp _ _ (tauRowNat_eq_swapDigits j)

/-- **S2 coefficient permutation refinement (`transport.Variant.coefficients S2`)**:
for any 1,024-element array `rows`, `Variant.coefficients S2 rows` succeeds and places
`rows[Payment.swapDigits j]` at coefficient index `j` for all `j : Fin 1024`. -/
theorem variant_coefficients_s2_refines {T : Type} (copyInst : core.marker.Copy T)
    (rows : Array T 1024#usize) :
    ∃ coeffs : Array T 1024#usize,
      transport.Variant.coefficients copyInst transport.Variant.S2 rows = Result.ok coeffs ∧
      ∀ j : Fin 1024,
        coeffs.val[j.val]'(by rw [len_1024]; exact j.isLt) =
        rows.val[(Payment.swapDigits j).val]'(by rw [len_1024]; exact (Payment.swapDigits j).isLt) := by
  have hspec := core.array.from_fn.spec (T := T) (F := transport.Variant.coefficients.closure T)
    1024#usize
    (transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT copyInst)
    (rows, transport.Variant.S2)
    (fun _ g => g = (rows, transport.Variant.S2))
    (fun idx v => ∃ h : idx < 1024, v = rows.val[(Payment.swapDigits ⟨idx, h⟩).val]'(by rw [len_1024]; exact (Payment.swapDigits _).isLt))
    rfl
    (fun i g hi hg => by
      subst hg
      have hi' : i.val < 1024 := hi
      have hi_eq : i = UScalar.ofNatCore i.val (usize_lt_pow i.val (by omega)) :=
        UScalar.val_eq_imp _ _ rfl
      let idx_u : Usize := UScalar.ofNatCore (Payment.swapDigits ⟨i.val, hi'⟩).val
        (usize_lt_pow _ (by have := (Payment.swapDigits ⟨i.val, hi'⟩).isLt; omega))
      have hrow : transport.Variant.row transport.Variant.S2 i = Result.ok idx_u := by
        rw [hi_eq]; exact variant_row_s2_refines ⟨i.val, hi'⟩
      have hidx : Array.index_usize rows idx_u =
          Result.ok (rows.val[(Payment.swapDigits ⟨i.val, hi'⟩).val]'(by rw [len_1024]; exact (Payment.swapDigits _).isLt)) :=
        array_index_get rows idx_u (Payment.swapDigits ⟨i.val, hi'⟩).isLt
      have hcall : (transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT copyInst).call_mut
          (rows, transport.Variant.S2) i =
          Result.ok (rows.val[(Payment.swapDigits ⟨i.val, hi'⟩).val]'(by rw [len_1024]; exact (Payment.swapDigits _).isLt),
            (rows, transport.Variant.S2)) := by
        unfold transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
          transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut
        change (do
          let idx ← transport.Variant.row transport.Variant.S2 i
          let t ← Array.index_usize rows idx
          Result.ok (t, ((rows, transport.Variant.S2) : transport.Variant.coefficients.closure T))) = _
        rw [hrow, rbind_ok, hidx, rbind_ok]
      rw [hcall]
      exact (Aeneas.Std.WP.spec_ok _).mpr ⟨⟨hi', rfl⟩, rfl⟩)
  obtain ⟨coeffs, hcoeffs, hpost⟩ := spec_elim hspec
  refine ⟨coeffs, hcoeffs, fun j => ?_⟩
  obtain ⟨_, hv⟩ := hpost j.val (by rw [len_1024]; exact j.isLt)
  exact hv

/-- `Trace24.clone` returns `Result.ok trace` identically. -/
theorem trace24_clone_refines (tr : Trace24) :
    Trace24.Insts.CoreCloneClone.clone tr = Result.ok tr := by
  have hm31 : ∀ x : M31, M31.Insts.CoreCloneClone.clone x = Result.ok x := fun _ => rfl
  have hvec : ∀ v : alloc.vec.Vec M31,
      (core.clone.CloneallocvecVec M31.Insts.CoreCloneClone).clone v = Result.ok v := by
    intro v
    unfold core.clone.CloneallocvecVec alloc.vec.CloneVec.clone
    dsimp only
    obtain ⟨s', hs', heq⟩ := spec_elim (Slice.clone_spec (clone := M31.Insts.CoreCloneClone.clone) (s := v.slice) (fun x _ => hm31 x))
    rw [hs', rbind_ok, ← heq]
  obtain ⟨a1, ha1, heq1⟩ := spec_elim (core.array.CloneArray.clone_spec
    (core.clone.CloneallocvecVec M31.Insts.CoreCloneClone) tr.state (fun v _ => hvec v))
  obtain ⟨a2, ha2, heq2⟩ := spec_elim (core.array.CloneArray.clone_spec
    (core.clone.CloneallocvecVec M31.Insts.CoreCloneClone) tr.aux (fun v _ => hvec v))
  unfold Trace24.Insts.CoreCloneClone.clone
  rw [ha1, bind_ok, ha2, bind_ok, ← heq1, ← heq2]

/-- `Trace24.base_column_array` extracts column `col < 27` of a well-formed `Trace24` without panicking. -/
theorem trace24_base_column_array_refines (tr : Trace24) (hwf : Trace24WF tr) (col : Usize) (hc : col.val < 27) :
    ∃ a : Array M31 1024#usize,
      Trace24.base_column_array tr col = Result.ok a ∧
      ∀ r : ℕ, (hr : r < 1024) →
        a.val[r]'(by rw [len_1024]; exact hr) = traceCell tr col.val r := by
  unfold Trace24.base_column_array
  by_cases hlt24 : col < STATE_COLS_24
  · have hc24 : col.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
    have hidx : Array.index_usize tr.state col =
        Result.ok (tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)) := by
      unfold Array.index_usize; simp [List.getElem?_eq_getElem (by rw [tr.state.property]; exact hc24)]
    let v := tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)
    have hdv : (alloc.vec.Vec.deref v).val = v.val := by
      simp [alloc.vec.Vec.deref, Slice.val, Slice.from, listN_fromList_toList]
    have hlen : (alloc.vec.Vec.deref v).length = (1024#usize).val := by
      change (alloc.vec.Vec.deref v).val.length = 1024; rw [hdv]; exact hwf.1 col.val hc24
    have htf : core.array.TryFromArrayCopySlice.try_from 1024#usize M31.Insts.CoreMarkerCopy
        (alloc.vec.Vec.deref v) =
        Result.ok (core.result.Result.Ok (Array.from (alloc.vec.Vec.deref v).val hlen)) := by
      unfold core.array.TryFromArrayCopySlice.try_from
      rw [dite_eq_left hlen]
    refine ⟨Array.from (alloc.vec.Vec.deref v).val hlen, ?_, ?_⟩
    · rw [ite_eq_left hlt24, hidx, bind_ok, bind_ok, htf, bind_ok]; rfl
    · intro r hr
      have hval : (Array.from (alloc.vec.Vec.deref v).val hlen).val = v.val := by
        rw [Array.from_val, hdv]
      simp only [hval, traceCell, hc24, ↓reduceDIte, v]
      have hr' : r < v.val.length := by rw [hwf.1 col.val hc24]; exact hr
      rw [List.getElem?_eq_getElem hr']; rfl
  · have hc24 : ¬ col.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
    let idx_a := Usize.wrapping_sub col STATE_COLS_24
    have hi_val : idx_a.val = col.val - 24 := by
      unfold idx_a STATE_COLS_24; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
      have hsz := usize_lt_pow 27 (by decide)
      have h24 : (24#usize).val = 24 := rfl
      rw [h24, show col.val + (2 ^ UScalarTy.Usize.numBits - 24) = (col.val - 24) + 2 ^ UScalarTy.Usize.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hi3 : idx_a.val < 3 := by omega
    have hidx : Array.index_usize tr.aux idx_a =
        Result.ok (tr.aux.val[idx_a.val]'(by rw [tr.aux.property]; exact hi3)) := by
      unfold Array.index_usize; simp [List.getElem?_eq_getElem (by rw [tr.aux.property]; exact hi3)]
    let v := tr.aux.val[idx_a.val]'(by rw [tr.aux.property]; exact hi3)
    have hdv : (alloc.vec.Vec.deref v).val = v.val := by
      simp [alloc.vec.Vec.deref, Slice.val, Slice.from, listN_fromList_toList]
    have hlen : (alloc.vec.Vec.deref v).length = (1024#usize).val := by
      change (alloc.vec.Vec.deref v).val.length = 1024; rw [hdv]; exact hwf.2.1 idx_a.val hi3
    have htf : core.array.TryFromArrayCopySlice.try_from 1024#usize M31.Insts.CoreMarkerCopy
        (alloc.vec.Vec.deref v) =
        Result.ok (core.result.Result.Ok (Array.from (alloc.vec.Vec.deref v).val hlen)) := by
      unfold core.array.TryFromArrayCopySlice.try_from
      rw [dite_eq_left hlen]
    refine ⟨Array.from (alloc.vec.Vec.deref v).val hlen, ?_, ?_⟩
    · rw [ite_eq_right hlt24, bind_lift]
      change (do
        let src ← (do let v0 ← Array.index_usize tr.aux idx_a; Result.ok (alloc.vec.Vec.deref v0))
        let r ← core.array.TryFromArrayCopySlice.try_from 1024#usize M31.Insts.CoreMarkerCopy src
        core.result.Result.unwrap core.fmt.DebugTryFromSliceError r) = _
      rw [hidx, rbind_ok, rbind_ok, htf, rbind_ok]; rfl
    · intro r hr
      have hval : (Array.from (alloc.vec.Vec.deref v).val hlen).val = v.val := by
        rw [Array.from_val, hdv]
      have hsub3 : col.val - 24 < 3 := by omega
      have hveq : tr.aux.val[idx_a.val]'(by rw [tr.aux.property]; exact hi3) =
          tr.aux.val[col.val - 24]'(by rw [tr.aux.property]; exact hsub3) := by
        simp only [hi_val]
      have hl_eq : (Array.from (alloc.vec.Vec.deref v).val hlen).val[r]'(by rw [len_1024]; exact hr) =
          v.val[r]'(by rw [hwf.2.1 idx_a.val hi3]; exact hr) := by simp only [hval]
      rw [hl_eq]
      simp only [traceCell, hc24, ↓reduceDIte, hc, v, hveq]
      have hr' : r < (tr.aux.val[col.val - 24]'(by rw [tr.aux.property]; exact hsub3)).val.length := by
        rw [hwf.2.1 (col.val - 24) hsub3]; exact hr
      simp [List.getElem?_eq_getElem hr']

theorem prove_f5w24_attempt_loop_refines (noised : Trace24) (hwf : Trace24WF noised) :
    ∀ (s : Usize) (hs : s.val ≤ 27)
      (br bc : Array (Array M31 1024#usize) 27#usize)
      (_ : ∀ c : ℕ, (hc : c < s.val) → ∀ r : Fin 1024,
        (br.val[c]'(by rw [br.property]; change c < 27; omega)).val[r.val]'(by rw [len_1024]; exact r.isLt) =
          traceCell noised c r.val ∧
        (bc.val[c]'(by rw [bc.property]; change c < 27; omega)).val[r.val]'(by rw [len_1024]; exact r.isLt) =
          traceCell noised c (Payment.swapDigits r).val),
    ∃ br' bc' : Array (Array M31 1024#usize) 27#usize,
      f5w24_prover.prove_f5w24_attempt_loop { start := s, «end» := 27#usize } noised br bc =
        Result.ok (br', bc') ∧
      ∀ c : ℕ, (hc : c < 27) → ∀ r : Fin 1024,
        (br'.val[c]'(by rw [br'.property]; exact hc)).val[r.val]'(by rw [len_1024]; exact r.isLt) =
          traceCell noised c r.val ∧
        (bc'.val[c]'(by rw [bc'.property]; exact hc)).val[r.val]'(by rw [len_1024]; exact r.isLt) =
          traceCell noised c (Payment.swapDigits r).val := by
  intro s hs br bc hprev
  generalize hrem : 27 - s.val = rem
  induction rem generalizing s br bc with
  | zero =>
    have hge : ¬ s.val < (27#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    refine ⟨br, bc, ?_, fun c hc => hprev c (by omega)⟩
    have hbody : f5w24_prover.prove_f5w24_attempt_loop.body noised
        { start := s, «end» := 27#usize } br bc = Result.ok (ControlFlow.done (br, bc)) := by
      unfold f5w24_prover.prove_f5w24_attempt_loop.body
      rw [range_next_ge s 27#usize hge, bind_ok]; rfl
    unfold f5w24_prover.prove_f5w24_attempt_loop; rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : s.val < (27#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    have hlt' : s.val < 27 := hlt
    obtain ⟨s1, hnext, hs1⟩ := range_next_lt s 27#usize hlt (by decide)
    obtain ⟨a, ha_eq, ha_spec⟩ := trace24_base_column_array_refines noised hwf s hlt'
    obtain ⟨br1, hupd1, hbr1_val⟩ := array_update_set br s a hlt
    have hidx1 : Array.index_usize br1 s = Result.ok a := by
      rw [array_index_get br1 s hlt]
      congr 1; simp only [hbr1_val, List.getElem_set_self]
    obtain ⟨a2, ha2_eq, ha2_spec⟩ := variant_coefficients_s2_refines M31.Insts.CoreMarkerCopy a
    obtain ⟨bc1, hupd2, hbc1_val⟩ := array_update_set bc s a2 hlt
    have hprev1 : ∀ c : ℕ, (hc : c < s1.val) → ∀ r : Fin 1024,
        (br1.val[c]'(by rw [br1.property]; change c < 27; omega)).val[r.val]'(by rw [len_1024]; exact r.isLt) =
          traceCell noised c r.val ∧
        (bc1.val[c]'(by rw [bc1.property]; change c < 27; omega)).val[r.val]'(by rw [len_1024]; exact r.isLt) =
          traceCell noised c (Payment.swapDigits r).val := by
      intro c hc r
      have hbr_c : br1.val[c]'(by rw [br1.property]; change c < 27; omega) =
          (br.val.set s.val a)[c]'(by rw [List.length_set, br.property]; change c < 27; omega) := by
        simp [hbr1_val]
      have hbc_c : bc1.val[c]'(by rw [bc1.property]; change c < 27; omega) =
          (bc.val.set s.val a2)[c]'(by rw [List.length_set, bc.property]; change c < 27; omega) := by
        simp [hbc1_val]
      rw [hbr_c, hbc_c]
      by_cases hceq : c = s.val
      · subst hceq; rw [List.getElem_set_self, List.getElem_set_self]
        exact ⟨ha_spec r.val r.isLt, (ha2_spec r).trans (ha_spec _ (Payment.swapDigits r).isLt)⟩
      · rw [List.getElem_set_ne (Ne.symm hceq), List.getElem_set_ne (Ne.symm hceq)]; exact hprev c (by omega) r
    obtain ⟨br', bc', hloop, hspec'⟩ := ih s1 (by omega) br1 bc1 hprev1 (by omega)
    have hbody : f5w24_prover.prove_f5w24_attempt_loop.body noised { start := s, «end» := 27#usize } br bc =
        Result.ok (ControlFlow.cont ({ start := s1, «end» := 27#usize }, br1, bc1)) := by
      unfold f5w24_prover.prove_f5w24_attempt_loop.body
      rw [hnext, bind_ok]
      change (do
        let a' ← Trace24.base_column_array noised s
        let br' ← Array.update br s a'
        let a1 ← Array.index_usize br' s
        let a2' ← transport.Variant.coefficients M31.Insts.CoreMarkerCopy transport.Variant.S2 a1
        let bc' ← Array.update bc s a2'
        Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize), br', bc'))) = _
      rw [ha_eq, rbind_ok, hupd1, rbind_ok, hidx1, rbind_ok, ha2_eq, rbind_ok, hupd2, rbind_ok]
    refine ⟨br', bc', ?_, hspec'⟩
    unfold f5w24_prover.prove_f5w24_attempt_loop at hloop ⊢; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop

/-! ### Part 4: `derive_balanced_d` refinement -/

/-- Exact 24-byte domain separator `"UNPROVED:V2:F5W24:MASK-D"` inside `derive_balanced_d`. -/
def maskDDomain : Slice U8 :=
  Array.to_slice (Array.make 24#usize [
    85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
    50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 77#u8, 65#u8,
    83#u8, 75#u8, 45#u8, 68#u8])

/-- The first spare inactive row `fix` found by `derive_balanced_d_loop` exists (`j = 832` maps
via `Payment.swapDigits` to inactive row `13`, with `selected 832 = false`). -/
theorem derive_balanced_d_loop_finds_inactive (hrc : RangeContainsUsizeSpec) :
    ∃ fix : Usize,
      f5w24_prover.derive_balanced_d_loop { start := 0#usize, «end» := 1024#usize } ACTIVE_ROW_MASKS_24 =
        Result.ok (some fix) ∧
      fix.val < 1024 ∧
      isActiveMask24 fix.val = false := by
  have haux : ∀ (s : Usize), s.val ≤ 832 →
      ∃ fix : Usize,
        f5w24_prover.derive_balanced_d_loop { start := s, «end» := 1024#usize } ACTIVE_ROW_MASKS_24 =
          Result.ok (some fix) ∧
        fix.val < 1024 ∧
        isActiveMask24 fix.val = false := by
    intro s hs
    generalize hrem : 833 - s.val = rem
    induction rem generalizing s with
    | zero => omega
    | succ rem ih =>
      have hlt : s.val < (1024#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
      have hlt' : s.val < 1024 := hlt
      obtain ⟨s1, hnext, hs1⟩ := range_next_lt s 1024#usize hlt (by decide)
      have hsel_eval : ∃ b : Bool, f5w24_rank.selected s = Result.ok b ∧
          (s.val = 832 → b = false) := by
        unfold f5w24_rank.selected
        rw [hrc, bind_ok]
        have hrem16 : s % 16#usize = Result.ok (UScalar.ofNatCore (s.val % 16) (usize_lt_pow _ (by omega))) := by
          unfold HMod.hMod instHModUScalarResult UScalar.rem
          dsimp only
          have hne : ((16#usize).val != 0) = true := by decide
          rw [ite_eq_left hne, Result.ok.injEq]
          apply UScalar.val_eq_imp
          exact @BitVec.toNat_umod _ s.bv (16#usize).bv
        by_cases h1 : 64 ≤ s.val ∧ s.val < 320
        · simp only [show (64#usize).val = 64 from rfl, show (320#usize).val = 320 from rfl, h1, hrem16, bind_ok]
          exact ⟨decide (UScalar.ofNatCore (s.val % 16) (usize_lt_pow _ (by omega)) < 14#usize), rfl, fun h832 => by omega⟩
        · simp only [show (64#usize).val = 64 from rfl, show (320#usize).val = 320 from rfl, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hlt960 : ¬ (s >= 960#usize) := by change ¬ (s.val ≥ 960); omega
          rw [ite_eq_right hlt960]
          exact ⟨false, rfl, fun _ => rfl⟩
      obtain ⟨bsel, hsel_eq, hsel_832⟩ := hsel_eval
      cases hsel_val : bsel with
      | true =>
        have hne832 : s.val ≠ 832 := fun h => by rw [hsel_832 h] at hsel_val; cases hsel_val
        obtain ⟨fix, hloop, hlt_f, hin_f⟩ := ih s1 (by omega) (by omega)
        have hbody : f5w24_prover.derive_balanced_d_loop.body ACTIVE_ROW_MASKS_24 { start := s, «end» := 1024#usize } =
            Result.ok (ControlFlow.cont { start := s1, «end» := 1024#usize }) := by
          unfold f5w24_prover.derive_balanced_d_loop.body
          rw [hnext, bind_ok]
          change (do
            let b ← f5w24_rank.selected s
            if b = true then Result.ok (ControlFlow.cont ({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize))
            else do
              let r ← transport.Variant.row transport.Variant.S2 s
              let i ← lift (Usize.wrapping_shr r 4#u32)
              let i1 ← Array.index_usize ACTIVE_ROW_MASKS_24 i
              let i2 ← lift (r &&& 15#usize)
              let i3 ← lift (UScalar.cast .U32 i2)
              let i4 ← lift (U16.wrapping_shl 1#u16 i3)
              let i5 ← lift (i1 &&& i4)
              if i5 = 0#u16 then Result.ok (ControlFlow.done (some r))
              else Result.ok (ControlFlow.cont ({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize))) = _
          rw [hsel_eq, hsel_val, rbind_ok, ite_eq_left rfl]
        refine ⟨fix, ?_, hlt_f, hin_f⟩
        unfold f5w24_prover.derive_balanced_d_loop at hloop ⊢; rw [loop]; rw [hbody, bind_ok]; exact hloop
      | false =>
        let r_u : Usize := UScalar.ofNatCore (tauRowNat s.val)
          (usize_lt_pow (tauRowNat s.val) (by have := tauRowNat_lt s.val hlt'; omega))
        have hr_eq : transport.Variant.row transport.Variant.S2 s = Result.ok r_u :=
          variant_row_s2_step s hlt'
        have hr_lt : r_u.val < 1024 := tauRowNat_lt s.val hlt'
        obtain ⟨_, hidx_m, _, hbit_zero⟩ := mask_bit_eval r_u hr_lt
        cases hact : isActiveMask24 r_u.val with
        | false =>
          have hbz := hbit_zero.mpr hact
          have hbody : f5w24_prover.derive_balanced_d_loop.body ACTIVE_ROW_MASKS_24 { start := s, «end» := 1024#usize } =
              Result.ok (ControlFlow.done (some r_u)) := by
            unfold f5w24_prover.derive_balanced_d_loop.body
            rw [hnext, bind_ok]
            change (do
              let b ← f5w24_rank.selected s
              if b = true then Result.ok (ControlFlow.cont ({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize))
              else do
                let r ← transport.Variant.row transport.Variant.S2 s
                let i ← lift (Usize.wrapping_shr r 4#u32)
                let i1 ← Array.index_usize ACTIVE_ROW_MASKS_24 i
                let i2 ← lift (r &&& 15#usize)
                let i3 ← lift (UScalar.cast .U32 i2)
                let i4 ← lift (U16.wrapping_shl 1#u16 i3)
                let i5 ← lift (i1 &&& i4)
                if i5 = 0#u16 then Result.ok (ControlFlow.done (some r))
                else Result.ok (ControlFlow.cont ({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize))) = _
            rw [hsel_eq, hsel_val, rbind_ok, ite_eq_right (by decide), hr_eq, rbind_ok,
              rbind_lift, hidx_m, rbind_ok, rbind_lift, rbind_lift, rbind_lift, rbind_lift, ite_eq_left hbz]
          refine ⟨r_u, ?_, hr_lt, hact⟩
          unfold f5w24_prover.derive_balanced_d_loop; rw [loop]; rw [hbody, bind_ok]
        | true =>
          have hne832 : s.val ≠ 832 := by
            intro h832
            have hr13 : r_u.val = 13 := by change tauRowNat s.val = 13; rw [h832]; decide
            rw [hr13, isActiveMask24_13] at hact; cases hact
          have hbnz : ¬ ((ACTIVE_ROW_MASKS_24.val[r_u.val / 16]'(by rw [len_64_masks]; omega) &&&
              U16.wrapping_shl 1#u16 (UScalar.cast .U32 (r_u &&& 15#usize))) = 0#u16) := by
            intro h; have := hbit_zero.mp h; rw [hact] at this; cases this
          obtain ⟨fix, hloop, hlt_f, hin_f⟩ := ih s1 (by omega) (by omega)
          have hbody : f5w24_prover.derive_balanced_d_loop.body ACTIVE_ROW_MASKS_24 { start := s, «end» := 1024#usize } =
              Result.ok (ControlFlow.cont { start := s1, «end» := 1024#usize }) := by
            unfold f5w24_prover.derive_balanced_d_loop.body
            rw [hnext, bind_ok]
            change (do
              let b ← f5w24_rank.selected s
              if b = true then Result.ok (ControlFlow.cont ({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize))
              else do
                let r ← transport.Variant.row transport.Variant.S2 s
                let i ← lift (Usize.wrapping_shr r 4#u32)
                let i1 ← Array.index_usize ACTIVE_ROW_MASKS_24 i
                let i2 ← lift (r &&& 15#usize)
                let i3 ← lift (UScalar.cast .U32 i2)
                let i4 ← lift (U16.wrapping_shl 1#u16 i3)
                let i5 ← lift (i1 &&& i4)
                if i5 = 0#u16 then Result.ok (ControlFlow.done (some r))
                else Result.ok (ControlFlow.cont ({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize))) = _
            rw [hsel_eq, hsel_val, rbind_ok, ite_eq_right (by decide), hr_eq, rbind_ok,
              rbind_lift, hidx_m, rbind_ok, rbind_lift, rbind_lift, rbind_lift, rbind_lift, ite_eq_right hbnz]
          refine ⟨fix, ?_, hlt_f, hin_f⟩
          unfold f5w24_prover.derive_balanced_d_loop at hloop ⊢; rw [loop]; rw [hbody, bind_ok]; exact hloop
  exact haux 0#usize (by decide)

/-- **Balanced mask-column `D` refinement (`derive_balanced_d`)**:
1. If any row `j < 1024` has `colRowDraw = none`, returns `Err verifier.Error.Semantic`.
2. If all 1,024 rows succeed, returns `Ok d` with canonical `Quintic` entries and inactive sum `0`. -/
theorem derive_balanced_d_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (hlt : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (nonce : Block) (ctx_bytes : Slice U8) :
    let col_seed := O (fColSeedKey maskDDomain nonce ctx_bytes)
    ∃ r : core.result.Result (Array Quintic 1024#usize) verifier.Error,
      f5w24_prover.derive_balanced_d inst hash nonce ctx_bytes ACTIVE_ROW_MASKS_24 = Result.ok r ∧
      ((∀ j : Fin 1024, (colRowDraw O col_seed j).isSome) →
        ∃ d, r = core.result.Result.Ok d ∧
          (∀ k : ℕ, (hk : k < 1024) → CanonF (d.val[k]'(by rw [len_1024]; exact hk))) ∧
          (∑ k ∈ (Finset.range 1024).filter (fun k => !isActiveMask24 k),
            if hk : k < 1024 then absF (d.val[k]'(by rw [len_1024]; exact hk)) else 0) = 0) ∧
      ((∃ j : Fin 1024, colRowDraw O col_seed j = none) →
        r = core.result.Result.Err verifier.Error.Semantic) := by
  intro col_seed
  obtain ⟨rc, hrc_eq, hc_ok, hc_none⟩ :=
    derive_f5_column_semantic_iff_failedSeed inst hash O hO hlt maskDDomain nonce ctx_bytes
  cases hrc_val : rc with
  | Err e =>
    refine ⟨core.result.Result.Err e, ?_, ?_, ?_⟩
    · unfold f5w24_prover.derive_balanced_d
      simp only [bind_lift]
      change (do let r ← f5w24_prover.derive_f5_column inst hash maskDDomain nonce ctx_bytes; _) = _
      rw [hrc_eq, hrc_val, rbind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, rbind_ok]
    · intro hall; obtain ⟨_, hok, _⟩ := hc_ok hall; rw [hrc_val] at hok; cases hok
    · intro hne; obtain ⟨heq, _⟩ := hc_none hne; rw [hrc_val] at heq; exact heq
  | Ok val =>
    by_cases hall : ∀ j : Fin 1024, (colRowDraw O col_seed j).isSome
    · obtain ⟨val', hval_eq, hval_spec⟩ := hc_ok hall
      rw [hrc_val, core.result.Result.Ok.injEq] at hval_eq; subst hval_eq
      have hvc : ∀ r : ℕ, (hr : r < 1024) → CanonF (val.val[r]'(by rw [len_1024]; exact hr)) := by
        intro r hr
        obtain ⟨q, hq_get, hc, _⟩ := hval_spec ⟨r, hr⟩
        rw [List.getElem?_eq_getElem (by rw [len_1024]; exact hr), Option.some.injEq] at hq_get
        rwa [hq_get]
      obtain ⟨fix, hfix_loop, hfix_lt, hfix_inact⟩ := derive_balanced_d_loop_finds_inactive hrc
      obtain ⟨sumq, hsum_eq, hsum_c, hsum_v⟩ := inactive_sum_f_refines val hvc
      have hidx_f : Array.index_usize val fix =
          Result.ok (val.val[fix.val]'(by rw [len_1024]; exact hfix_lt)) :=
        array_index_get val fix hfix_lt
      obtain ⟨q1, hsub_eq, hq1_c, hq1_v⟩ := f_sub
        (val.val[fix.val]'(by rw [len_1024]; exact hfix_lt)) sumq (hvc _ hfix_lt) hsum_c
      obtain ⟨d1, hupd, hd1_val⟩ := array_update_set val fix q1 hfix_lt
      refine ⟨core.result.Result.Ok d1, ?_, ?_, ?_⟩
      · unfold f5w24_prover.derive_balanced_d
        simp only [bind_lift]
        have hrc_eq' : f5w24_prover.derive_f5_column inst hash maskDDomain nonce ctx_bytes =
            Result.ok (core.result.Result.Ok val) := by rw [hrc_eq, hrc_val]
        have hstep1 : f5w24_prover.derive_f5_column inst hash
            (Array.to_slice (Array.make 24#usize [
              85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
              50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 77#u8, 65#u8,
              83#u8, 75#u8, 45#u8, 68#u8])) nonce ctx_bytes =
            Result.ok (core.result.Result.Ok val) := hrc_eq'
        rw [hstep1, bind_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hfix_loop]
        have hexp : core.option.Option.expect (some fix) (toStr "inactive spare row for D") = Result.ok fix := rfl
        rw [hexp, bind_ok, hsum_eq, bind_ok, hidx_f, bind_ok, hsub_eq, bind_ok, hupd, bind_ok]
      · intro _
        refine ⟨d1, rfl, ?_, ?_⟩
        · intro k hk
          have hset : d1.val[k]'(by rw [len_1024]; exact hk) =
              (val.val.set fix.val q1)[k]'(by rw [List.length_set, len_1024]; exact hk) := by
            simp [hd1_val]
          rw [hset]; by_cases hkeq : k = fix.val
          · subst hkeq; rw [List.getElem_set_self]; exact hq1_c
          · rw [List.getElem_set_ne (Ne.symm hkeq)]; exact hvc k hk
        · have hmem : fix.val ∈ (Finset.range 1024).filter (fun k => !isActiveMask24 k) := by
            rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hfix_lt, by simp [hfix_inact]⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          have hsum_er : ∑ k ∈ ((Finset.range 1024).filter (fun k => !isActiveMask24 k)).erase fix.val,
              (if hk : k < 1024 then absF (d1.val[k]'(by rw [len_1024]; exact hk)) else 0) =
            ∑ k ∈ ((Finset.range 1024).filter (fun k => !isActiveMask24 k)).erase fix.val,
              (if hk : k < 1024 then absF (val.val[k]'(by rw [len_1024]; exact hk)) else 0) := by
            apply Finset.sum_congr rfl; intro k hk
            have hne := (Finset.mem_erase.mp hk).1
            by_cases hlt_k : k < 1024
            · rw [dite_eq_left hlt_k, dite_eq_left hlt_k]
              have hset : d1.val[k]'(by rw [len_1024]; exact hlt_k) =
                  (val.val.set fix.val q1)[k]'(by rw [List.length_set, len_1024]; exact hlt_k) := by
                simp [hd1_val]
              rw [hset, List.getElem_set_ne (Ne.symm hne)]
            · rw [dite_eq_right hlt_k, dite_eq_right hlt_k]
          rw [hsum_er, dite_eq_left hfix_lt]
          have hset_self : d1.val[fix.val]'(by rw [len_1024]; exact hfix_lt) = q1 := by
            simp [hd1_val, List.getElem_set_self]
          rw [hset_self, hq1_v, hsum_v, ← Finset.add_sum_erase _ _ hmem, dite_eq_left hfix_lt]
          ring
      · intro hne; obtain ⟨heq, _⟩ := hc_none hne; rw [hrc_val] at heq; cases heq
    · exfalso
      have hex : ∃ j : Fin 1024, colRowDraw O col_seed j = none := by
        by_contra hno; apply hall; intro j
        cases hj : colRowDraw O col_seed j
        · exact absurd ⟨j, hj⟩ hno
        · rfl
      obtain ⟨heq, _⟩ := hc_none hex; rw [hrc_val] at heq; cases heq

/-! ### Part 5: Full prefix of `prove_f5w24_attempt` through `commit_c1_f5` → `commit_helpers` -/

def fixtureMaskNonceDom : Slice U8 :=
  Array.to_slice (Array.make 36#usize [
    85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
    50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 102#u8,
    105#u8, 120#u8, 116#u8, 117#u8, 114#u8, 101#u8, 45#u8, 109#u8, 97#u8,
    115#u8, 107#u8, 45#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8])

def privateAttemptDom : Slice U8 :=
  Array.to_slice (Array.make 33#usize [
    85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
    50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 80#u8, 82#u8,
    73#u8, 86#u8, 65#u8, 84#u8, 69#u8, 45#u8, 65#u8, 84#u8, 84#u8, 69#u8,
    77#u8, 80#u8, 84#u8])

def fixtureFieldEntropyDom : Slice U8 :=
  Array.to_slice (Array.make 39#usize [
    85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
    50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 102#u8,
    105#u8, 120#u8, 116#u8, 117#u8, 114#u8, 101#u8, 45#u8, 102#u8,
    105#u8, 101#u8, 108#u8, 100#u8, 45#u8, 101#u8, 110#u8, 116#u8,
    114#u8, 111#u8, 112#u8, 121#u8])

def fixtureLeafSeedDom : Slice U8 :=
  Array.to_slice (Array.make 35#usize [
    85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
    50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 102#u8,
    105#u8, 120#u8, 116#u8, 117#u8, 114#u8, 101#u8, 45#u8, 108#u8,
    101#u8, 97#u8, 102#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8])

def h1PadDom : Slice U8 :=
  Array.to_slice (Array.make 22#usize [
    85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8,
    58#u8, 86#u8, 50#u8, 58#u8, 70#u8, 53#u8, 72#u8, 58#u8,
    72#u8, 49#u8, 45#u8, 80#u8, 65#u8, 68#u8])

def h2PadDom : Slice U8 :=
  Array.to_slice (Array.make 22#usize [
    85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8,
    58#u8, 86#u8, 50#u8, 58#u8, 70#u8, 53#u8, 72#u8, 58#u8,
    72#u8, 50#u8, 45#u8, 80#u8, 65#u8, 68#u8])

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

/-- **A5d part 2 + A4 in-body headline theorem (`prove_f5w24_attempt` prefix through `commit_c1_f5` → `commit_helpers`)**:
Directly against `f5w24_prover.prove_f5w24_attempt` (`AspisV2Prover/Funs.lean`, lines 39665–39932),
on any valid public statement, well-formed `trace` (`Trace24WF`), non-zero fixture secrets,
fresh per-attempt nonce store (`InMemoryStateOnlyMaskNonceStore::default()`, created, reserved once,
and immediately dropped), successful 2-block `TRACE-NOISE` tape `ms`, and successful `D`/`H1`/`H2`
column samplers:
1. `val2` (`tag 126`), `val3` (`tag 127`), `val7` (`tag 125`) equal `modelLeafSalt` (`Forest.domain`);
2. `noised` equals the full 8,250-cell + row-1023-balanced `apply_hiding_noise_24` output
   (`TraceNoiseFull.apply_hiding_noise_24_full_refines`);
3. `d_rows`, `h1_pad_rows`, `h2_pad_rows` are canonical and inactive-sum-zero, and `h1_pad_rows`,
   `h2_pad_rows` are **identically zero on every active row**;
4. `base_rows1`, `base_coeffs1`, `d_coeffs` equal `noised` and `d_rows` permuted by `Payment.swapDigits`;
5. `c1_salt_seed`, `c2_salt_seed`, `folded_salt_seed` equal the exact `Forest.leafDomain` digests;
6. `prove_f5w24_attempt` invokes `commit_c1_f5` and delegates directly to `commit_helpers` on these
   exact refined objects. -/
theorem prove_f5w24_attempt_refines_to_commit_helpers {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (hlt : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (hbt : FreshBTreeSetInsertSpec) (hz : ZeroizingSpec) (hbox : BoxArray27InitSpec)
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (pub_bytes : alloc.vec.Vec U8)
    (hpub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes «public» =
      Result.ok (core.result.Result.Ok pub_bytes))
    (trace : Trace24) (hwf : Trace24WF trace)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints) (seed : Block) :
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
    ∀ (mat : aspis_prover.state_only_hiding.StateOnlyMaskMaterial),
      (∃ pr : aspis_prover.state_only_entropy.PreReservedNonce,
        aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
          inst
          aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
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
      let c1_salt := O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte aspis_core.r0.merkle.C1_TAG])
      let c2_salt := O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte aspis_core.r0.merkle.C2_TAG])
      let fold_salt := O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte 114#u8])
      Trace24WF noised ∧
      (∀ c r : ℕ, c < 27 → r < 1023 →
        if isFreeCell r c = true then
          absM31 (traceCell noised c r) = ms[freeCellIndex c r]?.getD 0
        else traceCell noised c r = traceCell trace c r) ∧
      (∀ c : ℕ, c < 27 →
        (∑ r : Fin 1024,
          if V2.ZK3.Concrete.inactive (Payment.swapDigits r).val then absM31 (traceCell noised c r.val) else 0) = 0) ∧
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
      (∀ k : ℕ, (hk : k < 1024) → isActiveMask24 k = true →
        absF (h1_pad_rows.val[k]'(by rw [len_1024]; exact hk)) = 0 ∧
        absF (h2_pad_rows.val[k]'(by rw [len_1024]; exact hk)) = 0) ∧
      f5w24_prover.prove_f5w24_attempt inst «public» trace shared1024 shared256 hash seed =
        (do
          let r15 ← f5w24_prover.commit_c1_f5 inst hash true shared1024 base_coeffs1 d_coeffs c1_salt
          let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r15
          match cf8 with
          | core.ops.control_flow.ControlFlow.Continue val8 =>
            f5w24_prover.commit_helpers inst «public» hash true shared1024 shared256
              c1_salt c2_salt fold_salt val8 base_coeffs1 d_coeffs pub_bytes
              noised base_rows1 d_rows h1_pad_rows h2_pad_rows
          | core.ops.control_flow.ControlFlow.Break res_err =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((alloc.vec.Vec U8) × (Array Usize 4#usize))
              (core.convert.FromSame verifier.Error) res_err) ∧
      (∀ tree, f5w24_prover.commit_c1_f5 inst hash true shared1024 base_coeffs1 d_coeffs c1_salt =
          Result.ok (core.result.Result.Ok tree) →
        beforeHelpers inst «public» trace shared1024 shared256 hash seed =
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
  have hfix1 : f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed) pub_s fixtureMaskNonceDom =
      Result.ok mask_nonce := by
    rw [fixture_secret_refines inst hash O hO]; simp [mask_nonce, Array.val_to_slice]
  have hfix2 : f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed) pub_s fixtureFieldEntropyDom =
      Result.ok field_entropy := by
    rw [fixture_secret_refines inst hash O hO]; simp [field_entropy, Array.val_to_slice]
  have hfix3 : f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed) pub_s fixtureLeafSeedDom =
      Result.ok leaf_seed := by
    rw [fixture_secret_refines inst hash O hO]; simp [leaf_seed, Array.val_to_slice]
  have htag_s2 : transport.Variant.tag transport.Variant.S2 = Result.ok 2#u8 := by
    unfold transport.Variant.tag; rfl
  have hbind_dig : inst.digest hash (Array.to_slice (Array.make 4#usize
      [privateAttemptDom, pub_s, Array.to_slice (Array.make 1#usize [2#u8]), Array.to_slice enc])) =
      Result.ok binding := by
    rw [hO.1]; congr 1
    rw [key_four, Array.val_to_slice, Array.val_to_slice, Array.make_val, henc_bytes]
    have h2b : ProverRefine2.bytes [2#u8] = [2] := rfl
    rw [h2b]
  obtain ⟨wrap, store0, store1, reserved, hstore0, hres_ok, hmn, hpb, hctx_r, hls, hnew, hasref⟩ :=
    reserve_and_build_fresh_store_ok inst hash O hO hbt hz stmt_digest mask_nonce field_entropy
      leaf_seed binding mat hmat
  have hn1' : mask_nonce ≠ zeroBlk := hn1
  have hn2' : field_entropy ≠ zeroBlk := hn2
  have hn3' : leaf_seed ≠ zeroBlk := hn3
  have hdet : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
      mask_nonce field_entropy leaf_seed =
      Result.ok { mask_nonce, field_mask_entropy := wrap field_entropy, leaf_salt_seed := wrap leaf_seed } := by
    unfold aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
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
  obtain ⟨noised, hnoised_eq, hnoised_wf, hnoised_cells, _, hnoised_bal⟩ :=
    apply_hiding_noise_24_full_refines inst hash O hO noise_seed trace hwf ms cnt_end hseq
  have hkey_eq (dom : Slice U8) : fColSeedKey dom helper_seed (Array.to_slice enc) =
      bytes dom.val ++ bytes helper_seed.val ++ ctxBytes := by
    unfold fColSeedKey; rw [Array.val_to_slice, henc_bytes]
  obtain ⟨rd, hrd_eq, hrd_ok, _⟩ := derive_balanced_d_refines inst hash O hO hlt hrc helper_seed (Array.to_slice enc)
  rw [hkey_eq maskDDomain] at hrd_ok
  obtain ⟨d_rows, hrd_val, hd_c, _⟩ := hrd_ok hd_ok
  rw [hrd_val] at hrd_eq
  obtain ⟨rh1, hrh1_eq, hrh1_ok, _⟩ := derive_balanced_h_padding_refines inst hash O hO hlt h1PadDom helper_seed (Array.to_slice enc)
  rw [hkey_eq h1PadDom] at hrh1_ok
  obtain ⟨h1_pad_rows, hrh1_val, hh1_c, hh1_z, _⟩ := hrh1_ok hh1_ok
  rw [hrh1_val] at hrh1_eq
  obtain ⟨rh2, hrh2_eq, hrh2_ok, _⟩ := derive_balanced_h_padding_refines inst hash O hO hlt h2PadDom helper_seed (Array.to_slice enc)
  rw [hkey_eq h2PadDom] at hrh2_ok
  obtain ⟨h2_pad_rows, hrh2_val, hh2_c, hh2_z, _⟩ := hrh2_ok hh2_ok
  rw [hrh2_val] at hrh2_eq
  obtain ⟨v0, hv0_eq, hv0_len⟩ := vec_from_elem_27_ok (Array.repeat 1024#usize M31.ZERO)
  obtain ⟨s21, br0, hs21, htf21, _⟩ := hbox v0 hv0_len
  obtain ⟨base_rows1, base_coeffs1, hloop_eq, hloop_spec⟩ :=
    prove_f5w24_attempt_loop_refines noised hnoised_wf 0#usize (by decide) br0 br0 (fun _ hc => by change _ < 0 at hc; omega)
  obtain ⟨d_coeffs, hd_coeffs_eq, hd_coeffs_spec⟩ :=
    variant_coefficients_s2_refines Quintic.Insts.CoreMarkerCopy d_rows
  have hc1_s := derive_salt_seed_refines inst hash O hO salt_root (Array.to_slice enc) aspis_core.r0.merkle.C1_TAG
  have hc2_s := derive_salt_seed_refines inst hash O hO salt_root (Array.to_slice enc) aspis_core.r0.merkle.C2_TAG
  have hfl_s := derive_salt_seed_refines inst hash O hO salt_root (Array.to_slice enc) 114#u8
  rw [Array.val_to_slice, henc_bytes] at hc1_s hc2_s hfl_s
  refine ⟨noised, base_rows1, base_coeffs1, d_rows, d_coeffs, h1_pad_rows, h2_pad_rows,
    hnoised_wf, hnoised_cells, hnoised_bal, hloop_spec, hd_coeffs_spec,
    fun k hk => ⟨hd_c k hk, hh1_c k hk, hh2_c k hk⟩,
    fun k hk ha => ⟨hh1_z k hk ha, hh2_z k hk ha⟩, ?_⟩
  have hstmt' : inst.digest hash (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref pub_bytes])) =
      Result.ok stmt_digest := hstmt_dig
  have hfix1' : f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
      (alloc.vec.Vec.deref pub_bytes) fixtureMaskNonceDom = Result.ok mask_nonce := hfix1
  have hfix2' : f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
      (alloc.vec.Vec.deref pub_bytes) fixtureFieldEntropyDom = Result.ok field_entropy := hfix2
  have hfix3' : f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash (Array.to_slice seed)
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
  case' left => unfold f5w24_prover.prove_f5w24_attempt
  case' right =>
    intro tree htree
    unfold beforeHelpers
  -- Reduce both prefixes with the same helper equations.
  all_goals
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

/-! ### Part 6: `commit_helpers` prefix — `absorb_sample`, `empty_rows`, and wiring `rustActOf` -/

/-- **A1/A5d `absorb_sample` unreachability and refinement**: on every valid transcript row `row ≤ 27`
with matching payload length (`expectedRowShape row = some (tag, sz)`),
`commit_helpers.absorb_sample` NEVER returns `Err verifier.Error.Semantic`, returns a canonical
`Quintic` matching `ordinary_sample_f`, and extends `buf` by `5 + sz` bytes. -/
theorem absorb_sample_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (row : U8) (hr : row.val ≤ 27) (payload : Slice U8)
    (tag : U8) (sz : ℕ) (hshape : expectedRowShape row.val = some (tag, sz))
    (hlen : payload.val.length = sz)
    (st : Block) (buf : alloc.vec.Vec U8) (hbuf : buf.val.length + (5 + sz) ≤ 100000) :
    ∃ (q : Quintic) (st1 : Block) (buf1 : alloc.vec.Vec U8),
      f5w24_prover.commit_helpers.absorb_sample inst hash row payload st buf =
        Result.ok (core.result.Result.Ok q, st1, buf1) ∧
      CanonF q ∧
      buf1.val.length = buf.val.length + (5 + sz) := by
  obtain ⟨enc, henc, henc_len⟩ := encode_record_f5_ok row hr payload tag sz hshape hlen
  let s2 := alloc.vec.Vec.deref enc
  have hs2_len : s2.val.length = 5 + sz := by
    simp [s2, alloc.vec.Vec.deref, Slice.val, Slice.from, listN_fromList_toList, henc_len]
  have hmax := usize_max_ge 100000 (by decide)
  have hle : buf.length + s2.length ≤ Usize.max := by
    change buf.val.length + s2.val.length ≤ Usize.max; omega
  have hext : ∃ buf1 : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf s2 = Result.ok buf1 ∧
      buf1.val.length = buf.val.length + (5 + sz) := by
    unfold alloc.vec.Vec.extend_from_slice
    rw [dite_eq_left hle]
    have hcl : List.clone core.clone.CloneU8.clone s2.val = Result.ok ⟨s2.val, rfl⟩ := by
      unfold List.clone; induction s2.val with
      | nil => rfl
      | cons x xs ih =>
        unfold List.mapM_with_length; rw [ih, rbind_ok]; dsimp only
        rw [show liftFun1 core.clone.impls.CloneU8.clone x = Result.ok x from rfl, rbind_ok]; rfl
    refine ⟨alloc.vec.Vec.from (buf.val ++ s2.val) (by simp only [List.length_append]; exact hle), ?_, ?_⟩
    · rw [hcl, rbind_ok]
    · simp only [alloc.vec.Vec.from_val, List.length_append, hs2_len]
  obtain ⟨buf1, hbuf1, hbuf1_len⟩ := hext
  let absorbed := O (keyBytes (Array.to_slice (Array.make 3#usize
    [Array.to_slice st, Array.to_slice (Array.make 2#usize [0#u8, U8.wrapping_add 160#u8 row]), s2])))
  let blk := O (keyBytes (Array.to_slice (Array.make 2#usize
    [Array.to_slice absorbed, Array.to_slice (Array.make 1#usize [1#u8])])))
  let st1 := O (keyBytes (Array.to_slice (Array.make 2#usize
    [Array.to_slice absorbed, Array.to_slice (Array.make 1#usize [2#u8])])))
  obtain ⟨q, hq_eq, hq_c, _⟩ := ordinary_sample_f_mod blk
  refine ⟨q, st1, buf1, ?_, hq_c, hbuf1_len⟩
  unfold f5w24_prover.commit_helpers.absorb_sample
  rw [henc, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_lift, hO.1]
  rw [hbuf1, bind_ok, hq_eq, bind_ok]

/-- **A1 `commit_helpers.empty_rows` unreachability**: the 11-row loop (rows `5..15`) inside
`commit_helpers.empty_rows` NEVER returns `Err verifier.Error.Semantic` (discharging line 39032). -/
theorem empty_rows_ok {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (st : Block) (buf : alloc.vec.Vec U8) (hbuf : buf.val.length ≤ 50000)
    (wide : Array Quintic 17#usize) :
    ∃ (st1 : Block) (buf1 : alloc.vec.Vec U8) (wide1 : Array Quintic 17#usize),
      f5w24_prover.commit_helpers.empty_rows inst hash st buf wide =
        Result.ok (core.result.Result.Ok (), st1, buf1, wide1) ∧
      buf1.val.length = buf.val.length + 55 := by
  have hloop : ∀ (k : ℕ) (r : U8) (_ : 5 ≤ r.val) (_ : r.val + k = 16)
      (st0 : Block) (buf0 : alloc.vec.Vec U8) (_ : buf0.val.length + 5 * k ≤ 90000)
      (wide0 : Array Quintic 17#usize),
      ∃ (st1 : Block) (buf1 : alloc.vec.Vec U8) (wide1 : Array Quintic 17#usize),
        f5w24_prover.commit_helpers.empty_rows_loop inst hash st0 buf0 wide0 r =
          Result.ok (st1, buf1, wide1, 16#u8) ∧
        buf1.val.length = buf0.val.length + 5 * k := by
    intro k; induction k with
    | zero =>
      intro r hr5 hsum st0 buf0 _ wide0
      have hr16 : r = 16#u8 := UScalar.val_eq_imp _ _ (by change r.val = 16; omega)
      subst hr16
      refine ⟨st0, buf0, wide0, ?_, by simp⟩
      unfold f5w24_prover.commit_helpers.empty_rows_loop; rw [loop]; dsimp only
      unfold f5w24_prover.commit_helpers.empty_rows_loop.body; simp
    | succ k ih =>
      intro r hr5 hsum st0 buf0 hb0 wide0
      have hr_lt : r < 16#u8 := by change r.val < 16; omega
      have hshape : expectedRowShape r.val = some (0#u8, 0) := by
        unfold expectedRowShape
        rw [ite_eq_right (by omega : ¬ r.val ≤ 3),
            ite_eq_right (by omega : ¬ r.val = 4),
            ite_eq_left (by omega : r.val ≤ 15)]
      have hemp_len : (Array.to_slice (Std.Array.empty U8)).val.length = 0 := rfl
      obtain ⟨q, st', buf', habs, _, hblen⟩ := absorb_sample_refines inst hash O hO r (by omega)
        (Array.to_slice (Std.Array.empty U8)) 0#u8 0 hshape hemp_len st0 buf0 (by omega)
      let i_u8 := U8.wrapping_sub r 5#u8
      have hi_u8 : i_u8.val = r.val - 5 := by
        show (U8.wrapping_sub r 5#u8).val = _; rw [U8.wrapping_sub_val_eq, UScalar.size_def]
        have h1 : r.val + (256 - 5) = (r.val - 5) + 256 := by omega
        change (r.val + (256 - 5)) % 256 = _; rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      let i1 := UScalar.cast .Usize i_u8
      have hi1_val : i1.val = r.val - 5 := by
        have hpow := usize_lt_pow 256 (by decide)
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hi_u8]; omega), hi_u8]
      have hlen17 : i1.val < (17#usize).val := by change i1.val < 17; omega
      obtain ⟨wide', hupd, _⟩ := array_update_set wide0 i1 q hlen17
      let r1 := U8.wrapping_add r 1#u8
      have hr1_val : r1.val = r.val + 1 := by
        show (U8.wrapping_add r 1#u8).val = _; rw [U8.wrapping_add_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (by change r.val + 1 < 256; omega)
      obtain ⟨st1, buf1, wide1, hrest, hrest_len⟩ := ih r1 (by omega) (by omega) st' buf' (by omega) wide'
      have hbody : f5w24_prover.commit_helpers.empty_rows_loop.body inst hash st0 buf0 wide0 r =
          Result.ok (ControlFlow.cont (st', buf', wide', r1)) := by
        unfold f5w24_prover.commit_helpers.empty_rows_loop.body
        rw [ite_eq_left hr_lt, bind_lift, habs, bind_ok]
        change (do
          let i ← lift (U8.wrapping_sub r 5#u8)
          let i1' ← lift (UScalar.cast .Usize i)
          let wide1' ← Array.update wide0 i1' q
          let r1' ← lift (U8.wrapping_add r 1#u8)
          Result.ok (ControlFlow.cont (st', buf', wide1', r1'))) = _
        rw [rbind_lift, rbind_lift, hupd, rbind_ok, rbind_lift]
      refine ⟨st1, buf1, wide1, ?_, by omega⟩
      unfold f5w24_prover.commit_helpers.empty_rows_loop at hrest ⊢; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨st1, buf1, wide1, hres, hlen⟩ := hloop 11 5#u8 (by decide) (by decide) st buf (by omega) wide
  refine ⟨st1, buf1, wide1, ?_, hlen⟩
  unfold f5w24_prover.commit_helpers.empty_rows
  rw [hres, bind_ok]; simp

/-- **End-to-end `rustActOf` + `add_padding` wiring inside `commit_helpers`**:
For any `noised` trace refining `Payment.base (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realTrace t x 0)`,
canonical challenges `(lam1, chi1, lam2, chi2)` (including denominator poles!), and canonical
helper-padding arrays `h1_pad`, `h2_pad` that vanish on all active rows
(`isActiveMask24 r = true → absF pad[r] = 0`, as proved by `derive_balanced_h_padding_refines`),
the exact two-call sequence in `commit_helpers` (`build_copy_helper_f5w24` followed by `add_padding`)
produces `h1_rows` and `h2_rows` whose 426 active entries equal `rustActOf` **identically**. -/
theorem commit_helpers_padded_helpers_eq_rustActOf
    (s : Payment.Statement) (t : IOP.Witness M) (x : V2.ZK3.V M 8246)
    (noised_state : Array (alloc.vec.Vec M31) 24#usize)
    (htr : TraceStateRefines noised_state (Payment.base (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realTrace t x 0)))
    (append_index : U64) (happ : s.appendIndex = append_index.val)
    (lam1 chi1 lam2 chi2 : Quintic)
    (hlam1 : CanonF lam1) (hchi1 : CanonF chi1) (hlam2 : CanonF lam2) (hchi2 : CanonF chi2)
    (h1_pad h2_pad : Array Quintic 1024#usize)
    (hh1_c : ∀ r : ℕ, (hr : r < 1024) → CanonF (h1_pad.val[r]'(by rw [len_1024]; exact hr)))
    (hh2_c : ∀ r : ℕ, (hr : r < 1024) → CanonF (h2_pad.val[r]'(by rw [len_1024]; exact hr)))
    (hh1_z : ∀ r : ℕ, (hr : r < 1024) → isActiveMask24 r = true →
      absF (h1_pad.val[r]'(by rw [len_1024]; exact hr)) = 0)
    (hh2_z : ∀ r : ℕ, (hr : r < 1024) → isActiveMask24 r = true →
      absF (h2_pad.val[r]'(by rw [len_1024]; exact hr)) = 0) :
    ∃ h1_act h2_act h1_rows h2_rows : Array Quintic 1024#usize,
      build_copy_helper_f5w24 noised_state append_index (rustVariantOf s) lam1 chi1 = Result.ok h1_act ∧
      f5w24_prover.add_padding h1_act h1_pad = Result.ok h1_rows ∧
      build_copy_helper_f5w24 noised_state append_index (rustVariantOf s) lam2 chi2 = Result.ok h2_act ∧
      f5w24_prover.add_padding h2_act h2_pad = Result.ok h2_rows ∧
      (∀ k : Fin 426,
        let z : IOP.Challenges F := ((absF lam1, absF chi1), (absF lam2, absF chi2))
        if h : k.val < 213 then
          let r := Payment.Pin3.readRow (rustActiveRow ⟨k.val, h⟩)
          absF (h1_rows.val[r]'(by rw [len_1024]; exact (Payment.number _).isLt)) =
            rustActOf s t x z k
        else
          let r := Payment.Pin3.readRow (rustActiveRow ⟨k.val - 213, by omega⟩)
          absF (h2_rows.val[r]'(by rw [len_1024]; exact (Payment.number _).isLt)) =
            rustActOf s t x z k) := by
  have hact_mask : ∀ j : Fin 213, isActiveMask24 (Payment.Pin3.readRow (rustActiveRow j)) = true := by
    unfold isActiveMask24 ACTIVE_ROW_MASKS_24; decide +kernel
  obtain ⟨h1_act, h2_act, eh1, eh2, hc_act, hrust⟩ :=
    build_copy_helper_f5w24_computes_rustActOf s t x noised_state htr append_index happ
      lam1 chi1 lam2 chi2 hlam1 hchi1 hlam2 hchi2
  obtain ⟨h1_rows, ep1, sp1⟩ := add_padding_refines h1_act h1_pad (fun r hr => (hc_act r hr).1) hh1_c
  obtain ⟨h2_rows, ep2, sp2⟩ := add_padding_refines h2_act h2_pad (fun r hr => (hc_act r hr).2) hh2_c
  refine ⟨h1_act, h2_act, h1_rows, h2_rows, eh1, ep1, eh2, ep2, fun k => ?_⟩
  have hk_spec := hrust k
  dsimp only at hk_spec ⊢
  split_ifs with hk
  · have hr : Payment.Pin3.readRow (rustActiveRow ⟨k.val, hk⟩) < 1024 := (Payment.number _).isLt
    rw [(sp1 _ hr).2, hh1_z _ hr (hact_mask ⟨k.val, hk⟩), add_zero]
    simpa [hk] using hk_spec
  · have hr : Payment.Pin3.readRow (rustActiveRow ⟨k.val - 213, by omega⟩) < 1024 := (Payment.number _).isLt
    rw [(sp2 _ hr).2, hh2_z _ hr (hact_mask ⟨k.val - 213, by omega⟩), add_zero]
    simpa [hk] using hk_spec

#print axioms deterministic_spend_fixture_ok
#print axioms reserve_and_build_fresh_store_ok
#print axioms derive_pool_v1_leaf_salt_refines
#print axioms inactive_sum_f_refines
#print axioms derive_balanced_h_padding_refines
#print axioms variant_row_s2_refines
#print axioms variant_coefficients_s2_refines
#print axioms trace24_clone_refines
#print axioms trace24_base_column_array_refines
#print axioms prove_f5w24_attempt_loop_refines
#print axioms derive_balanced_d_loop_finds_inactive
#print axioms derive_balanced_d_refines
#print axioms prove_f5w24_attempt_refines_to_commit_helpers
#print axioms absorb_sample_refines
#print axioms empty_rows_ok
#print axioms commit_helpers_padded_helpers_eq_rustActOf

end
end V2.ProverRefine3
