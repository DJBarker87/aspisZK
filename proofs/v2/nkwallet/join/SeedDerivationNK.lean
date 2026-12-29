import nkwallet.join.ProverBaseNK

namespace V2.ProverRefine2.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 V2.Sound
open V2.Sound.RO V2.Sound.RO.Exchange V2.ZK.Hybrid.Lazy.Forest
open V2.ZK.Hybrid.Lazy.Forest.Derivation
noncomputable section

/-! ## Seed, context, binding, and leaf-salt derivation refinement

Connects the Aeneas-translated prover seed hierarchy directly to `P7/Seeds.lean` (`Forest.context`,
`Forest.master`, `Forest.seed`) and `P8/Derivation.lean` (`Derivation.fixture`, `bindDomain`,
`descriptor`), plus `speed_kernels.sha256_fast.salt_into` under `SingleOracle`.
-/

/-- The 16 pinned fingerprint bytes of `StateOnlyHidingContext.pool_v1_pair_forest_v1`. -/
def pinnedFingerprintsBytes : Bytes :=
  le64 aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1.val ++
  le64 aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1.val

/-- Pinned 16-byte fingerprint vector as `Fin 16 → UInt8` for `Forest.Inputs`. -/
def pinnedFingerprints : Fin 16 → UInt8 :=
  fun i => pinnedFingerprintsBytes[i.val]?.getD 0

theorem pinnedFingerprints_list : List.ofFn pinnedFingerprints = pinnedFingerprintsBytes := by
  have hlen : pinnedFingerprintsBytes.length = 16 := by
    unfold pinnedFingerprintsBytes le64 le32; rfl
  apply List.ext_getElem
  · rw [List.length_ofFn, hlen]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    simp [pinnedFingerprints, List.getElem?_eq_getElem h2]

/-- Headline refinement for `StateOnlyHidingContext.pool_v1_pair_forest_v1` + `encode`:
produces the exact 81-byte `Forest.context` (`P7/Seeds.lean`). -/
theorem context_encode_refines (stmt_digest mask_nonce : Block) :
    let ctx : aspis_core.state_only_hiding.StateOnlyHidingContext :=
      { statement_digest := stmt_digest
        mask_nonce := mask_nonce
        mask_layout_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
        layout_factor_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 }
    ∃ enc,
      aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1
        stmt_digest mask_nonce = Result.ok ctx ∧
      aspis_core.state_only_hiding.StateOnlyHidingContext.encode ctx = Result.ok enc ∧
      bytes enc.val = [1] ++ octets (value stmt_digest) ++
        (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints) := by
  dsimp only
  let ctx : aspis_core.state_only_hiding.StateOnlyHidingContext :=
    { statement_digest := stmt_digest
      mask_nonce := mask_nonce
      mask_layout_fingerprint :=
        aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
      layout_factor_fingerprint :=
        aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 }
  have hp : aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1
      stmt_digest mask_nonce = Result.ok ctx := rfl
  obtain ⟨e1, he1, hv1⟩ := set_byte (Array.repeat 81#usize 0#u8) 0#usize
    aspis_core.state_only_hiding.STATE_ONLY_HIDING_CONTEXT_VERSION (by decide)
  obtain ⟨a1, b1, hi1, hc1, hr1⟩ := range_copy e1 1#usize 33#usize stmt_digest
    (by decide) (by decide) (by decide)
  let e2 := b1 (Array.to_slice stmt_digest)
  obtain ⟨a2, b2, hi2, hc2, hr2⟩ := range_copy e2 33#usize 65#usize mask_nonce
    (by decide) (by decide) (by decide)
  let e3 := b2 (Array.to_slice mask_nonce)
  let fp1 := core.num.U64.to_le_bytes ctx.mask_layout_fingerprint
  obtain ⟨a3, b3, hi3, hc3, hr3⟩ := range_copy e3 65#usize 73#usize fp1
    (by decide) (by decide) (by decide)
  let e4 := b3 (Array.to_slice fp1)
  let fp2 := core.num.U64.to_le_bytes ctx.layout_factor_fingerprint
  obtain ⟨a4, b4, hi4, hc4, hr4⟩ := range_copy e4 73#usize 81#usize fp2
    (by decide) (by decide) (by decide)
  let enc := b4 (Array.to_slice fp2)
  refine ⟨enc, hp, ?_, ?_⟩
  · unfold aspis_core.state_only_hiding.StateOnlyHidingContext.encode
    dsimp only [ctx]
    dsimp only [e2, e3, e4, fp1, fp2, ctx] at hi2 hc2 hi3 hc3 hi4 hc4
    simp only [he1, hi1, hc1, hi2, hc2, hi3, hc3, hi4, hc4, Aeneas.Std.uncurry, bind_ok, bind_lift]
    rfl
  · have hlen1 : e1.val.length = 81 := e1.property
    have hsd : stmt_digest.val.length = 32 := stmt_digest.property
    have hmn : mask_nonce.val.length = 32 := mask_nonce.property
    have hfp1 : fp1.val.length = 8 := fp1.property
    have hfp2 : fp2.val.length = 8 := fp2.property
    have hv1_take : e1.val.take 1 = [1#u8] := by
      rw [hv1, Array.repeat_val]
      unfold aspis_core.state_only_hiding.STATE_ONLY_HIDING_CONTEXT_VERSION
      rfl
    have he2_val : e2.val = [1#u8] ++ stmt_digest.val ++ e1.val.drop 33 := by
      change (b1 (Array.to_slice stmt_digest)).val = _
      change (b1 (Array.to_slice stmt_digest)).val = e1.val.take 1 ++ stmt_digest.val ++ e1.val.drop 33 at hr1
      rw [hr1, hv1_take]
    have he3_val : e3.val = [1#u8] ++ stmt_digest.val ++ mask_nonce.val ++ e1.val.drop 65 := by
      change (b2 (Array.to_slice mask_nonce)).val = _
      change (b2 (Array.to_slice mask_nonce)).val = e2.val.take 33 ++ mask_nonce.val ++ e2.val.drop 65 at hr2
      rw [hr2, he2_val]
      have h33 : ([1#u8] ++ stmt_digest.val).length = 33 := by simp [hsd]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop, h33]
    have he4_val : e4.val = [1#u8] ++ stmt_digest.val ++ mask_nonce.val ++ fp1.val ++ e1.val.drop 73 := by
      change (b3 (Array.to_slice fp1)).val = _
      change (b3 (Array.to_slice fp1)).val = e3.val.take 65 ++ fp1.val ++ e3.val.drop 73 at hr3
      rw [hr3, he3_val]
      have h65 : ([1#u8] ++ stmt_digest.val ++ mask_nonce.val).length = 65 := by simp [hsd, hmn]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop, h65]
    have henc_val : enc.val = [1#u8] ++ stmt_digest.val ++ mask_nonce.val ++ fp1.val ++ fp2.val := by
      change (b4 (Array.to_slice fp2)).val = _
      change (b4 (Array.to_slice fp2)).val = e4.val.take 73 ++ fp2.val ++ e4.val.drop 81 at hr4
      rw [hr4, he4_val]
      have h73 : ([1#u8] ++ stmt_digest.val ++ mask_nonce.val ++ fp1.val).length = 73 := by
        simp [hsd, hmn, hfp1]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop, h73]
      rw [List.drop_eq_nil_of_le (show e1.val.length ≤ 81 by omega), List.append_nil]
    rw [henc_val, pinnedFingerprints_list]
    simp only [bytes_append, octets_value, pinnedFingerprintsBytes, List.append_assoc,
      u64_word_bytes, fp1, fp2, ctx]
    rfl

/-- Headline refinement for `prove_f5w24_attempt.fixture_secret`: matches `Derivation.fixture`
(`P8/Derivation.lean`) with `Variant.S2.tag = 2`. -/
theorem fixture_secret_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed public_bytes dom : Slice U8) :
    f5w24_prover.prove_f5w24_attempt.fixture_secret inst hash seed public_bytes dom =
      Result.ok (O (bytes dom.val ++ bytes seed.val ++ bytes public_bytes.val ++ [2])) := by
  have htag : transport.Variant.tag transport.Variant.S2 = Result.ok 2#u8 := by
    unfold transport.Variant.tag; rfl
  rw [f5w24_prover.prove_f5w24_attempt.fixture_secret, htag, bind_ok]
  simp only [bind_lift, hO.1, key_four, Array.val_to_slice, Array.make_val]
  rfl

/-- Domain-string equality: prover `POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN` equals
`Derivation.bindDomain` (`P8/Derivation.lean`). -/
theorem bindDomain_eq :
    bytes aspis_prover.state_only_entropy.POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN.val =
      Derivation.bindDomain := by
  unfold aspis_prover.state_only_entropy.POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN
    Derivation.bindDomain Derivation.text
  decide

/-- Descriptor equality: prover `POOL_V1_PRIVATE_WIRE_DESCRIPTOR` equals
`Derivation.descriptor` (`P8/Derivation.lean`). -/
theorem descriptor_eq :
    bytes aspis_prover.state_only_entropy.POOL_V1_PRIVATE_WIRE_DESCRIPTOR.val =
      Derivation.descriptor := by
  unfold aspis_prover.state_only_entropy.POOL_V1_PRIVATE_WIRE_DESCRIPTOR
    Derivation.descriptor Derivation.text
  decide

/-- Leaf-salt domain equality: prover `LEAF_SALT_DOMAIN` equals `V2.ZK.Hybrid.Lazy.Forest.domain` (`P7/Seeds.lean`). -/
theorem leafSaltDomain_eq :
    bytes aspis_prover.state_only_entropy.LEAF_SALT_DOMAIN.val =
      V2.ZK.Hybrid.Lazy.Forest.domain := by
  unfold aspis_prover.state_only_entropy.LEAF_SALT_DOMAIN
  have hdom : V2.ZK.Hybrid.Lazy.Forest.domain = "aspis:state-only:private-leaf-salt:v1".toUTF8.data.toList := rfl
  rw [hdom]
  decide

/-- Headline refinement for `pool_v1_private_attempt_binding_with_digest`: matches slot `(i, 5)`
of `Derivation.request` (`P8/Derivation.lean`) byte-for-byte. -/
theorem attempt_binding_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (precommit stmt_digest mask_nonce : Block) :
    let ctx : aspis_core.state_only_hiding.StateOnlyHidingContext :=
      { statement_digest := stmt_digest
        mask_nonce := mask_nonce
        mask_layout_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
        layout_factor_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 }
    let ctxBytes := [1] ++ octets (value stmt_digest) ++
      (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints)
    aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest
      inst hash precommit ctx =
      Result.ok (O (Derivation.bindDomain ++ octets (value precommit) ++
        (ctxBytes ++ Derivation.descriptor))) := by
  obtain ⟨enc, _, henc, hbytes⟩ := context_encode_refines stmt_digest mask_nonce
  dsimp only
  rw [aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest]
  simp only [bind_lift, henc, bind_ok, hO.1, key_four, Array.val_to_slice,
    bindDomain_eq, descriptor_eq, hbytes, octets_value, List.append_assoc]

/-- Headline refinement for `derive_salt_seed`: matches `V2.ZK.Hybrid.Lazy.Forest.leafDomain` (`P7/Seeds.lean`)
byte-for-byte for C1 (`0x71`), C2 (`0xf1`), and folded (`0x72`). -/
theorem derive_salt_seed_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (d : Block) (ctx_bytes : Slice U8) (treeTag : U8) :
    f5w24_prover.derive_salt_seed inst hash d ctx_bytes treeTag =
      Result.ok (O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value d) ++ bytes ctx_bytes.val ++ [byte treeTag])) := by
  have hdom : bytes (Array.make 28#usize [
      85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
      50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 76#u8, 69#u8,
      65#u8, 70#u8, 45#u8, 83#u8, 65#u8, 76#u8, 84#u8, 83#u8]).val = V2.ZK.Hybrid.Lazy.Forest.leafDomain := by
    unfold V2.ZK.Hybrid.Lazy.Forest.leafDomain; decide
  rw [f5w24_prover.derive_salt_seed]
  simp only [bind_lift, hO.1, key_four, Array.val_to_slice, hdom, octets_value]
  simp [bytes]

/-- Headline refinement for `salt_at`: hashes `octets (value seed) ++ le32 u.val`,
matching `P8/TreeInputs.saltInput`. -/
theorem salt_at_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (u : Usize) (hu : u.val < 2^32) :
    f5w24_prover.salt_at inst hash seed u =
      Result.ok (O (octets (value seed) ++ le32 u.val)) := by
  have hcast : (UScalar.cast .U32 u).val = u.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change u.val < 2^32; exact hu)
  rw [f5w24_prover.salt_at]
  simp only [bind_lift, hO.1, key_two, Array.val_to_slice, octets_value, word_bytes, hcast]

/-- Headline refinement for `speed_kernels.sha256_fast.salt_into`: under `FastOracle O`,
produces the exact same 32-byte salt `O (octets (value seed) ++ le32 u.val)` and preserves
the 32-byte seed prefix of `salt_buf`. -/
theorem salt_into_refines (O : Bytes → Block) (hF : FastOracle O)
    (salt_buf : Array U8 36#usize) (seed : Block) (u : U32)
    (hpref : salt_buf.val.take 32 = seed.val) :
    ∃ buf', speed_kernels.sha256_fast.salt_into salt_buf u =
      Result.ok (O (octets (value seed) ++ le32 u.val), buf') ∧
      buf'.val.take 32 = seed.val := by
  let ule := core.num.U32.to_le_bytes u
  obtain ⟨a, back, hi, hc, hr⟩ := range_copy salt_buf 32#usize 36#usize ule
    (by decide) (by decide) (by decide)
  let buf' := back (Array.to_slice ule)
  have hbuf_val : buf'.val = seed.val ++ ule.val := by
    have hdrop : salt_buf.val.drop 36 = [] := List.drop_eq_nil_of_le (by rw [salt_buf.property]; decide)
    change (back (Array.to_slice ule)).val = _
    change (back (Array.to_slice ule)).val = salt_buf.val.take 32 ++ ule.val ++ salt_buf.val.drop 36 at hr
    rw [hr, hpref, hdrop, List.append_nil]
  refine ⟨buf', ?_, ?_⟩
  · rw [speed_kernels.sha256_fast.salt_into]
    have hi' : core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) salt_buf
        { start := 32#usize, «end» := 36#usize } = Result.ok (a, back) := hi
    have hc' : core.slice.Slice.copy_from_slice core.marker.CopyU8 a
        (Array.to_slice (core.num.U32.to_le_bytes u)) =
        Result.ok (Array.to_slice (core.num.U32.to_le_bytes u)) := hc
    simp only [hi', hc', Aeneas.Std.uncurry, bind_ok, bind_lift]
    rw [hF, bind_ok]
    have hbytes : bytes (Array.to_slice buf').val = octets (value seed) ++ le32 u.val := by
      rw [Array.val_to_slice, hbuf_val, bytes_append, octets_value, word_bytes]
    change Result.ok (O (bytes (Array.to_slice buf').val), buf') = _
    rw [hbytes]
  · rw [hbuf_val, List.take_append_of_le_length (by rw [seed.property]; decide),
      List.take_of_length_le (by rw [seed.property]; decide)]

/-- Single-oracle salt equivalence (part of A5): under `SingleOracle O`, scalar `salt_at`
and fast `speed_kernels.sha256_fast.salt_into` produce identical salts for every leaf index. -/
theorem salt_at_eq_salt_into (O : Bytes → Block) (hS : SingleOracle O)
    (salt_buf : Array U8 36#usize) (seed : Block) (u : Usize) (hu : u.val < 2^32)
    (hpref : salt_buf.val.take 32 = seed.val) :
    ∃ d buf',
      f5w24_prover.salt_at f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () seed u = Result.ok d ∧
      speed_kernels.sha256_fast.salt_into salt_buf (UScalar.cast .U32 u) = Result.ok (d, buf') := by
  have h1 := salt_at_refines f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () O
    (host_digest_spec hS.host) seed u hu
  have hcast : (UScalar.cast .U32 u).val = u.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change u.val < 2^32; exact hu)
  obtain ⟨buf', h2, _⟩ := salt_into_refines O hS.fast salt_buf seed (UScalar.cast .U32 u) hpref
  rw [hcast] at h2
  exact ⟨O (octets (value seed) ++ le32 u.val), buf', h1, h2⟩

/-- Named external-crate premise for `zeroize::Zeroizing<[u8; 32]>::as_ref`: returns the
underlying 32-byte slice of `z`. Listed explicitly in `PROVER-REFINE.md` because `zeroize` is
an external crate outside Aeneas emission. -/
def ZeroizingAsRefSpec (z : zeroize.Zeroizing (Array U8 32#usize)) (seed : Block) : Prop :=
  zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
    (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
    (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
    z = Result.ok (Array.to_slice seed)

private theorem key_six (a b c d e f : Slice U8) :
    keyBytes (Array.to_slice (Array.make 6#usize [a, b, c, d, e, f])) =
      bytes a.val ++ bytes b.val ++ bytes c.val ++ bytes d.val ++ bytes e.val ++ bytes f.val := by
  simp only [keyBytes, Array.val_to_slice, Array.make_val, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]

private theorem monad_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

private theorem allM_u8_zip_self : ∀ l : List U8,
    List.allM (m := Result) (fun x : U8 × U8 => do
      let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x.1 x.2
      Result.ok (decide (¬b = true))) (l.zip l) = Result.ok true
  | [] => rfl
  | x :: xs => by
    rw [List.zip_cons_cons, List.allM_cons]
    have h1 : (do
        let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x x
        Result.ok (decide (¬b = true))) = Result.ok true := by
      simp [liftFun2, core.cmp.impls.PartialEqU8.ne]
    rw [h1, monad_bind_ok]
    simp only [↓reduceIte]
    exact allM_u8_zip_self xs

private theorem partialEqArray_u8_self {n : Usize} (a : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a = Result.ok true := by
  unfold core.array.equality.PartialEqArray.eq
  simp only [ite_true]
  exact allM_u8_zip_self a.val

private theorem validate_pool_v1_context_ok
    (self : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (stmt_digest mask_nonce : Block)
    (hctx : self.reserved_context =
      { statement_digest := stmt_digest
        mask_nonce := mask_nonce
        mask_layout_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
        layout_factor_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 })
    (hmn : self.mask_nonce = mask_nonce) :
    aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context
      self self.reserved_context = Result.ok (core.result.Result.Ok ()) := by
  unfold aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context
  have hne_ctx : core.cmp.PartialEq.ne.trait_default
      aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext
      self.reserved_context self.reserved_context = Result.ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext
      aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext.eq
    simp only [ite_true, partialEqArray_u8_self, bind_ok, monad_bind_ok]
    rfl
  have hne_mn : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      self.reserved_context.mask_nonce self.mask_nonce = Result.ok false := by
    rw [hctx, hmn]
    unfold core.array.equality.PartialEqArray.ne
    rw [partialEqArray_u8_self, monad_bind_ok]
    rfl
  have hfp_ne : aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1 ≠
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT := by
    unfold aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT
    decide
  rw [hne_ctx, hne_mn]
  simp only [hctx, hfp_ne, ↓reduceIte, bind_ok, Bool.false_eq_true, decide_true]

/-- Headline refinement for `ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest`:
for the pinned pair-forest context, computes the exact `Forest.domain` leaf-salt hash used for
base (`0x7e`), copy (`0x7f`), and quotient (`0x7d`) trees under `ZeroizingAsRefSpec`. -/
theorem derive_leaf_salt_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (self : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (stmt_digest mask_nonce leaf_seed : Block) (treeTag : U8) (leafIdx : U32)
    (hctx : self.reserved_context =
      { statement_digest := stmt_digest
        mask_nonce := mask_nonce
        mask_layout_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
        layout_factor_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 })
    (hmn : self.mask_nonce = mask_nonce)
    (hz : ZeroizingAsRefSpec self.leaf_salt_seed leaf_seed) :
    let ctxBytes := [1] ++ octets (value stmt_digest) ++
      (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints)
    let attemptBinding := O (Derivation.bindDomain ++ octets (value self.precommit_binding) ++
      (ctxBytes ++ Derivation.descriptor))
    aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
      inst self hash self.reserved_context treeTag leafIdx =
      Result.ok (core.result.Result.Ok (O (
        V2.ZK.Hybrid.Lazy.Forest.domain ++
        octets (value attemptBinding) ++
        octets (value mask_nonce) ++
        [byte treeTag] ++
        le32 leafIdx.val ++
        octets (value leaf_seed)))) := by
  dsimp only
  have hval := validate_pool_v1_context_ok self stmt_digest mask_nonce hctx hmn
  have hbind := attempt_binding_refines inst hash O hO self.precommit_binding stmt_digest mask_nonce
  rw [← hctx] at hbind
  unfold ZeroizingAsRefSpec at hz
  unfold aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
  rw [hval, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [hbind, bind_ok]
  simp only [bind_lift, hz, bind_ok, hO.1, key_six, Array.val_to_slice,
    leafSaltDomain_eq, hmn, octets_value, word_bytes, List.append_assoc]
  rfl

#print axioms context_encode_refines
#print axioms fixture_secret_refines
#print axioms bindDomain_eq
#print axioms descriptor_eq
#print axioms leafSaltDomain_eq
#print axioms attempt_binding_refines
#print axioms derive_salt_seed_refines
#print axioms salt_at_refines
#print axioms salt_into_refines
#print axioms salt_at_eq_salt_into
#print axioms derive_leaf_salt_refines

end
end V2.ProverRefine2.NK
