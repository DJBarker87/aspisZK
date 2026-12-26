import AttemptComposeRefine

namespace V2.ProverRefine5.End
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.Helper3
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_prover f5w24_format f5w24_verify r1_wire
open aspis_statement.pool_v1.f5w24_types
open aspis_statement.pool_v1.f5w24_trace
open aspis_prover.state_only_hiding
open aspis_prover.state_only_entropy
open V2.ZK3.Honest.Trial
open V2.ZK3.Concrete (Points)
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

/-- Even an existential choice of the digest instance requires the external
fast kernel to agree with SHA-256 on every slice. -/
theorem exists_singleOracle_iff :
    (∃ (H : Type) (inst : aspis_core.digest.Digest32 H) (hash : H) (O : Bytes → Block),
      V2.ProverRefine4.SingleOracle inst hash O) ↔ FastOracle sha256Real := by
  constructor
  · rintro ⟨_, _, _, _, h⟩
    rw [← h.isSha256]
    exact h.fast
  · intro h
    exact ⟨Unit, pureDigest32 sha256Real, (), sha256Real, pureDigest32_spec _, h, rfl⟩

/-- A single call on the empty slice already distinguishes the required
external function from a type-correct constant-zero implementation. -/
theorem fast_empty_ne_zero (h : FastOracle sha256Real) :
    speed_kernels.sha256_fast.sha256 (Array.to_slice (Array.repeat 0#usize 0#u8)) ≠
      Result.ok (Array.repeat 32#usize 0#u8) := by
  rw [h]
  intro e
  rw [Result.ok.injEq] at e
  exact sha256Real_empty_ne_zero e

#print axioms exists_singleOracle_iff
#print axioms fast_empty_ne_zero

/-- Conditional layout of one attempt. Payment validity supplies the public
encoding. The trace, sumcheck and verifier replay contracts refer to the
intermediates of this attempt. The model privacy result is separate. -/
theorem prove_f5w24_attempt_refines_wire_of_valid {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : SingleOracle inst hash O)
    -- External Rust stdlib specifications:
    (hlt : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (hbt : FreshBTreeSetInsertSpec) (hz : ZeroizingSpec) (hbox : BoxArray27InitSpec)
    (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec)
    (hclr : VecClearSpec) (hie : ResultIsErrSpec) (hsort : SliceSortUnstableU32Spec) (hdedup : VecDedupU32Spec)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    -- Public statement (valid under Option B3, no lane-9 nonzero checks):
    (pub : PairForestTerminalStatement24) (hv : PaymentPublic24Valid pub.payment)
    -- Mathematical statement, witness, and terminal constraint:
    (s : V2.Sound.IOP.Payment.Statement) (t : V2.Sound.IOP.Witness M) (x : V2.ZK3.V M 8246)
    (hvar : match pub.payment with
      | .PrivateTransfer _ => rustVariantOf s = aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
      | .Withdrawal _ => rustVariantOf s = aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal)
    (happ : s.appendIndex = pub.transition.live_snapshot.next_pair_index.val)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (hterm : TerminalF5W24Spec pub termFn)
    -- Input trace, precomputed shared lo-points, and per-attempt seed:
    (trace : Trace24) (hwf : Trace24WF trace)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hsh1024 : SharedLoPointsInv 1024 shared1024)
    (hsh256 : SharedLoPointsInv 256 shared256)
    (seed : Block)
    -- Derived per-attempt salts and masks:
    (stmt_digest mask_nonce leaf_seed field_entropy : Block)
    (hder : ∀ pub_bytes : alloc.vec.Vec U8,
      PairForestTerminalStatement24.encode_public_bytes pub =
        Result.ok (core.result.Result.Ok pub_bytes) →
      pub_bytes.val.length = 2037 →
      stmt_digest = O (bytes (alloc.vec.Vec.deref pub_bytes).val) ∧
      mask_nonce = O (bytes fixtureMaskNonceDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]) ∧
      leaf_seed = O (bytes fixtureLeafSeedDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]) ∧
      field_entropy = O (bytes fixtureFieldEntropyDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (ctxBytes : Bytes)
    (hctx : ctxBytes = [1] ++ octets (value stmt_digest) ++ (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints))
    (binding : Block)
    (hbind : ∀ pub_bytes : alloc.vec.Vec U8,
      PairForestTerminalStatement24.encode_public_bytes pub =
        Result.ok (core.result.Result.Ok pub_bytes) →
      binding = O (bytes privateAttemptDom.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2] ++ ctxBytes))
    (salt_root c1_salt c2_salt fold_salt : Block)
    (hsr : salt_root = modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 125#u8 0#u32)
    (hc1s : c1_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte aspis_core.r0.merkle.C1_TAG]))
    (hc2s : c2_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte aspis_core.r0.merkle.C2_TAG]))
    (hfs : fold_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte 114#u8]))
    (hn1 : mask_nonce ≠ zeroBlk)
    (hn3 : leaf_seed ≠ zeroBlk)
    (mat : StateOnlyMaskMaterial) (pr : PreReservedNonce)
    (hmat_run :
      build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
        inst
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        hash binding (attemptContext stmt_digest mask_nonce) field_entropy
        { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
        Result.ok (core.result.Result.Ok mat, pr))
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
    (htr_ref : ∀ u, beforeHelpers inst pub trace shared1024 shared256 hash seed =
        Result.ok (core.result.Result.Ok u) →
      TraceStateRefines u.noised.state
        (V2.Sound.IOP.Payment.base (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realTrace t x 0)))
    (hsum_zero : SumAt termFn (continueAt
      (beforeHelpers inst pub trace shared1024 shared256 hash seed)
      (sumInput inst hash pub shared1024 shared256)))
    (hrep : ReplayAt inst pub hash (continueAt
      (beforeHelpers inst pub trace shared1024 shared256 hash seed)
      (replayInput inst hash pub shared1024 shared256))) :
    ∃ (res : core.result.Result ((alloc.vec.Vec U8) × (Array Usize 4#usize)) verifier.Error),
      f5w24_prover.prove_f5w24_attempt inst pub trace shared1024 shared256 hash seed = Result.ok res ∧
      (res = core.result.Result.Err verifier.Error.Rejected ∨
       res = core.result.Result.Err verifier.Error.Transcript ∨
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
  obtain ⟨pub_bytes, hpub_eq, hpub_len⟩ := encode_public_bytes_ok pub hv
  obtain ⟨hstmt, hmn, hls, hfe⟩ := hder pub_bytes hpub_eq hpub_len
  exact prove_f5w24_attempt_refines_wire inst hash O hO hlt hrc hbt hz hbox htr htrunc hclr hie
    hsort hdedup hrev hrev8 pub hv s t x hvar happ termFn hterm trace hwf shared1024 shared256
    hsh1024 hsh256 seed pub_bytes hpub_eq hpub_len stmt_digest mask_nonce leaf_seed field_entropy
    hstmt hmn hls hfe ctxBytes hctx binding (hbind pub_bytes hpub_eq) salt_root c1_salt c2_salt fold_salt
    hsr hc1s hc2s hfs hn1 hn3 mat pr hmat_run ms cnt_end hseq hd_ok hh1_ok hh2_ok htr_ref hsum_zero hrep

#print axioms prove_f5w24_attempt_refines_wire_of_valid

end
end V2.ProverRefine5.End
