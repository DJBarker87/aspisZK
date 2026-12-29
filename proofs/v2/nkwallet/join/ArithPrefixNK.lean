import nkwallet.arith.AttemptProverNK
import nkwallet.arith.ArithModelBalanceNK
import nkwallet.arith.ArithNoiseNK
import nkwallet.arith.ProverCopyNK
import nkwallet.join.Normal12NK
import nkwallet.join.FieldOrderNK
import ArithPrefix

/-!
# V2-PIN-8 Prover Prefix (`beforeHelpersNK`) Agreement under `FieldOrderNK.layoutNK` (`ArithPrefixNK`)

Ports `arith10/ArithPrefix.lean` onto concrete `AspisV2ProverPin8` (`4c82b27d`) under
`V2.ProverRefine4.OraclePair inst hash (block ∘ H)`, `CheckpointsNK.beforeHelpersNK`,
`FieldOrderNK.layoutNK`, `ArithNoiseNK.apply_hiding_noise_matches_freeMap_nk`,
`ArithBalancedNK.isActiveMask24NK`, and `AttemptProverNK`.
-/

noncomputable section
namespace V2.NKWallet.Join.ArithPrefixNK

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded.Online Wire Wire.Joint V2.MultiRho3 V2.Coupling.R3.FieldOrder
open V2.Coupling.Fifteen.Arith
open V2.NKWallet.Arith V2.NKWallet.Arith.ProverLeaf
open V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.FieldOrderNK
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open aspis_core.state_only_hiding f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "e₀" => Cost2.v2EquivF_comp

private theorem state_only_trace_rows_pin7 :
    AspisV2Prover.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS =
      Result.ok 1024#usize := by
  unfold AspisV2Prover.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS
  change UScalar.shiftLeft_IScalar 1#usize 10#i32 = _
  have lt : (10#i32).toNat < UScalarTy.Usize.numBits := by
    change 10 < UScalarTy.Usize.numBits
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  rw [UScalar.shiftLeft_IScalar, ite_eq_left (by decide), UScalar.shiftLeft, ite_eq_left lt]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  change ((1#usize).bv <<< (10 : ℕ)).toNat = 1024
  rw [BitVec.toNat_shiftLeft]
  have hpow : 1024 < 2 ^ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> simp_all
  exact Nat.mod_eq_of_lt hpow

private theorem state_only_trace_rows_pin8 :
    AspisV2ProverPin8.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS =
      Result.ok 1024#usize := by
  rw [eq_aspis_statement_state_only_poseidon_STATE_ONLY_POSEIDON_TRACE_ROWS]
  exact state_only_trace_rows_pin7

private theorem eq_sample_mask_h1_padding_from {H_t : Type}
    (inst : aspis_core.digest.Digest32 H_t)
    (expander : aspis_prover.state_only_hiding.SeedExpander H_t)
    (values : alloc.vec.Vec aspis_core.field.QM31)
    (row : Std.Usize) (active : Array Bool 1024#usize) (dependent : Std.Usize) :
    AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from
      inst expander values row active dependent =
    AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_from
      inst expander values row active dependent := by
  suffices h : ∀ k (expander : aspis_prover.state_only_hiding.SeedExpander H_t)
      (values : alloc.vec.Vec aspis_core.field.QM31) (row : Std.Usize),
      1024 - row.val ≤ k →
      AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from
        inst expander values row active dependent =
      AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_from
        inst expander values row active dependent from
    h (1024 - row.val) expander values row le_rfl
  intro k
  induction k with
  | zero =>
    intro expander values row hk
    rw [AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from,
      AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_from,
      state_only_trace_rows_pin8, state_only_trace_rows_pin7, bind_ok, bind_ok]
    have hge : row ≥ 1024#usize := by scalar_tac
    simp only [hge, ↓reduceIte]
  | succ k ih =>
    intro expander values row hk
    rw [AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from,
      AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_from,
      state_only_trace_rows_pin8, state_only_trace_rows_pin7, bind_ok, bind_ok]
    by_cases hlt : row.val < 1024
    · have hge : ¬ (row ≥ 1024#usize) := by scalar_tac
      simp only [hge, ↓reduceIte]
      rw [eq_aspis_prover_state_only_hiding_sample_mask_h1_padding_row]
      congr 1; funext b; congr 1; congr 1; funext r exp1; congr 1; funext cf
      cases cf with
      | Continue val =>
        dsimp only
        congr 1; funext v1
        have hstep : (Std.Usize.wrapping_add row 1#usize).val = row.val + 1 := by
          have hpow : row.val + 1 < 2 ^ System.Platform.numBits := by
            cases System.Platform.numBits_eq <;> simp_all <;> omega
          rw [Usize.wrapping_add_val_eq, UScalar.size_def]
          exact Nat.mod_eq_of_lt hpow
        simp only [lift, bind_ok]
        exact ih exp1 v1 (Std.Usize.wrapping_add row 1#usize) (by omega)
      | Break residual => rfl
    · have hge : row ≥ 1024#usize := by scalar_tac
      simp only [hge, ↓reduceIte]

private theorem eq_sample_mask_h1_padding {H_t : Type} :
    @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding H_t =
    @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding H_t := by
  funext inst expander active dependent
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding
    AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding
  simp only [eq_aspis_statement_state_only_poseidon_STATE_ONLY_POSEIDON_TRACE_ROWS,
    eq_sample_mask_h1_padding_from,
    eq_aspis_prover_state_only_hiding_balance_qm31_copy_inactive]
  rfl

private theorem eq_build_mask_material_for_layout {H_t T1 : Type} :
    @AspisV2ProverPin8.aspis_prover.state_only_hiding.build_mask_material_for_layout H_t T1 =
    @AspisV2Prover.aspis_prover.state_only_hiding.build_mask_material_for_layout H_t T1 := by
  funext inst store hash binding ctx ent ns cells active
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.build_mask_material_for_layout
    AspisV2Prover.aspis_prover.state_only_hiding.build_mask_material_for_layout
  simp only [eq_aspis_prover_state_only_hiding_derive_state_only_mask_seed_from_entropy_ref,
    eq_aspis_prover_state_only_hiding_SeedExpander_new,
    eq_aspis_prover_state_only_hiding_first_inactive_row,
    eq_aspis_prover_state_only_hiding_sample_mask_cells,
    eq_aspis_prover_state_only_hiding_sample_mask_columns,
    eq_aspis_prover_state_only_hiding_sample_mask_g,
    eq_sample_mask_h1_padding]
  rfl

theorem eq_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref {H_t T1 : Type} :
    @AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref H_t T1 =
    @AspisV2Prover.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref H_t T1 := by
  funext inst store hash binding ctx ent ns
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
    AspisV2Prover.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
  simp only [eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1,
    eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1,
    eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cells_v1,
    eq_aspis_prover_state_only_hiding_pool_v1_pair_forest_copy_active_rows,
    eq_build_mask_material_for_layout]
  rfl

attribute [local irreducible] AspisV2ProverPin8.beforeHelpersNK
  AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt
  AspisV2ProverPin8.f5w24_prover.commit_helpers
  AspisV2ProverPin8.f5w24_prover.commit_c1_f5
  rustRunningSeq
  AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
  modelLeafSalt Wire.Joint.realTrace TraceStateRefines

theorem beforeHelpersNK_of_ok {H_t : Type}
    (inst : aspis_core.digest.Digest32 H_t) (hash : H_t)
    (H : MultiRho3.Hash) (hO : OraclePair inst hash (V2.Coupling.block ∘ H))
    (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (hless : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (hfresh : FreshBTreeSetInsertSpec) (hwrap : ZeroizingSpec)
    (hbox : BoxArray27InitSpec) (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (hgeom : LegacyGeometry)
    (pub : PairForestTerminalStatement24) (pub_bytes : alloc.vec.Vec U8)
    (hpub : pub.encode_public_bytes = Result.ok (.Ok pub_bytes))
    (hpub_bytes : ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val = List.ofFn p.bytes)
    (fp : p.fingerprints = pinnedFingerprints)
    (tr : Trace24) (hwf : Trace24WF tr)
    (lo hi : SharedLoPoints) (hlo : SharedLoPointsInv 1024 lo)
    (ok : (MultiRho3.permSeed layoutNK e₀ p (H (List.ofFn p.bytes)) H s).ok i = true) :
    let seed := V2.Coupling.block (MultiRho3.attemptSeed H s i)
    ∃ u : HelpersIn,
      AspisV2ProverPin8.beforeHelpersNK inst pub tr lo hi hash seed =
        Result.ok (.Ok u) ∧
      u.salt1 = rowBlk H p s i 7 ∧
      u.salt2 = rowBlk H p s i 8 ∧
      u.salt3 = rowBlk H p s i 9 ∧
      u.encoded = pub_bytes ∧
      Trace24WF u.noised ∧
      (∀ c r, rawRows u.noised c r =
        (Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr))) +
          V2.NKWallet.Mask.RealArithNK.freeMapNK
            (Wire.Joint.X ((permSeed layoutNK e₀ p (H (List.ofFn p.bytes)) H s).expansion i)))
          c (IOP.Payment.rowOrder r)) ∧
      (∀ c : ℕ, (hc : c < 27) → ∀ r : Fin 1024,
        (u.base.val[c]'(by rw [u.base.property]; exact hc)).val[r.val]'(by
          rw [(u.base.val[c]'(by rw [u.base.property]; exact hc)).property]; exact r.isLt) =
          traceCell u.noised c r.val ∧
        (u.coeffs.val[c]'(by rw [u.coeffs.property]; exact hc)).val[r.val]'(by
          rw [(u.coeffs.val[c]'(by rw [u.coeffs.property]; exact hc)).property]; exact r.isLt) =
          traceCell u.noised c (Payment.swapDigits r).val) ∧
      (∀ j : Fin 1024, u.dc.val[j.val]'(by rw [u.dc.property]; exact j.isLt) =
        u.d.val[(Payment.swapDigits j).val]'(by rw [u.d.property]; exact (Payment.swapDigits j).isLt)) ∧
      (∀ k : ℕ, (hk : k < 1024) →
        CanonF (u.d.val[k]'(by rw [u.d.property]; exact hk)) ∧
        CanonF (u.pad1.val[k]'(by rw [u.pad1.property]; exact hk)) ∧
        CanonF (u.pad2.val[k]'(by rw [u.pad2.property]; exact hk))) ∧
      (∀ k : ℕ, (hk : k < 1024) → isActiveMask24NK k = true →
        absF (u.pad1.val[k]'(by rw [u.pad1.property]; exact hk)) = 0 ∧
        absF (u.pad2.val[k]'(by rw [u.pad2.property]; exact hk)) = 0) ∧
      TreeCommitted (V2.Coupling.block ∘ H) (c1LeafDigest (V2.Coupling.block ∘ H) (rowBlk H p s i 7) (c1Col32 u.coeffs u.dc)) u.c1 ∧
      AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt inst pub tr lo hi hash seed =
        AspisV2ProverPin8.f5w24_prover.commit_helpers inst pub hash true lo hi
          u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2 := by
  intro seed
  have okL : (MultiRho3.permSeed layout e₀ p (H (List.ofFn p.bytes)) H s).ok i = true := by
    rwa [← permSeed_layoutNK_ok]
  obtain ⟨hd, hn, hl, he⟩ := derived_blks H p s i _ hpub_bytes
  have hb := binding_blk H p s i fp _ hpub_bytes
  obtain ⟨hn1, hn2, hn3⟩ := nonzero_blks H p s i okL
  have hmat8 :
      ∃ m, AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
        inst
        AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        hash (rowBlk H p s i 4) (attemptContext (stmtBlk H p) (rowBlk H p s i 1)) (rowBlk H p s i 2)
        { statement_digest := stmtBlk H p, mask_nonce := rowBlk H p s i 1, consumed := false } =
        Result.ok (core.result.Result.Ok m,
          { statement_digest := stmtBlk H p, mask_nonce := rowBlk H p s i 1, consumed := true }) := by
    rw [eq_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref]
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
    exact build_mask_material_generic inst hash (V2.Coupling.block ∘ H) hO.1
      (rowBlk H p s i 4) (stmtBlk H p) (rowBlk H p s i 1) (rowBlk H p s i 2)
      hn2 hgeom enc henc v (by simpa only [hseed_eq] using hv)
  obtain ⟨m, hmat8⟩ := hmat8
  obtain ⟨cnt, hseq⟩ := noise_sequence_of_ok H p s i okL
  obtain ⟨hd_ok, hh1_ok, hh2_ok⟩ := colRowDraw_isSome_of_ok H p s i fp okL
  have hnoise_salt : saltBlk H p s i 126#u8 = V2.Coupling.block (tagWord H p (H (List.ofFn p.bytes)) s (i, 0)) :=
    taggedSalt_eq H p s i fp 0
  have htrees := treeSalts_eq H p s i fp
  have hbase_step := V2.NKWallet.Arith.prove_f5w24_attempt_nk_refines_to_commit_helpers
    inst hash (V2.Coupling.block ∘ H) hO.1
    hless hrc hfresh hwrap hbox pub pub_bytes hpub tr hwf lo hi seed
  dsimp only at hbase_step
  simp only [Function.comp_apply] at hbase_step
  rw [← hd, ← hn, ← hl, ← he] at hbase_step
  have hctx_eq : ([1] ++ octets (value (stmtBlk H p)) ++
      (octets (value (rowBlk H p s i 1)) ++ List.ofFn pinnedFingerprints)) = ctxBytesOf H p s i := rfl
  rw [hctx_eq, ← hb] at hbase_step
  have hsalt126 : modelLeafSalt (V2.Coupling.block ∘ H) (rowBlk H p s i 4) (stmtBlk H p)
      (rowBlk H p s i 1) (rowBlk H p s i 3) 126#u8 0#u32 = saltBlk H p s i 126#u8 := rfl
  have hsalt127 : modelLeafSalt (V2.Coupling.block ∘ H) (rowBlk H p s i 4) (stmtBlk H p)
      (rowBlk H p s i 1) (rowBlk H p s i 3) 127#u8 0#u32 = saltBlk H p s i 127#u8 := rfl
  have hsalt125 : modelLeafSalt (V2.Coupling.block ∘ H) (rowBlk H p s i 4) (stmtBlk H p)
      (rowBlk H p s i 1) (rowBlk H p s i 3) 125#u8 0#u32 = saltBlk H p s i 125#u8 := rfl
  rw [hsalt126, hsalt127, hsalt125] at hbase_step
  obtain ⟨noised, base_rows1, base_coeffs1, d_rows, d_coeffs, h1_pad_rows, h2_pad_rows,
      hnoised_wf, hnoised_free, hnoised_bal, hbase_eq, hd_perm, hcan, hact_zero,
      hattempt_eq, hbefore_eq⟩ :=
    hbase_step hn1 hn2 hn3 m ⟨_, hmat8, rfl⟩ _ cnt (by rw [hnoise_salt]; exact hseq)
      hd_ok hh1_ok hh2_ok
  have hbase_c : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs1.val[c.val]'(by rw [base_coeffs1.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs1.val[c.val]'(by rw [base_coeffs1.property]; exact c.isLt)).property]; exact j.isLt)) := by
    intro c j
    rw [(hbase_eq c.val c.isLt j).2]
    exact hnoised_wf.2.2 c.val (Payment.swapDigits j).val c.isLt (Payment.swapDigits j).isLt
  have hd_c : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).property]; exact k.isLt)) := by
    intro j k
    have hcf : CanonF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)) := by
      rw [hd_perm j]
      exact (hcan (Payment.swapDigits j).val (Payment.swapDigits j).isLt).1
    unfold CanonF ProverRefine2.limb at hcf
    fin_cases k
    · simpa using hcf.1
    · simpa using hcf.2.1
    · simpa using hcf.2.2.1
    · simpa using hcf.2.2.2.1
    · simpa using hcf.2.2.2.2
  obtain ⟨c1_tree, hc1_run, hc1_comm⟩ := commit_c1_f5_refines inst hash (V2.Coupling.block ∘ H) hO
    htr htrunc hrev hrev8 lo hlo base_coeffs1 d_coeffs hbase_c hd_c (rowBlk H p s i 7)
  have hc1_run8 :
      AspisV2ProverPin8.f5w24_prover.commit_c1_f5 inst hash true lo base_coeffs1 d_coeffs (rowBlk H p s i 7) =
        Result.ok (core.result.Result.Ok c1_tree) := by
    rw [eq_f5w24_prover_commit_c1_f5]
    exact hc1_run
  dsimp only at htrees
  rw [← htrees.1, ← htrees.2.1, ← htrees.2.2] at hattempt_eq hbefore_eq
  refine ⟨⟨c1_tree, base_coeffs1, d_coeffs, pub_bytes, noised, base_rows1, d_rows,
      h1_pad_rows, h2_pad_rows, rowBlk H p s i 7, rowBlk H p s i 8, rowBlk H p s i 9⟩,
    hbefore_eq c1_tree hc1_run, rfl, rfl, rfl, rfl, hnoised_wf, ?_, hbase_eq, hd_perm, hcan, hact_zero, hc1_comm, ?_⟩
  · -- Match `rawRows noised` against `V2.NKWallet.Mask.RealArithNK.freeMapNK (X (layoutNK ...))`
    obtain ⟨u_live, hu_run, hu_wf, hu_eq⟩ := apply_hiding_noise_matches_freeMap_nk
      inst hash (V2.Coupling.block ∘ H) hO.1 (saltBlk H p s i 126#u8)
      (List.ofFn (noiseValues H p s i)) cnt (by rw [hnoise_salt]; exact hseq) tr hwf
    obtain ⟨u_ref, hru_run, _, hru_free, hru_bal⟩ :=
      apply_hiding_noise_24_full_refines_nk inst hash (V2.Coupling.block ∘ H) hO.1 (saltBlk H p s i 126#u8) tr hwf
        (List.ofFn (noiseValues H p s i)) cnt (by rw [hnoise_salt]; exact hseq)
    have heq_u : u_live = u_ref := Result.ok_injective (hu_run.symm.trans hru_run)
    subst u_ref
    have hvec : (fun j => (List.ofFn (noiseValues H p s i))[(rustToModelOrder.symm j).val]?.getD 0) =
        Wire.Joint.X ((permSeed layoutNK e₀ p (H (List.ofFn p.bytes)) H s).expansion i) := by
      have h1 : Wire.Joint.X ((permSeed layoutNK e₀ p (H (List.ofFn p.bytes)) H s).expansion i) =
          Wire.Joint.X ((permSeed layout e₀ p (H (List.ofFn p.bytes)) H s).expansion i) :=
        X_layoutNK_eq _
      rw [h1, noise_coordinate]
      funext j
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact (rustToModelOrder.symm j).isLt),
        List.getElem_ofFn]
      rfl
    intro c r
    have hlt1023 : ∀ r' : Fin 1023, rawRows noised c r'.castSucc = rawRows u_live c r'.castSucc := by
      intro r'
      have h1 := hnoised_free c.val r'.val c.isLt r'.isLt
      have h2 := hru_free c.val r'.val c.isLt r'.isLt
      by_cases hf : isFreeCell r'.val c.val = true
      · rw [ite_eq_left hf] at h1 h2
        exact h1.trans h2.symm
      · rw [ite_eq_right hf] at h1 h2
        simp only [rawRows, Fin.val_castSucc, h1, h2]
    have hnoised_eq_u : rawRows noised c r = rawRows u_live c r := by
      cases r using Fin.lastCases with
      | cast r' => exact hlt1023 r'
      | last =>
        have htot (t : Trace24)
            (hbal : (∑ j : Fin 1024, if inactivePhysNK j then rawRows t c j else 0) = 0) :
            rawRows t c (Fin.last 1023) =
              -(∑ j : Fin 1023, if inactivePhysNK j.castSucc then rawRows t c j.castSucc else 0) := by
          rw [Fin.sum_univ_castSucc, ite_eq_left inactivePhysNK_last] at hbal
          exact eq_neg_of_add_eq_zero_right hbal
        have hbal_noised : (∑ j : Fin 1024, if inactivePhysNK j then rawRows noised c j else 0) = 0 :=
          hnoised_bal c.val c.isLt
        rw [htot noised hbal_noised, htot u_live (hru_bal c.val c.isLt)]
        simp only [hlt1023]
    rw [hnoised_eq_u, hu_eq c r, hvec, arith_freeMapNK_eq_mask_freeMapNK]
  · rw [hattempt_eq, hc1_run, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

#print axioms beforeHelpersNK_of_ok
end V2.NKWallet.Join.ArithPrefixNK
