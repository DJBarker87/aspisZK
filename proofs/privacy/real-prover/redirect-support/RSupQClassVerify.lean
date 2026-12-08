import RSupQClassPack
import Fix32ObjCoreVerify

/-!
# RSupQClassVerify — Predicate-Indexed Query Classification for `one_tx::verify_unobserved` (`≤ 1,390`)

Family-free and `WrapAspis`-free (imports ONLY `RSupQClassPack`, `Fix32ObjCoreVerify`, and below;
ZERO `Fix32ObjCore`, ZERO `WrapAspis`, ZERO `FixQuick*`, `FixWrapTheorem`, `MsFinal*`, `R2LPAll*`,
`PvFinal*`, `MultiStart*`, `WireMulti*`).

Proves every per-function lemma of `Fix32ObjCoreVerify.lean` (`final_rounds_*`,
`final_sumcheck_checks`, `private_leaf_hash_with_digest`, `batch_leaf`, `merged_level_*`,
`verify_counting_merged_*`, `merged_tree_*`, `merged_merkle`, `verify_hooked`) through
`OracleBoundedInRes` with exact narrowest query classes, culminating in:
- `one_tx_verify_unobserved_oracleBoundedIn_uncond` (`≤ 1,390`, `PostQueryClass`),
- `one_tx_verify_unobserved_oracleBoundedInCount_O_zero` (`0` Class-O queries).
-/
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.Fix32Core

open Aeneas Aeneas.Std Result ProverAspis Classical
open HonestCall ManySpend.FiniteTree ManySpend.TraceFold
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.R2L PTOP.R2L.Asm

/-! ## 1. Local Arithmetic & Byte-Flattening Helpers -/

private theorem u8_cast_usize_lt_val_v (s : Usize) (hs : s.val < 256) :
    (UScalar.cast .U8 s).val = s.val := by
  have h1 : (UScalar.cast .U8 s).val = s.val % 256 := by
    change (BitVec.setWidth 8 s.bv).toNat = s.bv.toNat % 2 ^ 8
    exact BitVec.toNat_setWidth 8 s.bv
  rw [h1, Nat.mod_eq_of_lt hs]

private theorem u8_wrapping_add_val_v (a b : U8) (h : a.val + b.val < 256) :
    (Std.U8.wrapping_add a b).val = a.val + b.val := by
  have h1 : (Std.U8.wrapping_add a b).val = (a.val + b.val) % 256 :=
    BitVec.toNat_add a.bv b.bv
  rw [h1, Nat.mod_eq_of_lt h]

private theorem usize_wrapping_mul_64_val_v (platform : I1.PlatformWord64)
    (s : Usize) (hs : s.val < 6) :
    (Std.Usize.wrapping_mul 64#usize s).val = 64 * s.val := by
  have hnb : 32 ≤ UScalarTy.Usize.numBits := pv_usize_numBits platform
  have hpow : 1000 < 2 ^ UScalarTy.Usize.numBits := by
    have h32 : 1000 < 2 ^ 32 := by decide
    exact lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by decide) hnb)
  have h1 : (Std.Usize.wrapping_mul 64#usize s).val =
      ((64#usize).val * s.val) % 2 ^ UScalarTy.Usize.numBits :=
    BitVec.toNat_mul (64#usize).bv s.bv
  have h64 : (64#usize).val = 64 := by simp
  rw [h1, h64, Nat.mod_eq_of_lt (by omega)]

private theorem flatMap_parts_3_v (a b c : Slice U8) :
    (Array.to_slice (Array.make 3#usize [a, b, c])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) =
    a.val.map Asm.sourceByte ++ b.val.map Asm.sourceByte ++ c.val.map Asm.sourceByte := by
  simp [Array.to_slice, Array.make, List.append_assoc]

private theorem flatMap_parts_4_node (a b c d : Slice U8) :
    (Array.to_slice (Array.make 4#usize [a, b, c, d])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) =
    a.val.map Asm.sourceByte ++ b.val.map Asm.sourceByte ++
      c.val.map Asm.sourceByte ++ d.val.map Asm.sourceByte := by
  simp [Array.to_slice, Array.make, List.append_assoc]

private theorem slice_arr1_map_v (b : U8) :
    (Array.to_slice (Array.make 1#usize [b])).val.map Asm.sourceByte = [Asm.sourceByte b] := by
  simp [Array.to_slice, Array.make]

private theorem slice_arr2_map_v (a b : U8) :
    (Array.to_slice (Array.make 2#usize [a, b])).val.map Asm.sourceByte =
      [Asm.sourceByte a, Asm.sourceByte b] := by
  simp [Array.to_slice, Array.make]

private theorem array_to_slice_val_v {T : Type} {N : Usize} (a : Array T N) :
    (Array.to_slice a).val = a.val := by
  simp [Array.to_slice]

private theorem dom_leaf_sourceByte :
    Asm.sourceByte aspis_core.state_only_private_merkle.DOM_LEAF = 0x10 := by
  unfold aspis_core.state_only_private_merkle.DOM_LEAF
  decide

private theorem c1_tag_sourceByte :
    Asm.sourceByte aspis_core.r0.merkle.C1_TAG = ⟨0x71, by decide⟩ := by
  unfold aspis_core.r0.merkle.C1_TAG
  decide

private theorem c2_tag_sourceByte :
    Asm.sourceByte aspis_core.r0.merkle.C2_TAG = ⟨0xf1, by decide⟩ := by
  unfold aspis_core.r0.merkle.C2_TAG
  decide

private theorem folded_tag_sourceByte :
    Asm.sourceByte 114#u8 = ⟨0x72, by decide⟩ := by
  decide

private theorem binary_node_tag_sourceByte :
    Asm.sourceByte multiproof.BINARY_NODE_TAG = 0x12 := by
  unfold multiproof.BINARY_NODE_TAG
  decide

private theorem binary_node_sep_sourceByte :
    Asm.sourceByte multiproof.BINARY_NODE_SEP = 0xFF := by
  unfold multiproof.BINARY_NODE_SEP
  decide

/-! ## 2. `final_rounds_loop` (`≤ 3 * rem`), `final_rounds` (`≤ 18`), `final_sumcheck_checks` (`≤ 21`) -/

theorem final_rounds_loop_obi (platform : I1.PlatformWord64) (cert : Slice U8) :
    ∀ (rem : Nat) (s : Usize) (t : TrData)
      (current : aspis_core.field.wide_exact.WideExact)
      (r : Array aspis_core.field.QM31 6#usize),
      s.val + rem = 6 →
      OracleBoundedInRes (liftTrPair FinalRoundsOut)
        (fun H => verifier.candidate.one_tx.final_rounds_loop Asm.oracleDigest
          { start := s, «end» := 6#usize } (liftTr t H) cert current r) (3 * rem)
        isFinalSumcheckQuery := by
  intro rem
  induction rem with
  | zero =>
    intro s t current r hs
    refine obiRes_congr (fun H => ?_)
      (obiRes_mono_B (obiRes_ok_lift (liftTrPair FinalRoundsOut)
        (core.result.Result.Ok (current, r), t) _) (Nat.zero_le _))
    unfold verifier.candidate.one_tx.final_rounds_loop
    rw [loop_step_4, final_rounds_loop_body_none Asm.oracleDigest cert s (by omega), bind_ok]
    rfl
  | succ m ih =>
    intro s t current r hs
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 6#usize (by simp; omega) (by simp)
    refine obiRes_congr (fun H => ?_) (?_ : OracleBoundedInRes (liftTrPair FinalRoundsOut)
      (fun H => do
        let i ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i1 ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i2 ← Aeneas.Std.lift (Std.Usize.wrapping_add i1 64#usize)
        let bytes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) cert
          { start := i, «end» := i2 }
        let s0 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
          { «end» := 32#usize }
        let o1 ← aspis_core.field.wide_exact.WideExact.from_le_bytes s0
        match o1 with
        | none => ok (core.result.Result.Err verifier.Error.Parse, liftTr t H)
        | some v =>
          let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes
            { start := 32#usize }
          let o2 ← aspis_core.field.wide_exact.WideExact.from_le_bytes s1
          match o2 with
          | none => ok (core.result.Result.Err verifier.Error.Parse, liftTr t H)
          | some v1 =>
            let i3 ← Aeneas.Std.lift (UScalar.cast .U8 s)
            let i4 ← Aeneas.Std.lift (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND i3)
            let qt ← transcript.Transcript.scalar_k Asm.oracleDigest (liftTr t H) i4 bytes
            let r1 ← Array.update r s qt.1
            let we ← aspis_core.field.wide_exact.WideExact.sub current v
            let we1 ← aspis_core.field.wide_exact.WideExact.sub we v
            let c1 ← aspis_core.field.wide_exact.WideExact.sub we1 v1
            let q1 ← Array.index_usize r1 s
            let we2 ← aspis_core.field.wide_exact.WideExact.mul_qm31 v1 q1
            let we3 ← aspis_core.field.wide_exact.WideExact.add c1 we2
            let we4 ← aspis_core.field.wide_exact.WideExact.mul_qm31 we3 q1
            let current1 ← aspis_core.field.wide_exact.WideExact.add v we4
            verifier.candidate.one_tx.final_rounds_loop Asm.oracleDigest
              { start := s', «end» := 6#usize } qt.2 cert current1 r1) (3 * (m + 1))
      isFinalSumcheckQuery)
    · unfold verifier.candidate.one_tx.final_rounds_loop
      rw [loop_step_4, final_rounds_loop_body_some Asm.oracleDigest cert s s' hnext]
      simp only [std_bind_assoc]
      repeat (apply res_bind_congr_ok'; intro _ _)
      rename_i o1 _
      cases o1 with
      | none => rw [bind_ok]
      | some v =>
        simp only [std_bind_assoc]
        apply res_bind_congr_ok'; intro _ _
        apply res_bind_congr_ok'; intro o2 _
        cases o2 with
        | none => rw [bind_ok]
        | some v1 =>
          simp only [std_bind_assoc, bind_ok]
    · apply obiRes_bind_const_eq; intro i hi; have hi' := res_lift_eq_ok hi; subst hi'
      apply obiRes_bind_const_eq; intro i1 hi1; have hi1' := res_lift_eq_ok hi1; subst hi1'
      apply obiRes_bind_const_eq; intro i2 hi2; have hi2' := res_lift_eq_ok hi2; subst hi2'
      apply obiRes_bind_const_eq; intro bytes hbytes
      have hbytes_len : (bytes.val.map Asm.sourceByte).length = 64 := by
        rw [List.length_map, slice_index_range_len cert bytes _ _ hbytes]
        have hm := usize_wrapping_mul_64_val_v platform s (by omega)
        have ha : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 64#usize s) 64#usize).val =
            (Std.Usize.wrapping_mul 64#usize s).val + 64 :=
          pv_usize_wrapping_add_val platform _ 64#usize (by simp [hm]; omega)
        omega
      apply obiRes_bind_const; intro s0
      apply obiRes_bind_const; intro o1
      cases o1 with
      | none =>
        exact obiRes_mono_B
          (obiRes_ok_lift (liftTrPair FinalRoundsOut)
            (core.result.Result.Err verifier.Error.Parse, t) _) (Nat.zero_le _)
      | some v =>
        apply obiRes_bind_const; intro s1
        apply obiRes_bind_const; intro o2
        cases o2 with
        | none =>
          exact obiRes_mono_B
            (obiRes_ok_lift (liftTrPair FinalRoundsOut)
              (core.result.Result.Err verifier.Error.Parse, t) _) (Nat.zero_le _)
        | some v1 =>
          apply obiRes_bind_const_eq; intro i3 hi3; have hi3' := res_lift_eq_ok hi3; subst hi3'
          apply obiRes_bind_const_eq; intro i4 hi4; have hi4' := res_lift_eq_ok hi4; subst hi4'
          have hi4_range : 33 ≤ (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)).val ∧
              (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)).val ≤ 39 := by
            have hrr : verifier.candidate.one_tx.ROW_ROUND.val = 34 := by
              unfold verifier.candidate.one_tx.ROW_ROUND; decide
            have hc : (UScalar.cast .U8 s).val = s.val := u8_cast_usize_lt_val_v s (by omega)
            rw [u8_wrapping_add_val_v verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s) (by omega), hrr, hc]
            omega
          refine obiRes_bind_sub
            (obiRes_mono_P (transcript_scalar_k_obi t _ bytes) (fun q hq => by
              rcases hq with rfl | hsq | hadv
              · exact Or.inl ⟨toState t, _, bytes.val.map Asm.sourceByte, hi4_range, hbytes_len, rfl⟩
              · exact Or.inr (Or.inl hsq)
              · exact Or.inr (Or.inr hadv)))
            (by omega) fun p => ?_
          rcases p with ⟨q, t1⟩; dsimp only [liftTrPair]
          repeat (apply obiRes_bind_const; intro _)
          exact obiRes_mono_B (ih s' t1 _ _ (by omega)) (by omega)

theorem final_rounds_obi (platform : I1.PlatformWord64)
    (t : TrData) (cert : Slice U8) (start : aspis_core.field.wide_exact.WideExact) :
    OracleBoundedInRes (liftTrPair FinalRoundsOut)
      (fun H => verifier.candidate.one_tx.final_rounds Asm.oracleDigest (liftTr t H) cert start) 18
      isFinalSumcheckQuery := by
  unfold verifier.candidate.one_tx.final_rounds
  dsimp +zeta +zetaHave only
  exact obiRes_mono_B (final_rounds_loop_obi platform cert 6 0#usize t start _ (by simp)) (by decide)

theorem final_sumcheck_checks_obi (platform : I1.PlatformWord64)
    (p : verifier.Prepared) (final_message : Slice U8)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (geom : verifier.QueryGeometry) (cert : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    OracleBoundedInRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.final_sumcheck_checks Asm.oracleDigest
        p final_message claim rhs2 geom cert H hook) 21
      isFinalSumcheckQuery := by
  unfold verifier.candidate.one_tx.final_sumcheck_checks
  refine obiRes_bind_sub (transcript_resume_obi p.state isFinalSumcheckQuery) (by decide) fun t => ?_
  apply obiRes_bind_const; intro cb
  apply obiRes_bind_const_eq; intro s hs; have hs' := res_lift_eq_ok hs; subst hs'
  have hrc : 33 ≤ verifier.candidate.one_tx.ROW_CLAIMS.val ∧
      verifier.candidate.one_tx.ROW_CLAIMS.val ≤ 39 := by
    unfold verifier.candidate.one_tx.ROW_CLAIMS; decide
  have hslen : ((Array.to_slice cb).val.map Asm.sourceByte).length = 64 := by
    simp [array_to_slice_val_v, cb.property]
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_scalar_k_obi t verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice cb))
      (fun q hq => by
        rcases hq with rfl | hsq | hadv
        · exact Or.inl ⟨toState t, verifier.candidate.one_tx.ROW_CLAIMS.val,
            (Array.to_slice cb).val.map Asm.sourceByte, hrc, hslen, rfl⟩
        · exact Or.inr (Or.inl hsq)
        · exact Or.inr (Or.inr hadv)))
    (by decide) fun p1 => ?_
  rcases p1 with ⟨lambda, t1⟩; dsimp only [liftTrPair]
  apply obiRes_bind_const; intro _
  apply obiRes_bind_const; intro we1
  refine obiRes_bind_sub (final_rounds_obi platform t1 cert we1) (by decide) fun p2 => ?_
  rcases p2 with ⟨r, t2⟩; dsimp only [liftTrPair]
  apply obiRes_bind_const; intro cf
  cases cf with
  | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
  | Continue _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)

/-! ## 3. `private_leaf_hash_with_digest` (`≤ 1`, Class L) and `batch_leaf` (`≤ 1`, Class L) -/

/-- Exact 1-query class of `private_leaf_hash_with_digest` (`state_only_private_merkle.rs:46`):
`qSaltedLeafAddress (sourceByte tree_tag) (value.val.map sourceByte) (toState salt)`. -/
theorem private_leaf_hash_with_digest_obi
    (tree_tag : U8) (value : Slice U8) (salt : Array U8 32#usize) :
    OracleBoundedInRes (idLift (Array U8 32#usize))
      (fun H => aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
        Asm.oracleDigest H tree_tag value salt) 1
      (fun q => q = qSaltedLeafAddress (Asm.sourceByte tree_tag)
        (value.val.map Asm.sourceByte) (toState salt)) := by
  unfold aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
  apply obiRes_bind_const_eq; intro s hs; have hs' := res_lift_eq_ok hs
  apply obiRes_bind_const_eq; intro s1 hs1; have hs1' := res_lift_eq_ok hs1
  apply obiRes_bind_const_eq; intro s2 hs2; have hs2' := res_lift_eq_ok hs2
  have hflat : s2.val.flatMap (fun part => part.val.map Asm.sourceByte) =
      qSaltedLeafAddress (Asm.sourceByte tree_tag) (value.val.map Asm.sourceByte) (toState salt) := by
    rw [hs2', flatMap_parts_3_v, hs', slice_arr2_map_v, dom_leaf_sourceByte,
      hs1', array_to_slice_val_v, array32_map_sourceByte_eq_bytes]
    simp [qSaltedLeafAddress]
  exact obiRes_digest s2 hflat

/-- Exact 1-query class of `batch_leaf` (`candidate.rs:192-206`):
Class (L) salted leaf with `(0x71, 480)`, `(0xf1, 128)`, or `(0x72, 128)`. -/
theorem batch_leaf_obi (tree : Usize) (q : Slice U8) :
    OracleBoundedInRes (idLift (Array U8 32#usize))
      (fun H => verifier.candidate.batch_leaf Asm.oracleDigest H tree q) 1
      isClassL := by
  unfold verifier.candidate.batch_leaf
  rcases tree.val with _ | _ | _
  · apply obiRes_bind_const; intro s
    apply obiRes_bind_const; intro r
    apply obiRes_bind_const; intro salt
    apply obiRes_bind_const_eq; intro s1 hs1
    have hlen : (s1.val.map Asm.sourceByte).length = 480 := by
      rw [List.length_map, slice_index_rangeTo_len q s1 480#usize hs1]; simp
    exact obiRes_mono_P
      (private_leaf_hash_with_digest_obi aspis_core.r0.merkle.C1_TAG s1 salt)
      (fun x hx => ⟨_, s1.val.map Asm.sourceByte, toState salt,
        Or.inl ⟨c1_tag_sourceByte, hlen⟩, hx⟩)
  · apply obiRes_bind_const; intro s
    apply obiRes_bind_const; intro r
    apply obiRes_bind_const; intro salt
    apply obiRes_bind_const_eq; intro s1 hs1
    have hlen : (s1.val.map Asm.sourceByte).length = 128 := by
      rw [List.length_map, slice_index_range_len q s1 480#usize 608#usize hs1]; simp
    exact obiRes_mono_P
      (private_leaf_hash_with_digest_obi aspis_core.r0.merkle.C2_TAG s1 salt)
      (fun x hx => ⟨_, s1.val.map Asm.sourceByte, toState salt,
        Or.inr (Or.inl ⟨c2_tag_sourceByte, hlen⟩), hx⟩)
  · apply obiRes_bind_const; intro s
    apply obiRes_bind_const; intro r
    apply obiRes_bind_const; intro salt
    apply obiRes_bind_const_eq; intro s1 hs1
    have hlen : (s1.val.map Asm.sourceByte).length = 128 := by
      rw [List.length_map, slice_index_range_len q s1 672#usize 800#usize hs1]; simp
    exact obiRes_mono_P
      (private_leaf_hash_with_digest_obi 114#u8 s1 salt)
      (fun x hx => ⟨_, s1.val.map Asm.sourceByte, toState salt,
        Or.inr (Or.inr ⟨folded_tag_sourceByte, hlen⟩), hx⟩)

/-! ## 4. `multiproof.merged_level` (`≤ n`, Class N) & `verify_counting_merged` (`≤ 396`, Class N) -/

private theorem node_flat_arr_arr (a b : Array U8 32#usize) :
    (Array.to_slice (Array.make 4#usize
      [Array.to_slice (Array.make 1#usize [multiproof.BINARY_NODE_TAG]),
       Array.to_slice a,
       Array.to_slice (Array.make 1#usize [multiproof.BINARY_NODE_SEP]),
       Array.to_slice b])).val.flatMap (fun part => part.val.map Asm.sourceByte) =
    qNodeAddress (toState a) (toState b) := by
  rw [flatMap_parts_4_node, slice_arr1_map_v, binary_node_tag_sourceByte,
    array_to_slice_val_v, array32_map_sourceByte_eq_bytes,
    slice_arr1_map_v, binary_node_sep_sourceByte,
    array_to_slice_val_v, array32_map_sourceByte_eq_bytes]
  rfl

private theorem node_flat_arr_slice (a : Array U8 32#usize) (sib : Slice U8)
    (hsib : sib.val.length = 32) :
    (Array.to_slice (Array.make 4#usize
      [Array.to_slice (Array.make 1#usize [multiproof.BINARY_NODE_TAG]),
       Array.to_slice a,
       Array.to_slice (Array.make 1#usize [multiproof.BINARY_NODE_SEP]),
       sib])).val.flatMap (fun part => part.val.map Asm.sourceByte) =
    qNodeAddress (toState a) (slice32ToState sib hsib) := by
  rw [flatMap_parts_4_node, slice_arr1_map_v, binary_node_tag_sourceByte,
    array_to_slice_val_v, array32_map_sourceByte_eq_bytes,
    slice_arr1_map_v, binary_node_sep_sourceByte,
    slice32_map_sourceByte_eq_bytes sib hsib]
  rfl

private theorem node_flat_slice_arr (sib : Slice U8) (hsib : sib.val.length = 32)
    (a : Array U8 32#usize) :
    (Array.to_slice (Array.make 4#usize
      [Array.to_slice (Array.make 1#usize [multiproof.BINARY_NODE_TAG]),
       sib,
       Array.to_slice (Array.make 1#usize [multiproof.BINARY_NODE_SEP]),
       Array.to_slice a])).val.flatMap (fun part => part.val.map Asm.sourceByte) =
    qNodeAddress (slice32ToState sib hsib) (toState a) := by
  rw [flatMap_parts_4_node, slice_arr1_map_v, binary_node_tag_sourceByte,
    slice32_map_sourceByte_eq_bytes sib hsib,
    slice_arr1_map_v, binary_node_sep_sourceByte,
    array_to_slice_val_v, array32_map_sourceByte_eq_bytes]
  rfl

/-- Every query of `merged_level_loop` (`multiproof.rs:408-429`) is Class (N): `qNodeAddress l r`. -/
theorem merged_level_loop_obi (platform : I1.PlatformWord64)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize) (hn : n.val ≤ 22)
    (slot : Slice U8) :
    ∀ (rem : Nat) (idx : Array U32 22#usize) (nxt : Array (Array U8 32#usize) 22#usize)
      (at_ w i : Usize) (index : U32),
      n.val - i.val ≤ rem →
      OracleBoundedInRes (idLift MergedLevelOut)
        (fun H => multiproof.merged_level_loop Asm.oracleDigest H idx cur nxt n slot at_
          (Array.make 1#usize [multiproof.BINARY_NODE_TAG])
          (Array.make 1#usize [multiproof.BINARY_NODE_SEP]) w i index)
        rem isClassN := by
  intro rem
  induction rem with
  | zero =>
    intro idx nxt at_ w i index hrem
    have hge : ¬ (i < n) := by
      intro hlt; have : i.val < n.val := hlt; omega
    refine obiRes_congr (fun H => ?_) (obiRes_const (ok (some (w, at_), idx, nxt)) isClassN)
    unfold multiproof.merged_level_loop
    rw [loop_step_6_std, merged_level_body_ge Asm.oracleDigest H cur n slot _ _ idx nxt at_ w i index hge, bind_ok]
  | succ m ih =>
    intro idx nxt at_ w i index hrem
    by_cases hlt : i < n
    · have hiv : i.val < n.val := hlt
      have hi1_val : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        pv_usize_wrapping_add_val platform i 1#usize (by simp; omega)
      have hi2_val : (Std.Usize.wrapping_add i 2#usize).val = i.val + 2 :=
        pv_usize_wrapping_add_val platform i 2#usize (by simp; omega)
      have hbody_ob :
          OracleBoundedInRes (idLift (ControlFlow (Array U32 22#usize × Array (Array U8 32#usize) 22#usize ×
              Usize × Usize × Usize × U32) MergedLevelOut))
            (fun H => multiproof.merged_level_loop.body Asm.oracleDigest H cur n slot
              (Array.make 1#usize [multiproof.BINARY_NODE_TAG])
              (Array.make 1#usize [multiproof.BINARY_NODE_SEP]) idx nxt at_ w i index)
            1 isClassN := by
        unfold multiproof.merged_level_loop.body
        apply obiRes_ite
        · intro _
          apply obiRes_bind_const; intro i1
          apply obiRes_bind_const; intro next
          apply obiRes_bind_const; intro parent
          apply obiRes_ite <;> intro _
          · apply obiRes_bind_const; intro i2
            apply obiRes_ite <;> intro _
            · apply obiRes_bind_const_eq; intro s hs; have hs' := res_lift_eq_ok hs; subst hs'
              apply obiRes_bind_const; intro a
              apply obiRes_bind_const_eq; intro s1 hs1; have hs1' := res_lift_eq_ok hs1; subst hs1'
              apply obiRes_bind_const_eq; intro s2 hs2; have hs2' := res_lift_eq_ok hs2; subst hs2'
              apply obiRes_bind_const; intro i3
              apply obiRes_bind_const; intro a1
              apply obiRes_bind_const_eq; intro s3 hs3; have hs3' := res_lift_eq_ok hs3; subst hs3'
              apply obiRes_bind_const_eq; intro s4 hs4; have hs4' := res_lift_eq_ok hs4; subst hs4'
              apply obiRes_bind_const; intro pr_mut
              refine obiRes_bind_id_sub
                (obiRes_digest_into _ _ ⟨toState a, toState a1, node_flat_arr_arr a a1⟩)
                (by decide) fun a3 => ?_
              exact obiRes_const _ _
            · apply obiRes_bind_const_eq; intro i3 hi3; have hi3' := res_lift_eq_ok hi3; subst hi3'
              apply obiRes_bind_const_eq; intro o ho
              cases o with
              | none => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
              | some sibling =>
                have hsib : sibling.val.length = 32 := slice_get_range_add32_len platform slot at_ sibling ho
                apply obiRes_bind_const; intro at1
                apply obiRes_bind_const; intro i4
                refine obiRes_bind_id_sub (B1 := 1)
                  (?_ : OracleBoundedInRes (idLift _) _ 1 isClassN) (by decide) fun nxt1 => ?_
                · apply obiRes_ite <;> intro _
                  · apply obiRes_bind_const_eq; intro s hs; have hs' := res_lift_eq_ok hs; subst hs'
                    apply obiRes_bind_const; intro a
                    apply obiRes_bind_const_eq; intro s1 hs1; have hs1' := res_lift_eq_ok hs1; subst hs1'
                    apply obiRes_bind_const_eq; intro s2 hs2; have hs2' := res_lift_eq_ok hs2; subst hs2'
                    apply obiRes_bind_const_eq; intro s3 hs3; have hs3' := res_lift_eq_ok hs3; subst hs3'
                    apply obiRes_bind_const; intro pr_mut
                    refine obiRes_bind_id_sub
                      (obiRes_digest_into _ _ ⟨toState a, slice32ToState sibling hsib, node_flat_arr_slice a sibling hsib⟩)
                      (by decide) fun a2 => ?_
                    exact obiRes_const _ _
                  · apply obiRes_bind_const_eq; intro s hs; have hs' := res_lift_eq_ok hs; subst hs'
                    apply obiRes_bind_const_eq; intro s1 hs1; have hs1' := res_lift_eq_ok hs1; subst hs1'
                    apply obiRes_bind_const; intro a
                    apply obiRes_bind_const_eq; intro s2 hs2; have hs2' := res_lift_eq_ok hs2; subst hs2'
                    apply obiRes_bind_const_eq; intro s3 hs3; have hs3' := res_lift_eq_ok hs3; subst hs3'
                    apply obiRes_bind_const; intro pr_mut
                    refine obiRes_bind_id_sub
                      (obiRes_digest_into _ _ ⟨slice32ToState sibling hsib, toState a, node_flat_slice_arr sibling hsib a⟩)
                      (by decide) fun a2 => ?_
                    exact obiRes_const _ _
                · exact obiRes_const _ _
          · apply obiRes_bind_const_eq; intro i2 hi2; have hi2' := res_lift_eq_ok hi2; subst hi2'
            apply obiRes_bind_const_eq; intro o ho
            cases o with
            | none => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
            | some sibling =>
              have hsib : sibling.val.length = 32 := slice_get_range_add32_len platform slot at_ sibling ho
              apply obiRes_bind_const; intro at1
              apply obiRes_bind_const; intro i3
              refine obiRes_bind_id_sub (B1 := 1)
                (?_ : OracleBoundedInRes (idLift _) _ 1 isClassN) (by decide) fun nxt1 => ?_
              · apply obiRes_ite <;> intro _
                · apply obiRes_bind_const_eq; intro s hs; have hs' := res_lift_eq_ok hs; subst hs'
                  apply obiRes_bind_const; intro a
                  apply obiRes_bind_const_eq; intro s1 hs1; have hs1' := res_lift_eq_ok hs1; subst hs1'
                  apply obiRes_bind_const_eq; intro s2 hs2; have hs2' := res_lift_eq_ok hs2; subst hs2'
                  apply obiRes_bind_const_eq; intro s3 hs3; have hs3' := res_lift_eq_ok hs3; subst hs3'
                  apply obiRes_bind_const; intro pr_mut
                  refine obiRes_bind_id_sub
                    (obiRes_digest_into _ _ ⟨toState a, slice32ToState sibling hsib, node_flat_arr_slice a sibling hsib⟩)
                    (by decide) fun a2 => ?_
                  exact obiRes_const _ _
                · apply obiRes_bind_const_eq; intro s hs; have hs' := res_lift_eq_ok hs; subst hs'
                  apply obiRes_bind_const_eq; intro s1 hs1; have hs1' := res_lift_eq_ok hs1; subst hs1'
                  apply obiRes_bind_const; intro a
                  apply obiRes_bind_const_eq; intro s2 hs2; have hs2' := res_lift_eq_ok hs2; subst hs2'
                  apply obiRes_bind_const_eq; intro s3 hs3; have hs3' := res_lift_eq_ok hs3; subst hs3'
                  apply obiRes_bind_const; intro pr_mut
                  refine obiRes_bind_id_sub
                    (obiRes_digest_into _ _ ⟨slice32ToState sibling hsib, toState a, node_flat_slice_arr sibling hsib a⟩)
                    (by decide) fun a2 => ?_
                  exact obiRes_const _ _
              · exact obiRes_const _ _
        · intro hnot; exact False.elim (hnot hlt)
      have hbody_post : ∀ H cf,
          multiproof.merged_level_loop.body Asm.oracleDigest H cur n slot
            (Array.make 1#usize [multiproof.BINARY_NODE_TAG])
            (Array.make 1#usize [multiproof.BINARY_NODE_SEP]) idx nxt at_ w i index = ok cf →
          match cf with
          | .done _ => True
          | .cont (_, _, _, _, i', _) => n.val - i'.val ≤ m := by
        intro H cf hbody
        unfold multiproof.merged_level_loop.body at hbody
        rw [if_pos hlt] at hbody
        obtain ⟨i1, hi1eq, h1⟩ := res_bind_eq_ok hbody
        obtain ⟨next, _, h2⟩ := res_bind_eq_ok h1
        obtain ⟨parent, _, h3⟩ := res_bind_eq_ok h2
        have hi1_def : i1 = Std.Usize.wrapping_add i 1#usize := res_lift_eq_ok hi1eq
        subst hi1_def
        by_cases hlt1 : Std.Usize.wrapping_add i 1#usize < n
        · rw [if_pos hlt1] at h3
          obtain ⟨i2, _, h4⟩ := res_bind_eq_ok h3
          by_cases hne : next = i2
          · rw [if_pos hne] at h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨i4, hi4eq, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            have hi4_def : i4 = Std.Usize.wrapping_add i 2#usize := res_lift_eq_ok hi4eq
            subst hi4_def
            rw [(res_ok_inj h4).symm]
            omega
          · rw [if_neg hne] at h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨o, _, h4⟩ := res_bind_eq_ok h4
            cases o with
            | none => rw [(res_ok_inj h4).symm]; trivial
            | some sib =>
              obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
              obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
              obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
              obtain ⟨i5, hi5eq, h4⟩ := res_bind_eq_ok h4
              obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
              obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
              have hi5_def : i5 = Std.Usize.wrapping_add i 1#usize := res_lift_eq_ok hi5eq
              subst hi5_def
              rw [(res_ok_inj h4).symm]
              omega
        · rw [if_neg hlt1] at h3
          obtain ⟨_, _, h3⟩ := res_bind_eq_ok h3
          obtain ⟨o, _, h3⟩ := res_bind_eq_ok h3
          cases o with
          | none => rw [(res_ok_inj h3).symm]; trivial
          | some sib =>
            obtain ⟨_, _, h3⟩ := res_bind_eq_ok h3
            obtain ⟨_, _, h3⟩ := res_bind_eq_ok h3
            obtain ⟨_, _, h3⟩ := res_bind_eq_ok h3
            obtain ⟨i4, hi4eq, h3⟩ := res_bind_eq_ok h3
            obtain ⟨_, _, h3⟩ := res_bind_eq_ok h3
            obtain ⟨_, _, h3⟩ := res_bind_eq_ok h3
            have hi4_def : i4 = Std.Usize.wrapping_add i 1#usize := res_lift_eq_ok hi4eq
            subst hi4_def
            rw [(res_ok_inj h3).symm]
            omega
      refine obiRes_congr (fun H => by
        unfold multiproof.merged_level_loop; rw [loop_step_6_std]) ?_
      refine obiRes_bind_id_sub_post hbody_ob hbody_post (by omega) fun cf hcf => ?_
      cases cf with
      | done r => exact obiRes_mono_B (obiRes_const (ok r) isClassN) (Nat.zero_le _)
      | cont tup =>
        rcases tup with ⟨idx1, nxt1, at1, w1, i1, index1⟩
        exact obiRes_mono_B (ih idx1 nxt1 at1 w1 i1 index1 hcf) (by omega)
    · refine obiRes_congr (fun H => ?_) (obiRes_mono_B (obiRes_const (ok (some (w, at_), idx, nxt)) isClassN) (Nat.zero_le _))
      unfold multiproof.merged_level_loop
      rw [loop_step_6_std, merged_level_body_ge Asm.oracleDigest H cur n slot _ _ idx nxt at_ w i index hlt, bind_ok]

theorem merged_level_obi (platform : I1.PlatformWord64)
    (idx : Array U32 22#usize) (cur : Array (Array U8 32#usize) 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) (n : Usize) (hn : n.val ≤ 22)
    (slot : Slice U8) (at_ : Usize) :
    OracleBoundedInRes (idLift MergedLevelOut)
      (fun H => multiproof.merged_level Asm.oracleDigest H idx cur nxt n slot at_) 22
      isClassN := by
  unfold multiproof.merged_level
  apply obiRes_bind_const; intro index
  exact obiRes_mono_B
    (merged_level_loop_obi platform cur n hn slot 22 idx nxt at_ 0#usize 0#usize index (by simp; omega))
    (Nat.le_refl _)

theorem verify_counting_merged_loop_obi (platform : I1.PlatformWord64) (slot : Slice U8) :
    ∀ (rem : Nat) (idx : Array U32 22#usize) (val : Array (Array U8 32#usize) 22#usize)
      (n : Usize) (other : Array (Array U8 32#usize) 22#usize)
      (at_ : Usize) (short : Bool) (pair : I32),
      0 ≤ pair.val →
      pair.val + (rem : Int) = 9 →
      n.val ≤ 22 →
      OracleBoundedInRes (idLift VerifyMergedLoopOut)
        (fun H => multiproof.verify_counting_merged_loop Asm.oracleDigest H idx val n slot other at_ short pair)
        (44 * rem) isClassN := by
  intro rem
  induction rem with
  | zero =>
    intro idx val n other at_ short pair hlo hsum hn
    have hge : ¬ (pair < 9#i32) := by
      intro hlt
      have h1 : pair.val < (9#i32).val := hlt
      have h9 : (9#i32).val = 9 := by decide
      omega
    refine obiRes_congr (fun H => ?_) (obiRes_const (ok (idx, val, n, at_, short)) isClassN)
    unfold multiproof.verify_counting_merged_loop
    rw [loop_step_7_std]
    unfold multiproof.verify_counting_merged_loop.body
    rw [if_neg hge, bind_ok]
  | succ m ih =>
    intro idx val n other at_ short pair hlo hsum hn
    have h9 : (9#i32).val = 9 := by decide
    have hlt : pair < 9#i32 := by show pair.val < (9#i32).val; omega
    have hpair1_val : (Std.I32.wrapping_add pair 1#i32).val = pair.val + 1 :=
      pv_i32_wrapping_add_one_val pair hlo (by omega)
    have hbody_ob :
        OracleBoundedInRes (idLift (ControlFlow (Array U32 22#usize × Array (Array U8 32#usize) 22#usize ×
            Usize × Array (Array U8 32#usize) 22#usize × Usize × Bool × I32) VerifyMergedLoopOut))
          (fun H => multiproof.verify_counting_merged_loop.body Asm.oracleDigest H slot idx val n other at_ short pair)
          44 isClassN := by
      unfold multiproof.verify_counting_merged_loop.body
      apply obiRes_ite
      · intro _
        apply obiRes_ite
        · intro _; exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
        · intro _
          refine obiRes_bind_id_sub_post (merged_level_obi platform idx val other n hn slot at_)
            (merged_level_w_le platform · idx val other n hn slot at_) (by decide) fun res1 hres1 => ?_
          rcases res1 with ⟨o, idx1, other1⟩
          refine obiRes_bind_id_sub (B1 := 22)
            (?_ : OracleBoundedInRes (idLift _) _ 22 isClassN) (by decide) fun res2 => ?_
          · cases o with
            | none => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
            | some p =>
              rcases p with ⟨w, a⟩
              have hw : w.val ≤ 22 := (hres1 w a rfl).trans hn
              refine obiRes_bind_id_sub (merged_level_obi platform idx1 other1 val w hw slot a)
                (by decide) fun res3 => ?_
              exact obiRes_const _ _
          · exact obiRes_const _ _
      · intro hnot; exact False.elim (hnot hlt)
    have hbody_post : ∀ H cf,
        multiproof.verify_counting_merged_loop.body Asm.oracleDigest H slot idx val n other at_ short pair = ok cf →
        match cf with
        | .done _ => True
        | .cont (_, _, n', _, _, _, pair') => pair' = Std.I32.wrapping_add pair 1#i32 ∧ n'.val ≤ 22 := by
      intro H cf hbody
      unfold multiproof.verify_counting_merged_loop.body at hbody
      rw [if_pos hlt] at hbody
      cases short with
      | true => rw [if_pos rfl] at hbody; rw [(res_ok_inj hbody).symm]; trivial
      | false =>
        rw [if_neg Bool.false_ne_true] at hbody
        obtain ⟨⟨o, idx1, other1⟩, hml1, h1⟩ := res_bind_eq_ok hbody
        have hw1 := merged_level_w_le platform H idx val other n hn slot at_ (o, idx1, other1) hml1
        obtain ⟨⟨idx2, val1, n1, at1, short1⟩, hmid, h2⟩ := res_bind_eq_ok h1
        have hn1 : n1.val ≤ 22 := by
          cases o with
          | none =>
            have hinj := res_ok_inj hmid
            have hneq : n1 = n := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hinj).2).2).1.symm
            rw [hneq]; exact hn
          | some p =>
            rcases p with ⟨w, a⟩
            have hw : w.val ≤ 22 := (hw1 w a rfl).trans hn
            obtain ⟨⟨o1, idx3, val2⟩, hml2, h3⟩ := res_bind_eq_ok hmid
            have hw2 := merged_level_w_le platform H idx1 other1 val w hw slot a (o1, idx3, val2) hml2
            obtain ⟨⟨i_out, i1_out, b_out⟩, ho1, h4⟩ := res_bind_eq_ok h3
            have hneq : n1 = i_out := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (res_ok_inj h4)).2).2).1.symm
            rw [hneq]
            cases o1 with
            | none =>
              have := (Prod.mk.inj (res_ok_inj ho1)).1.symm; rw [this]; exact hn
            | some p1 =>
              rcases p1 with ⟨w2, a2⟩
              have := (Prod.mk.inj (res_ok_inj ho1)).1.symm; rw [this]
              exact (hw2 w2 a2 rfl).trans hw
        obtain ⟨pair1, hp1, h3⟩ := res_bind_eq_ok h2
        have hp1_eq : pair1 = Std.I32.wrapping_add pair 1#i32 := res_lift_eq_ok hp1
        rw [(res_ok_inj h3).symm]
        exact ⟨hp1_eq, hn1⟩
    refine obiRes_congr (fun H => by
      unfold multiproof.verify_counting_merged_loop; rw [loop_step_7_std]) ?_
    refine obiRes_bind_id_sub_post hbody_ob hbody_post (by omega) fun cf hcf => ?_
    cases cf with
    | done r => exact obiRes_mono_B (obiRes_const (ok r) isClassN) (Nat.zero_le _)
    | cont tup =>
      rcases tup with ⟨idx1, val1, n1, other1, at1, short1, pair1⟩
      rcases hcf with ⟨hp1, hn1⟩
      subst hp1
      exact obiRes_mono_B (ih idx1 val1 n1 other1 at1 short1 (Std.I32.wrapping_add pair 1#i32)
        (by omega) (by omega) hn1) (by omega)

theorem verify_counting_merged_obi (platform : I1.PlatformWord64)
    (root : Array U8 32#usize) (idx : Array U32 22#usize)
    (val : Array (Array U8 32#usize) 22#usize) (n : Usize) (slot : Slice U8) :
    OracleBoundedInRes (idLift (multiproof.Counted × Array U32 22#usize × Array (Array U8 32#usize) 22#usize))
      (fun H => multiproof.verify_counting_merged Asm.oracleDigest H root idx val n slot) 396
      isClassN := by
  unfold multiproof.verify_counting_merged
  apply obiRes_ite
  · intro _; exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
  · intro _
    apply obiRes_ite
    · intro _; exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
    · intro hle
      have hn : n.val ≤ 22 := by
        have hmax : multiproof.MAX_MERGED.val = 22 := by unfold multiproof.MAX_MERGED; simp
        have hnotgt : ¬ (multiproof.MAX_MERGED.val < n.val) := hle
        omega
      apply obiRes_bind_const; intro _
      apply obiRes_bind_const; intro b
      apply obiRes_ite
      · intro _
        dsimp +zeta +zetaHave only
        refine obiRes_bind_id_sub (verify_counting_merged_loop_obi platform slot 9 idx val n _ 0#usize false 0#i32
          (by decide) (by decide) hn) (by decide) fun res => ?_
        exact obiRes_const _ _
      · intro _; exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)

/-! ## 5. `merged_tree` (`≤ 418`, L ∨ N) and `merged_merkle` (`≤ 1,254`, L ∨ N) -/

/-- Tight predicate for `merged_merkle` / `merged_tree`: ONLY Class (L) salted leaves and Class (N) nodes. -/
def isMerkleQuery (q : Bytes) : Prop :=
  isClassL q ∨ isClassN q

theorem isMerkleQuery_to_postClass
    {pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    {w : Slice U8} {q : Bytes} (h : isMerkleQuery q) :
    PostQueryClass pub w q := by
  rcases h with ⟨tag, payload, salt, htag, rfl⟩ | ⟨l, r, rfl⟩
  · exact .saltedLeaf tag payload salt htag
  · exact .node l r

theorem merged_tree_loop_obi (platform : I1.PlatformWord64)
    (proof : Slice U8) (root : Array U8 32#usize) (tree : Usize) :
    ∀ (rem : Nat) (iter : core.slice.iter.Iter U64)
      (idx : Array U32 22#usize) (val : Array (Array U8 32#usize) 22#usize) (d : Usize),
      iter.slice.len.val - iter.i ≤ rem →
      OracleBoundedInRes (idLift (core.result.Result Unit verifier.Error))
        (fun H => verifier.candidate.one_tx.merged_tree_loop Asm.oracleDigest iter proof root tree H idx val d)
        (rem + 396) isMerkleQuery := by
  intro rem
  induction rem with
  | zero =>
    intro iter idx val d hrem
    have hge : iter.slice.len.val ≤ iter.i := by omega
    have hbase : OracleBoundedInRes (idLift (core.result.Result Unit verifier.Error))
        (fun H => do
          let i ← verifier.candidate.one_tx.format.slot_offset tree
          let i1 ← Aeneas.Std.lift (Std.Usize.wrapping_add tree 1#usize)
          let i2 ← verifier.candidate.one_tx.format.slot_offset i1
          let nodes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
            { start := i, «end» := i2 }
          let cv ← multiproof.verify_counting_merged Asm.oracleDigest H root idx val d nodes
          verifier.candidate.merkle_verdict cv.1 nodes) 396 isMerkleQuery := by
      apply obiRes_bind_const; intro _
      apply obiRes_bind_const; intro _
      apply obiRes_bind_const; intro _
      apply obiRes_bind_const; intro nodes
      refine obiRes_bind_id_sub
        (obiRes_mono_P (verify_counting_merged_obi platform root idx val d nodes) (fun _ h => Or.inr h))
        (by decide) fun res => ?_
      exact obiRes_const _ _
    refine obiRes_congr (fun H => ?_) (obiRes_mono_B hbase (by omega))
    unfold verifier.candidate.one_tx.merged_tree_loop
    rw [loop_step_4, merged_tree_loop_body_none Asm.oracleDigest proof root tree H iter hge idx val d]
    simp only [std_bind_assoc, bind_ok, res_bind_ok_right]
  | succ m ih =>
    intro iter idx val d hrem
    by_cases hlt : iter.i < iter.slice.len.val
    · obtain ⟨key, hnext⟩ := pv_slice_iter_next_lt iter hlt
      let iter1 : core.slice.iter.Iter U64 := { iter with i := iter.i + 1 }
      have hbody_ob :
          OracleBoundedInRes (idLift (ControlFlow (core.slice.iter.Iter U64 × Array U32 22#usize ×
              Array (Array U8 32#usize) 22#usize × Usize) (core.result.Result Unit verifier.Error)))
            (fun H => verifier.candidate.one_tx.merged_tree_loop.body Asm.oracleDigest proof root tree H iter idx val d)
            1 isMerkleQuery := by
        refine obiRes_congr (fun H => by
          unfold verifier.candidate.one_tx.merged_tree_loop.body
          rw [hnext, bind_ok]) ?_
        apply obiRes_bind_const; intro _
        apply obiRes_bind_const; intro _
        apply obiRes_bind_const; intro _
        apply obiRes_bind_const; intro _
        apply obiRes_bind_const; intro s
        refine obiRes_bind_id_sub
          (obiRes_mono_P (batch_leaf_obi tree s) (fun _ h => Or.inl h))
          (by decide) fun leaf => ?_
        exact obiRes_const _ _
      have hbody_post : ∀ H cf,
          verifier.candidate.one_tx.merged_tree_loop.body Asm.oracleDigest proof root tree H iter idx val d = ok cf →
          match cf with
          | .done _ => True
          | .cont (iter', _, _, _) => iter' = iter1 := by
        intro H cf hbody
        unfold verifier.candidate.one_tx.merged_tree_loop.body at hbody
        rw [hnext, bind_ok] at hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨index, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        by_cases hd : d > 0#usize
        · rw [if_pos hd] at hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨i4, _, hbody⟩ := res_bind_eq_ok hbody
          by_cases heq : i4 = index
          · rw [if_pos heq] at hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨b, _, hbody⟩ := res_bind_eq_ok hbody
            cases b with
            | true => rw [if_pos rfl] at hbody; rw [(res_ok_inj hbody).symm]; trivial
            | false => rw [if_neg Bool.false_ne_true] at hbody; rw [(res_ok_inj hbody).symm]
          · rw [if_neg heq] at hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            rw [(res_ok_inj hbody).symm]
        · rw [if_neg hd] at hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          rw [(res_ok_inj hbody).symm]
      refine obiRes_congr (fun H => by
        unfold verifier.candidate.one_tx.merged_tree_loop; rw [loop_step_4]) ?_
      refine obiRes_bind_id_sub_post hbody_ob hbody_post (by omega) fun cf hcf => ?_
      cases cf with
      | done r => exact obiRes_mono_B (obiRes_const (ok r) isMerkleQuery) (Nat.zero_le _)
      | cont tup =>
        rcases tup with ⟨iter', idx', val', d'⟩
        subst hcf
        exact obiRes_mono_B (ih iter1 idx' val' d' (by dsimp [iter1]; omega)) (by omega)
    · have hge : iter.slice.len.val ≤ iter.i := by omega
      exact obiRes_mono_B (ih iter idx val d (by omega)) (by omega)

theorem merged_tree_obi (platform : I1.PlatformWord64)
    (proof : Slice U8) (keys : Array U64 22#usize) (root : Array U8 32#usize) (tree : Usize) :
    OracleBoundedInRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.merged_tree Asm.oracleDigest proof keys root tree H) 418
      isMerkleQuery := by
  unfold verifier.candidate.one_tx.merged_tree
  dsimp +zeta +zetaHave only
  unfold SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  have hlen : (Slice.from keys.val (by scalar_tac)).len.val = 22 := by
    have hkv : keys.val.length = 22 := by simp
    simp [Slice.len, hkv]
  exact obiRes_mono_B (merged_tree_loop_obi platform proof root tree 22
    ⟨Slice.from keys.val (by scalar_tac), 0⟩ _ _ 0#usize (by simp [hlen])) (by decide)

theorem merged_merkle_obi (platform : I1.PlatformWord64)
    (proof : Slice U8) (p : verifier.Prepared) (folded_root : Array U8 32#usize) :
    OracleBoundedInRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.merged_merkle Asm.oracleDigest proof p folded_root H) 1254
      isMerkleQuery := by
  unfold verifier.candidate.one_tx.merged_merkle
  apply obiRes_bind_const; intro keys
  apply obiRes_bind_const; intro a
  refine obiRes_bind_id_sub (merged_tree_obi platform proof keys a 0#usize) (by decide) fun r => ?_
  apply obiRes_bind_const; intro cf
  cases cf with
  | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
  | Continue _ =>
    apply obiRes_bind_const; intro a1
    refine obiRes_bind_id_sub (merged_tree_obi platform proof keys a1 1#usize) (by decide) fun r1 => ?_
    apply obiRes_bind_const; intro cf1
    cases cf1 with
    | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
    | Continue _ =>
      apply obiRes_bind_const; intro keys1
      exact obiRes_mono_B (merged_tree_obi platform proof keys1 folded_root 2#usize) (by decide)

/-! ## 6. Statement 2: `verify_hooked` & `one_tx.verify_unobserved` (`≤ 1,390`) -/

theorem verify_hooked_obi (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    OracleBoundedInRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.verify_hooked Asm.oracleDigest pub proof H hook) 1390
      (PostQueryClass pub proof) := by
  unfold verifier.candidate.one_tx.verify_hooked
  apply obiRes_bind_const; intro r
  apply obiRes_bind_const; intro cf
  cases cf with
  | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
  | Continue _ =>
    apply obiRes_bind_const; intro r1
    apply obiRes_bind_const; intro cf1
    cases cf1 with
    | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
    | Continue _ =>
      apply obiRes_bind_const; intro _
      dsimp +zeta +zetaHave only
      refine obiRes_bind_id_sub
        (obiRes_mono_P (prepare_packed_obi platform pub proof hook _)
          (fun _ h => packQueryClass_to_postQueryClass h))
        (by decide) fun pr2 => ?_
      rcases pr2 with ⟨r2, g1⟩
      apply obiRes_bind_const; intro cf2
      cases cf2 with
      | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
      | Continue val =>
        apply obiRes_bind_const; intro _
        apply obiRes_bind_const; intro r3
        apply obiRes_bind_const; intro cf3
        cases cf3 with
        | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
        | Continue val1 =>
          apply obiRes_bind_const; intro _
          apply obiRes_bind_const; intro _
          apply obiRes_bind_const; intro openings
          apply obiRes_bind_const; intro r4
          apply obiRes_bind_const; intro cf4
          cases cf4 with
          | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
          | Continue val2 =>
            apply obiRes_bind_const; intro b
            apply obiRes_ite
            · intro _; exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
            · intro _
              apply obiRes_bind_const; intro r5
              apply obiRes_bind_const; intro cf5
              cases cf5 with
              | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
              | Continue v =>
                apply obiRes_bind_const; intro _
                apply obiRes_bind_const; intro r6
                apply obiRes_bind_const; intro cf6
                cases cf6 with
                | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
                | Continue val3 =>
                  apply obiRes_bind_const; intro _
                  apply obiRes_bind_const; intro r7
                  apply obiRes_bind_const; intro cf7
                  cases cf7 with
                  | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
                  | Continue val4 =>
                    apply obiRes_bind_const; intro _
                    apply obiRes_bind_const; intro _
                    apply obiRes_bind_const; intro s
                    refine obiRes_bind_id_sub
                      (obiRes_mono_P (final_sumcheck_checks_obi platform val v.final_message val4 val2.rhs2 val1 s hook)
                        (fun _ h => packQueryClass_to_postQueryClass (isFinalSumcheckQuery_to_packClass h)))
                      (by decide) fun r8 => ?_
                    apply obiRes_bind_const; intro cf8
                    cases cf8 with
                    | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
                    | Continue _ =>
                      apply obiRes_bind_const; intro _
                      apply obiRes_bind_const; intro _
                      apply obiRes_bind_const; intro _
                      apply obiRes_bind_const; intro _
                      apply obiRes_bind_const; intro _
                      apply obiRes_bind_const; intro folded_root
                      refine obiRes_bind_id_sub
                        (obiRes_mono_P (merged_merkle_obi platform proof val folded_root)
                          (fun _ h => isMerkleQuery_to_postClass h))
                        (by decide) fun r10 => ?_
                      exact obiRes_const _ _

/-- **Statement 2 (`one_tx.verify_unobserved`)**: unconditional `OracleBoundedIn` at `1,390`
with `PostQueryClass`. -/
theorem one_tx_verify_unobserved_oracleBoundedIn_uncond
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBoundedIn (fun H => verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub proof H)
      1390 (PostQueryClass pub proof) := by
  rw [← obiRes_iff_obi]
  unfold verifier.candidate.one_tx.verify_unobserved
  exact verify_hooked_obi platformWord_holds pub proof verifier.candidate.one_tx.Hook.NONE

/-- **Statement 2 (Class-O count = 0)**: `one_tx.verify_unobserved` makes `0` Class-O queries. -/
theorem one_tx_verify_unobserved_oracleBoundedInCount_O_zero
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBoundedInCount
      (fun H => verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub proof H)
      1390 (PostQueryClass pub proof) (isClassO pub proof) 0 :=
  obi_to_obic_zero (one_tx_verify_unobserved_oracleBoundedIn_uncond pub proof)
    (isClassO_disjoint_postQueryClass pub proof)


end PTOP.R2L.Fix32Core
end
