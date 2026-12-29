import nkwallet.arith.CommitHelpersProverNK
import nkwallet.arith.OpeningProverNK
import ArithReplay

/-!
# V2-PIN-8 Verifier Front-End Replay Refinement (`ReplayProverNK`)

Refines `AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices`,
`AspisV2ProverPin8.f5w24_verify.PreparedF5W24.from_proof_with_slices`, and
`AspisV2ProverPin8.f5w24_verify.PreparedF5W24.from_proof` under the V2-PIN-8 transcript domain tag
`AspisV2ProverPin8.f5w24_format.DOMAIN_TAG` (`v2-f5h-a2t-gaff-b21-q21-nk1`) and
`TerminalF5W24SpecNK` (instantiated by `ProverCopyNK.terminal_f5w24_nk_refines`).
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.NKWallet.Arith.ProverLeaf
open V2.Coupling.Fifteen.Arith.Replay
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open AspisV2Prover.aspis_statement.pool_v1.f5w24_types
open AspisV2Prover.f5w24_format AspisV2Prover.f5w24_verify AspisV2Prover.r1_wire
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem quintic_ne_false_of_absF_eq_nk {x y : Quintic} (hx : CanonF x) (hy : CanonF y)
    (heq : absF x = absF y) :
    core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic x y = Result.ok false := by
  have hxy : x = y := absF_injective hx hy heq
  subst hxy
  have hall : ∀ l : List U32,
      List.allM (fun p : U32 × U32 => do
        let b ← liftFun2 core.cmp.impls.PartialEqU32.ne p.1 p.2
        Result.ok (decide ¬b = true)) (List.zip l l) = Result.ok true := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.zip_cons_cons, List.allM_cons]
      have ha : (do let b ← liftFun2 core.cmp.impls.PartialEqU32.ne a a; Result.ok (decide ¬b = true)) = Result.ok true := by
        simp [liftFun2, core.cmp.impls.PartialEqU32.ne]
      rw [ha, bind_tc_ok]; simp only [↓reduceIte]; exact ih
  have hq : Quintic.Insts.CoreCmpPartialEqQuintic.eq x x = Result.ok true := by
    unfold Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
    simp only [↓reduceIte]; exact hall x.val
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, hq]

private theorem slice_range_ok_nk (s : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    ∃ out : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := a, «end» := b } =
        Result.ok out ∧
      out.val = (s.val.drop a.val).take (b.val - a.val) ∧
      out.val.length = b.val - a.val := by
  refine ⟨Slice.from (List.slice a.val b.val s.val)
    (by rw [List.slice, List.length_take, List.length_drop]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.sub_le _ _) s.property)),
    by simp [core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.length, hab, hb], ?_, ?_⟩
  · simp [List.slice]
  · simp [List.slice]; omega

private theorem try_from_array32_ok_nk (s : Slice U8) (hlen : s.val.length = 32) :
    ∃ arr : Array U8 32#usize,
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s = Result.ok (.Ok arr) ∧
      arr.val = s.val := by
  refine ⟨Array.from s.val (by rw [hlen]; rfl), ?_, by simp⟩
  simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, hlen]

/-- General V2-PIN-8 refinement of `AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices`
under `AspisV2ProverPin8.f5w24_format.DOMAIN_TAG` (`v2-f5h-a2t-gaff-b21-q21-nk1`) and
`TerminalF5W24SpecNK`. -/
theorem read_state_f5_with_slices_nk_refines {H_t : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H_t) (hash : H_t)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (pub : PairForestTerminalStatement24) (pub_bytes : alloc.vec.Vec U8)
    (hpub : PairForestTerminalStatement24.encode_public_bytes pub =
      Result.ok (core.result.Result.Ok pub_bytes))
    (hpub_len : pub_bytes.val.length < 2 ^ 30)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (hterm : TerminalF5W24SpecNK pub termFn)
    (sem_prefix : Slice U8) (hsem_len : sem_prefix.val.length = 8024)
    (root_sl : Slice U8)
    (hroot_ok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      sem_prefix { «end» := 32#usize } = Result.ok root_sl)
    (c1_root : Block) (hroot_eq : ProverRefine2.bytes root_sl.val = octets (value c1_root))
    (st81 : Block) (run1 : Quintic) (hrun1_c : CanonF run1)
    (wide1 : Array Quintic 17#usize)
    (hwide1_c : ∀ j : Fin 17, CanonF (wide1.val[j.val]'(by rw [wide1.property]; exact j.isLt)))
    (alpha1 : Array Quintic 10#usize)
    (halpha1_c : ∀ i : Fin 10, CanonF (alpha1.val[i.val]'(by rw [alpha1.property]; exact i.isLt)))
    (hrr_ok : AspisV2Prover.f5w24_verify.read_rows inst sem_prefix hash
      (semInitStateNK O (alloc.vec.Vec.deref pub_bytes) c1_root)
      (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO) =
      Result.ok (core.result.Result.Ok (5619#usize, st81, run1), wide1, alpha1))
    (tail_sl data27 : Slice U8) (vals : alloc.vec.Vec Quintic)
    (htail_ok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      sem_prefix { start := 5619#usize } = Result.ok tail_sl)
    (hparse27 : AspisV2Prover.f5w24_format.parse_record_f5 27#u8 tail_sl =
      Result.ok (core.result.Result.Ok data27))
    (hdec_ok : AspisV2Prover.f5w24_verify.decode_f_slice data27 120#usize =
      Result.ok (core.result.Result.Ok vals))
    (hvals_len : vals.val.length = 120)
    (hvals_c : ∀ j : Fin 120, CanonF (vals.val[j.val]'(by rw [hvals_len]; exact j.isLt)))
    (s4 : Slice Quintic) (s5 : Slice (Array Quintic 30#usize)) (rem_ch : Slice Quintic)
    (claims3 : Array (Array Quintic 30#usize) 3#usize)
    (hs4_ok : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Quintic)
      vals { «end» := 90#usize } = Result.ok s4)
    (hch_ok : core.slice.Slice.as_chunks 30#usize s4 = Result.ok (s5, rem_ch))
    (htry_ok : core.array.TryFromSharedArraySlice.try_from 3#usize s5 =
      Result.ok (core.result.Result.Ok claims3))
    (hclaims_eq : ∀ (p : Fin 3) (l : Fin 30),
      (claims3.val[p.val]'(by rw [claims3.property]; exact p.isLt)).val[l.val]'(by
        rw [(claims3.val[p.val]'(by rw [claims3.property]; exact p.isLt)).property]; exact l.isLt) =
      vals.val[30 * p.val + l.val]'(by rw [hvals_len]; omega))
    (hrun1_eq : absF run1 =
      absF (vals.val[119]'(by rw [hvals_len]; decide)) +
        absF (wide1.val[11]'(by rw [wide1.property]; decide)) *
          termFn
            (fun p l => absF ((claims3.val[p.val]'(by rw [claims3.property]; exact p.isLt)).val[l.val]'(by
              rw [(claims3.val[p.val]'(by rw [claims3.property]; exact p.isLt)).property]; exact l.isLt)))
            (fun i => absF (alpha1.val[i.val]'(by rw [alpha1.property]; exact i.isLt)))
            (fun j => absF (wide1.val[j.val]'(by rw [wide1.property]; exact j.isLt)))) :
    AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices inst pub none sem_prefix hash =
      Result.ok (core.result.Result.Ok (alpha1, vals, st81)) := by
  have hclaims_c : ∀ (p : Fin 3) (l : Fin 30),
      CanonF ((claims3.val[p.val]'(by rw [claims3.property]; exact p.isLt)).val[l.val]'(by
        rw [(claims3.val[p.val]'(by rw [claims3.property]; exact p.isLt)).property]; exact l.isLt)) := by
    intro p l; rw [hclaims_eq p l]; exact hvals_c ⟨30 * p.val + l.val, by omega⟩
  obtain ⟨tval, htval_ok, ctval, atval⟩ := hterm claims3 alpha1 wide1 hclaims_c halpha1_c hwide1_c
  have h119_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) vals 119#usize =
      Result.ok (vals.val[119]'(by rw [hvals_len]; decide)) :=
    vec_index_ok' vals 119#usize (by rw [hvals_len]; decide)
  have hw11_idx : Array.index_usize wide1 11#usize =
      Result.ok (wide1.val[11]'(by rw [wide1.property]; decide)) :=
    arr_idx_w wide1 11#usize (by rw [wide1.property]; decide)
  obtain ⟨q1, hq1_ok, cq1, aq1⟩ :=
    f_mul (wide1.val[11]'(by rw [wide1.property]; decide)) tval (hwide1_c ⟨11, by decide⟩) ctval
  obtain ⟨q2, hq2_ok, cq2, aq2⟩ :=
    f_add (vals.val[119]'(by rw [hvals_len]; decide)) q1 (hvals_c ⟨119, by decide⟩) cq1
  have hne_false : core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic run1 q2 =
      Result.ok false :=
    quintic_ne_false_of_absF_eq_nk hrun1_c cq2 (by rw [hrun1_eq, aq2, aq1, atval])
  have hsem_sz : f5w24_format.SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [f5w24_format.SEMANTIC_BYTES] using semantic_size
  have hlen_ne : (Slice.len sem_prefix != 8024#usize) = false := by
    have : Slice.len sem_prefix = 8024#usize := UScalar.val_eq_imp _ _ (by simp [Slice.len, hsem_len])
    simp [this]
  have h4cols : Usize.wrapping_mul 4#usize COLS = 120#usize :=
    UScalar.val_eq_imp _ _ (by unfold COLS; rw [usize_mul_wrap_eq 4#usize 30#usize (by decide)]; decide)
  have h3cols : Usize.wrapping_mul 3#usize COLS = 90#usize :=
    UScalar.val_eq_imp _ _ (by unfold COLS; rw [usize_mul_wrap_eq 3#usize 30#usize (by decide)]; decide)
  have h90_29 : Usize.wrapping_add 90#usize 29#usize = 119#usize :=
    UScalar.val_eq_imp _ _ (by rw [usize_add_wrap_eq 90#usize 29#usize (by decide)]; decide)
  have hdig0 :
      inst.digest hash (Array.to_slice (Array.make 6#usize [
        r1_wire.DOMAIN, AspisV2ProverPin8.f5w24_format.DOMAIN_TAG,
        Array.to_slice (Array.make 1#usize [0#u8]),
        Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (alloc.vec.Vec.len pub_bytes))),
        alloc.vec.Vec.deref pub_bytes, root_sl])) =
      Result.ok (semInitStateNK O (alloc.vec.Vec.deref pub_bytes) c1_root) := by
    rw [hO.1]
    congr 1
    unfold semInitStateNK keyBytes
    simp only [List.flatMap_cons, List.flatMap_nil, Array.val_to_slice, Array.make_val,
      List.append_nil, List.append_assoc, hroot_eq]
    have h0b : ProverRefine2.bytes [0#u8] = [0] := rfl
    have hlen_b : ProverRefine2.bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 (alloc.vec.Vec.len pub_bytes))).val =
        le32 (alloc.vec.Vec.deref pub_bytes).val.length := by
      have hcast : (UScalar.cast .U32 (alloc.vec.Vec.len pub_bytes)).val = pub_bytes.val.length :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change pub_bytes.val.length < 2 ^ 32; omega)
      rw [ProverRefine2.word_bytes, hcast, vec_deref_val_w]
    rw [h0b, hlen_b]
  unfold AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices
  simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic,
    eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add,
    eq_aspis_core_field_quintic_Quintic_mul,
    eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes,
    eq_f5w24_format_COLS, eq_f5w24_format_SEMANTIC_PREFIX_BYTES, eq_f5w24_format_parse_record_f5,
    eq_f5w24_verify_decode_f_slice, eq_f5w24_verify_read_rows,
    eq_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError,
    eq_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError,
    eq_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError,
    eq_r1_wire_DOMAIN]
  rw [hsem_sz, bind_ok, hlen_ne, ite_eq_right Bool.false_ne_true, hroot_ok, bind_ok, hpub, bind_ok]
  rw [show core.result.Result.map_err
      (AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError inst)
      (core.result.Result.Ok pub_bytes) () = Result.ok (core.result.Result.Ok pub_bytes) from rfl, bind_ok]
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) pub_bytes) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue pub_bytes) from rfl, bind_ok]
  dsimp only
  rw [bind_lift, bind_lift, bind_lift, bind_lift, bind_lift, hdig0, bind_ok, hrr_ok, prod_bind_ok]
  simp only [show core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := verifier.Error) (5619#usize, st81, run1)) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue (5619#usize, st81, run1)) from rfl, bind_ok]
  refine Eq.trans (show _ = (do
    let tail ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sem_prefix { start := 5619#usize }
    let r3 ← AspisV2Prover.f5w24_format.parse_record_f5 27#u8 tail
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      let i4 ← lift (Usize.wrapping_mul 4#usize AspisV2Prover.f5w24_format.COLS)
      let r4 ← AspisV2Prover.f5w24_verify.decode_f_slice val2 i4
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let i5 ← lift (Usize.wrapping_mul 3#usize AspisV2Prover.f5w24_format.COLS)
        let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Quintic) val3 { «end» := i5 }
        let (s5, _) ← core.slice.Slice.as_chunks 30#usize s4
        let r5 ← core.array.TryFromSharedArraySlice.try_from 3#usize s5
        let r6 ← core.result.Result.map_err
          (AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError inst) r5 ()
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf4 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let r7 ← AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub val4 alpha1 wide1
          let r8 ← core.result.Result.map_err
            (AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError inst) r7 ()
          let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf5 with
          | core.ops.control_flow.ControlFlow.Continue val5 =>
            let i6 ← lift (Usize.wrapping_mul 3#usize AspisV2Prover.f5w24_format.COLS)
            let i7 ← lift (Usize.wrapping_add i6 29#usize)
            let mask ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) val3 i7
            let q ← Array.index_usize wide1 11#usize
            let q1 ← Quintic.mul q val5
            let q2 ← Quintic.add mask q1
            let b ← core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic run1 q2
            if b then Result.ok (core.result.Result.Err verifier.Error.Semantic)
            else Result.ok (core.result.Result.Ok (alpha1, val3, st81))
          | core.ops.control_flow.ControlFlow.Break res_err =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame verifier.Error) res_err
        | core.ops.control_flow.ControlFlow.Break res_err =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame verifier.Error) res_err
      | core.ops.control_flow.ControlFlow.Break res_err =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame verifier.Error) res_err
    | core.ops.control_flow.ControlFlow.Break res_err =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame verifier.Error) res_err) from rfl) ?_
  rw [htail_ok, bind_ok, hparse27, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_lift]
  rw [h4cols, hdec_ok, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_lift]
  rw [h3cols, hs4_ok, bind_ok, hch_ok, prod_bind_ok, htry_ok, bind_ok]
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [htval_ok, bind_ok]
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_lift]
  rw [h90_29, h119_idx, bind_ok, hw11_idx, bind_ok, hq1_ok, bind_ok, hq2_ok, bind_ok,
    hne_false, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- General V2-PIN-8 refinement of `AspisV2ProverPin8.f5w24_verify.PreparedF5W24.from_proof`
(and `from_proof_with_slices`). -/
theorem from_proof_nk_refines {H_t : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H_t) (hash : H_t)
    (pub : PairForestTerminalStatement24)
    (buf2 : alloc.vec.Vec U8) (_hb2_len : buf2.val.length = 65372)
    (sem_b ood_b inact_b r0_b r1f_b fm_b r27_sl : Slice U8)
    (hsem_b_ok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2)
      { start := 16#usize, «end» := 8040#usize } = Result.ok sem_b)
    (hsem_b_l : sem_b.val.length = 8024)
    (hood_b_ok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2)
      { start := 8040#usize, «end» := 9840#usize } = Result.ok ood_b)
    (hinact_b_ok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2)
      { start := 9840#usize, «end» := 9880#usize } = Result.ok inact_b)
    (hr0_b_ok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2)
      { start := 9880#usize, «end» := 10120#usize } = Result.ok r0_b)
    (hr1f_b_ok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2)
      { start := 10120#usize, «end» := 10392#usize } = Result.ok r1f_b)
    (hfm_b_ok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2)
      { start := 10392#usize, «end» := 12952#usize } = Result.ok fm_b)
    (hr27_ok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sem_b
      { start := 5619#usize } = Result.ok r27_sl)
    (alpha_pt : Array Quintic 10#usize) (vals120 : alloc.vec.Vec Quintic) (st81 st131 st132 st192 st195 st199 st203 st223 : Block)
    (z0 z1 z2 : QuinticCirclePoint) (v_inact : Decic)
    (g1 : Array Decic 30#usize) (kappa : Quintic) (alpha0 alpha1 : Decic)
    (queries : Array U32 21#usize) (t5 t6 : TranscriptF5 H_t) (rho : Quintic) (claim0 : Decic)
    (hrs_ok : AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices inst pub none sem_b hash =
      Result.ok (core.result.Result.Ok (alpha_pt, vals120, st81)))
    (hood_ok : AspisV2Prover.f5w24_verify.sample_ood_f_simul inst st81 r27_sl hash =
      Result.ok (some (Array.make 3#usize [z0, z1, z2], st131)))
    (hvin_ok : Decic.from_le_bytes inact_b = Result.ok (some v_inact))
    (hst_new : TranscriptF5.new inst hash st131 transport.Variant.S2 = Result.ok { state := st132, hash })
    (hg1_ok : TranscriptF5.sample_affine_g inst { state := st132, hash } 30#u8 ood_b =
      Result.ok (g1, { state := st192, hash }))
    (hkap_ok : TranscriptF5.scalar_f inst { state := st192, hash } 31#u8 inact_b false =
      Result.ok (kappa, { state := st195, hash }))
    (ha0_ok : TranscriptF5.scalar_g inst { state := st195, hash } 32#u8 r0_b false =
      Result.ok (alpha0, { state := st199, hash }))
    (ha1_ok : TranscriptF5.scalar_g inst { state := st199, hash } 33#u8 r1f_b false =
      Result.ok (alpha1, { state := st203, hash }))
    (hq_ok : TranscriptF5.queries inst { state := st203, hash } 34#u8 fm_b =
      Result.ok (core.result.Result.Ok queries, t5))
    (hrho_ok : TranscriptF5.scalar_f inst t5 35#u8 (Array.to_slice (Std.Array.empty Std.U8)) false =
      Result.ok (rho, t6))
    (ht6_st : t6.state = st223)
    (hcl0_ok : AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted g1 (alloc.vec.Vec.deref vals120) ood_b v_inact kappa =
      Result.ok claim0) :
    ∃ arr_r0 arr_r1 : Array U8 32#usize,
      AspisV2ProverPin8.f5w24_verify.PreparedF5W24.from_proof inst pub (alloc.vec.Vec.deref buf2) hash (Array.repeat 30#usize Decic.ZERO) =
        Result.ok (core.result.Result.Ok
          { roots := Array.make 2#usize [arr_r0, arr_r1], kappa := kappa,
            alpha := Array.make 2#usize [alpha0, alpha1], rho := rho, queries := queries,
            point_alpha := alpha_pt, z := Array.make 3#usize [z0, z1, z2],
            claim := claim0, state := st223 }, g1) := by
  obtain ⟨root0_sl, _, hroot0_v, hroot0_l⟩ := slice_range_ok_nk sem_b 0#usize 32#usize (by decide) (by rw [hsem_b_l]; decide)
  have hroot0_to : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sem_b { «end» := 32#usize } = Result.ok root0_sl := by
    have hle : 32 ≤ sem_b.val.length := by rw [hsem_b_l]; decide
    have hroot0_v' : root0_sl.val = sem_b.val.take 32 := by simpa using hroot0_v
    have hv : root0_sl = Slice.from (sem_b.val.take 32) (by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) sem_b.property) :=
      Aeneas.Std.Slice.ext _ _ (hroot0_v'.trans (Slice.from_val _ _).symm)
    rw [hv]; simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, hle]
  obtain ⟨arr_r0, harr_r0_ok, _⟩ := try_from_array32_ok_nk root0_sl hroot0_l
  obtain ⟨root1_sl, hroot1_ok, _, hroot1_l⟩ := slice_range_ok_nk sem_b 57#usize 89#usize (by decide) (by rw [hsem_b_l]; decide)
  obtain ⟨arr_r1, harr_r1_ok, _⟩ := try_from_array32_ok_nk root1_sl hroot1_l
  have h_off_sem : f5w24_format.OFF_SEMANTIC = Result.ok 16#usize := semantic_start
  have h_sem_sz : f5w24_format.SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [f5w24_format.SEMANTIC_BYTES] using semantic_size
  have h_add_sem : Usize.wrapping_add 16#usize 8024#usize = 8040#usize :=
    UScalar.val_eq_imp _ _ (by rw [usize_add_wrap_eq 16#usize 8024#usize (by decide)]; decide)
  have h_m1 : Usize.wrapping_mul 4#usize f5w24_format.COLS = 120#usize :=
    UScalar.val_eq_imp _ _ (by unfold COLS; rw [usize_mul_wrap_eq 4#usize 30#usize (by decide)]; decide)
  have h_m2 : Usize.wrapping_mul 120#usize f5w24_format.F_BYTES = 2400#usize :=
    UScalar.val_eq_imp _ _ (by unfold F_BYTES; rw [usize_mul_wrap_eq 120#usize 20#usize (by decide)]; decide)
  have h_a1 : Usize.wrapping_add 5#usize 2400#usize = 2405#usize :=
    UScalar.val_eq_imp _ _ (by rw [usize_add_wrap_eq 5#usize 2400#usize (by decide)]; decide)
  have h_s1 : Usize.wrapping_sub 8024#usize 2405#usize = 5619#usize :=
    UScalar.val_eq_imp _ _ (by
      rw [Usize.wrapping_sub_val_eq]
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.size_def, UScalarTy.numBits, h])
  have h_off_ood : f5w24_format.OFF_OOD = Result.ok 8040#usize := ood_start
  have h_off_r0 : f5w24_format.OFF_ROUND0 = Result.ok 9880#usize := by
    simpa only [show UScalar.ofNatCore 9880 (usize_lt_pow_big _ (by decide)) = 9880#usize from rfl] using fmt_off_round0
  have h_off_inact : f5w24_format.OFF_INACTIVE = Result.ok 9840#usize := by
    have hr0 := h_off_r0
    unfold f5w24_format.OFF_ROUND0 f5w24_format.INACTIVE_BYTES f5w24_format.G_BYTES at hr0
    obtain ⟨v, hv, hadd⟩ := V2.Prover8.Term.bind_result hr0
    have hv' : v.val + 40 = 9880 := by
      change UScalar.add v 40#usize = Result.ok 9880#usize at hadd
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
      split at hadd
      · have := congrArg UScalar.val (Result.ok_injective hadd); simpa using this
      · simp [Result.ofOption] at hadd
    rw [hv]; exact congrArg Result.ok (UScalar.val_eq_imp v 9840#usize (by change v.val = 9840; omega))
  have h_off_fr : f5w24_format.OFF_FOLDED_ROOT = Result.ok 10120#usize := folded_start
  have h_off_fin : f5w24_format.OFF_FINAL = Result.ok 10392#usize := by
    simpa only [show UScalar.ofNatCore 10392 (usize_lt_pow_big _ (by decide)) = 10392#usize from rfl] using fmt_off_final
  have h_off_op : f5w24_format.OFF_OPENINGS = Result.ok 12952#usize := openings_start
  refine ⟨arr_r0, arr_r1, ?_⟩
  unfold AspisV2ProverPin8.f5w24_verify.PreparedF5W24.from_proof
    AspisV2ProverPin8.f5w24_verify.PreparedF5W24.from_proof_with_slices
  simp only [eq_aspis_core_field_decic_Decic_from_le_bytes, eq_f5w24_format_COLS,
    eq_f5w24_format_F_BYTES, eq_f5w24_format_OFF_FINAL, eq_f5w24_format_OFF_FOLDED_ROOT,
    eq_f5w24_format_OFF_INACTIVE, eq_f5w24_format_OFF_OOD, eq_f5w24_format_OFF_OPENINGS,
    eq_f5w24_format_OFF_ROUND0, eq_f5w24_format_OFF_SEMANTIC,
    eq_f5w24_format_SEMANTIC_PREFIX_BYTES, eq_f5w24_verify_TranscriptF5_new,
    eq_f5w24_verify_TranscriptF5_queries, eq_f5w24_verify_TranscriptF5_sample_affine_g,
    eq_f5w24_verify_TranscriptF5_scalar_f, eq_f5w24_verify_TranscriptF5_scalar_g,
    eq_f5w24_verify_batch_parts_and_horner_g_commuted, eq_f5w24_verify_sample_ood_f_simul]
  rw [h_off_sem, bind_ok, h_sem_sz, bind_ok, bind_lift, h_add_sem, hsem_b_ok, bind_ok,
    hrs_ok, bind_ok]
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) (alpha_pt, vals120, st81)) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue (alpha_pt, vals120, st81)) from rfl, bind_ok]
  refine Eq.trans (show _ = (do
    let i3 ← lift (Usize.wrapping_mul 4#usize f5w24_format.COLS)
    let i4 ← lift (Usize.wrapping_mul i3 f5w24_format.F_BYTES)
    let r27_len ← lift (Usize.wrapping_add 5#usize i4)
    let i5 ← lift (Usize.wrapping_sub 8024#usize r27_len)
    let r27 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sem_b { start := i5 }
    let o ← f5w24_verify.sample_ood_f_simul inst st81 r27 hash
    match o with
    | none => Result.ok (core.result.Result.Err verifier.Error.Semantic, Array.repeat 30#usize Decic.ZERO)
    | some v =>
      let (z_o, state1) := v
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sem_b { «end» := 32#usize }
      let r1 ← core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s
      let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r1
      let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) sem_b { start := 57#usize, «end» := 89#usize }
      let r2 ← core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s1
      let a1 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r2
      let i6 ← f5w24_format.OFF_OOD
      let i7 ← f5w24_format.OFF_INACTIVE
      let ood_bytes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i6, «end» := i7 }
      let i8 ← f5w24_format.OFF_ROUND0
      let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i7, «end» := i8 }
      let o1 ← Decic.from_le_bytes s2
      match o1 with
      | none => Result.ok (core.result.Result.Err verifier.Error.Parse, Array.repeat 30#usize Decic.ZERO)
      | some v1 =>
        let i9 ← f5w24_format.OFF_FOLDED_ROOT
        let round0 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i8, «end» := i9 }
        let i10 ← f5w24_format.OFF_FINAL
        let folded_and_r1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i9, «end» := i10 }
        let i11 ← f5w24_format.OFF_OPENINGS
        let final_message ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i10, «end» := i11 }
        let t_tr ← TranscriptF5.new inst hash state1 transport.Variant.S2
        let (g1_o, t1) ← TranscriptF5.sample_affine_g inst t_tr 30#u8 ood_bytes
        let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i7, «end» := i8 }
        let (kappa_o, t2) ← TranscriptF5.scalar_f inst t1 31#u8 s3 false
        let (alpha0_o, t3) ← TranscriptF5.scalar_g inst t2 32#u8 round0 false
        let (alpha1_o, t4) ← TranscriptF5.scalar_g inst t3 33#u8 folded_and_r1 false
        let (r3, t5_o) ← TranscriptF5.queries inst t4 34#u8 final_message
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let (rho_o, t6_o) ← TranscriptF5.scalar_f inst t5_o 35#u8 s4 false
          let s5 := alloc.vec.Vec.deref vals120
          let claim_o ← f5w24_verify.batch_parts_and_horner_g_commuted g1_o s5 ood_bytes v1 kappa_o
          Result.ok (core.result.Result.Ok
            { roots := Array.make 2#usize [a, a1], kappa := kappa_o, alpha := Array.make 2#usize [alpha0_o, alpha1_o],
              rho := rho_o, queries := val1, point_alpha := alpha_pt, z := z_o, claim := claim_o, state := t6_o.state }, g1_o)
        | core.ops.control_flow.ControlFlow.Break res_err =>
          let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            f5w24_verify.PreparedF5W24 (core.convert.FromSame verifier.Error) res_err
          Result.ok (r4, g1_o)) from rfl) ?_
  rw [bind_lift, h_m1, bind_lift, h_m2, bind_lift, h_a1, bind_lift, h_s1, hr27_ok, bind_ok, hood_ok, bind_ok]
  refine Eq.trans (show _ = (do
    let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sem_b { «end» := 32#usize }
    let r1 ← core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s
    let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r1
    let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) sem_b { start := 57#usize, «end» := 89#usize }
    let r2 ← core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s1
    let a1 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r2
    let i6 ← f5w24_format.OFF_OOD
    let i7 ← f5w24_format.OFF_INACTIVE
    let ood_bytes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i6, «end» := i7 }
    let i8 ← f5w24_format.OFF_ROUND0
    let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i7, «end» := i8 }
    let o1 ← Decic.from_le_bytes s2
    match o1 with
    | none => Result.ok (core.result.Result.Err verifier.Error.Parse, Array.repeat 30#usize Decic.ZERO)
    | some v1 =>
      let i9 ← f5w24_format.OFF_FOLDED_ROOT
      let round0 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i8, «end» := i9 }
      let i10 ← f5w24_format.OFF_FINAL
      let folded_and_r1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i9, «end» := i10 }
      let i11 ← f5w24_format.OFF_OPENINGS
      let final_message ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i10, «end» := i11 }
      let t_tr ← TranscriptF5.new inst hash st131 transport.Variant.S2
      let (g1_o, t1) ← TranscriptF5.sample_affine_g inst t_tr 30#u8 ood_bytes
      let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (alloc.vec.Vec.deref buf2) { start := i7, «end» := i8 }
      let (kappa_o, t2) ← TranscriptF5.scalar_f inst t1 31#u8 s3 false
      let (alpha0_o, t3) ← TranscriptF5.scalar_g inst t2 32#u8 round0 false
      let (alpha1_o, t4) ← TranscriptF5.scalar_g inst t3 33#u8 folded_and_r1 false
      let (r3, t5_o) ← TranscriptF5.queries inst t4 34#u8 final_message
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let (rho_o, t6_o) ← TranscriptF5.scalar_f inst t5_o 35#u8 s4 false
        let s5 := alloc.vec.Vec.deref vals120
        let claim_o ← f5w24_verify.batch_parts_and_horner_g_commuted g1_o s5 ood_bytes v1 kappa_o
        Result.ok (core.result.Result.Ok
          { roots := Array.make 2#usize [a, a1], kappa := kappa_o, alpha := Array.make 2#usize [alpha0_o, alpha1_o],
            rho := rho_o, queries := val1, point_alpha := alpha_pt, z := Array.make 3#usize [z0, z1, z2],
            claim := claim_o, state := t6_o.state }, g1_o)
      | core.ops.control_flow.ControlFlow.Break res_err =>
        let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          f5w24_verify.PreparedF5W24 (core.convert.FromSame verifier.Error) res_err
        Result.ok (r4, g1_o)) from rfl) ?_
  rw [hroot0_to, bind_ok, harr_r0_ok, bind_ok]
  simp only [core.result.Result.unwrap, bind_ok]
  rw [hroot1_ok, bind_ok, harr_r1_ok, bind_ok]
  simp only [core.result.Result.unwrap, bind_ok]
  rw [h_off_ood, bind_ok, h_off_inact, bind_ok, hood_b_ok, bind_ok, h_off_r0, bind_ok,
    hinact_b_ok, bind_ok, hvin_ok, bind_ok]
  dsimp only
  rw [h_off_fr, bind_ok, hr0_b_ok, bind_ok, h_off_fin, bind_ok, hr1f_b_ok, bind_ok,
    h_off_op, bind_ok, hfm_b_ok, bind_ok, hst_new, bind_ok, hg1_ok, prod_bind_ok,
    bind_ok, hkap_ok, prod_bind_ok, ha0_ok, prod_bind_ok, ha1_ok, prod_bind_ok,
    hq_ok, prod_bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_lift]
  rw [hrho_ok, prod_bind_ok, hcl0_ok, bind_ok, ht6_st]

#print axioms read_state_f5_with_slices_nk_refines
#print axioms from_proof_nk_refines

end V2.NKWallet.Arith
