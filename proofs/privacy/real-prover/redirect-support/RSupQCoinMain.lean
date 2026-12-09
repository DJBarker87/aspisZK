import RSupQCoinPrograms

/-!
# RSupQCoinMain — Second-Pass Oracle Coincidence & Strict Merkle Placement

Family-free and `WrapAspis`-free (imports ONLY `RSupQCoinPrograms` and below).

Proves the `ProverAspis` second-pass coincidence theorems on the same oracle `H`:
1. `one_tx_pack_verify_case_split` (exact 4-way case split on `verify_unobserved` after `pack = ok (Ok packed)`);
2. `verify_duplex_reads_prefix_of_pack` and `verify_duplex_reads_eq_pack_of_accept` (rows `33..39`, labels `193..199`);
3. `verify_reads_prefix_append_merkle` and `verify_reads_eq_pack_append_merkle_of_accept` (all `≤ 136` non-Merkle queries + strictly trailing Merkle placement).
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

/-! ## 1. Exact Length & Duplex-Count of Successful `finalSumcheckRoundsProg` -/

private theorem progReadPairs_len {Q A α : Type} (H : Q → A) (p : Program Q A α) :
    (progReadPairs H p).length = queries H p := by
  induction p with
  | done _ => rfl
  | ask q k ih => simp [progReadPairs, queries, ih]; omega

private theorem progAllQueries_mem_readPairs {Q A α : Type} (H : Q → A) (P : Q → Prop)
    (p : Program Q A α) (hall : progAllQueries H P p) :
    ∀ pr ∈ progReadPairs H p, P pr.1 := by
  induction p with
  | done _ => intro _ h; cases h
  | ask q k ih =>
    intro pr hpr
    simp only [progReadPairs, List.mem_cons] at hpr
    rcases hpr with rfl | hmem
    · exact hall.1
    · exact ih (H q) hall.2 pr hmem

private theorem scalarKProg_readPairs_len_and_D (st : TrData) (row : U8) (payload : Slice U8) (H : Hash)
    (hrow : 33 ≤ row.val ∧ row.val ≤ 39) (hlen : payload.val.length = 64) :
    (progReadPairs H (scalarKProg st row payload)).length = 3 ∧
    ((progReadPairs H (scalarKProg st row payload)).filter (fun pr => decide (isClassD pr.1))).length = 1 := by
  have h1 : (progReadPairs H (scalarKProg st row payload)).length = queries H (scalarKProg st row payload) :=
    progReadPairs_len H _
  have h2 : ((progReadPairs H (scalarKProg st row payload)).filter (fun pr => decide (isClassD pr.1))).length =
      progCountQueries H isClassD (scalarKProg st row payload) :=
    (progCountQueries_eq_filter_length H isClassD _).symm
  rw [h1, queries_scalarKProg, h2, progCountQueries_scalarKProg_D st row payload H hrow hlen]
  exact ⟨rfl, rfl⟩

private theorem finalSumcheckRoundsLoop1Prog_ok_len_and_D (i : U32) (H : Hash) :
    ∀ (rem : Nat) (s : Usize)
      (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (t : TrData)
      (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
      (out cert_out : alloc.vec.Vec U8),
      s.val + rem = 6 →
      evalProgram H (finalSumcheckRoundsLoop1Prog i rem s f t u out) = ok cert_out →
      (progReadPairs H (finalSumcheckRoundsLoop1Prog i rem s f t u out)).length = 3 * rem ∧
      ((progReadPairs H (finalSumcheckRoundsLoop1Prog i rem s f t u out)).filter
        (fun pr => decide (isClassD pr.1))).length = rem := by
  intro rem
  induction rem with
  | zero =>
    intro s f t u out cert_out _ _
    simp [finalSumcheckRoundsLoop1Prog, progReadPairs]
  | succ m ih =>
    intro s f t u out cert_out hs hev
    unfold finalSumcheckRoundsLoop1Prog at hev ⊢
    have hev0 := hev
    simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hev0
    obtain ⟨n, hn, hev1⟩ := res_bind_eq_ok hev0
    obtain ⟨st, hst, hev2⟩ := res_bind_eq_ok hev1
    obtain ⟨we, hwe, hev3⟩ := res_bind_eq_ok hev2
    obtain ⟨we1, hwe1, hev4⟩ := res_bind_eq_ok hev3
    obtain ⟨we2, hwe2, hev5⟩ := res_bind_eq_ok hev4
    obtain ⟨c2, hc2, hev6⟩ := res_bind_eq_ok hev5
    obtain ⟨a, ha, hev7⟩ := res_bind_eq_ok hev6
    obtain ⟨out1, hout1, hev8⟩ := res_bind_eq_ok hev7
    obtain ⟨a1, ha1, hev9⟩ := res_bind_eq_ok hev8
    obtain ⟨out2, hout2, hev10⟩ := res_bind_eq_ok hev9
    obtain ⟨s5, hs5, hev11⟩ := res_bind_eq_ok hev10
    obtain ⟨rt, hrt, hev12⟩ := res_bind_eq_ok hev11
    obtain ⟨nf1, hnf1, hev13⟩ := res_bind_eq_ok hev12
    obtain ⟨nu1, hnu1, hev14⟩ := res_bind_eq_ok hev13
    have hs'v : (Std.Usize.wrapping_add s 1#usize).val = s.val + 1 := by
      rw [pv_usize_wrapping_add_val platformWord_holds s 1#usize (by simp; omega)]; simp
    have hrow : 33 ≤ (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)).val ∧
        (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)).val ≤ 39 := by
      have hrr : verifier.candidate.one_tx.ROW_ROUND.val = 34 := by
        unfold verifier.candidate.one_tx.ROW_ROUND; decide
      have hc : (UScalar.cast .U8 s).val = s.val := by
        change (BitVec.setWidth 8 s.bv).toNat = s.val
        rw [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (show s.bv.toNat < 2 ^ 8 from Nat.lt_trans (show s.val < 6 by omega) (by decide))
      have hadd : (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)).val =
          (34 + s.val) % 256 := by
        rw [← hrr, ← hc]; exact BitVec.toNat_add _ _
      rw [hadd, Nat.mod_eq_of_lt (by omega)]; omega
    have hs5_len : s5.val.length = 64 := by
      have hm : (Std.Usize.wrapping_mul 64#usize s).val = 64 * s.val := by
        simpa using PlatformWord.usize_wrapping_mul_val 64#usize s (by simp; omega)
      have hhi : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 64#usize s) 64#usize).val = 64 * s.val + 64 := by
        rw [pv_usize_wrapping_add_val platformWord_holds _ 64#usize (by simp [hm]; omega), hm]; simp
      have hlen := vec_index_range_len out2 s5 _ _ hs5
      rw [hm, hhi] at hlen; omega
    obtain ⟨hsk_len, hsk_d⟩ := scalarKProg_readPairs_len_and_D t _ s5 H hrow hs5_len
    obtain ⟨hih_len, hih_d⟩ := ih (Std.Usize.wrapping_add s 1#usize) nf1 rt.2 nu1 out2 cert_out (by rw [hs'v]; omega) hev14
    rw [progReadPairs_progBindConstRes_ok H _ _ hn,
        progReadPairs_progBindConstRes_ok H _ _ hst,
        progReadPairs_progBindConstRes_ok H _ _ hwe,
        progReadPairs_progBindConstRes_ok H _ _ hwe1,
        progReadPairs_progBindConstRes_ok H _ _ hwe2,
        progReadPairs_progBindConstRes_ok H _ _ hc2,
        progReadPairs_progBindConstRes_ok H _ _ ha,
        progReadPairs_progBindConstRes_ok H _ _ hout1,
        progReadPairs_progBindConstRes_ok H _ _ ha1,
        progReadPairs_progBindConstRes_ok H _ _ hout2,
        progReadPairs_progBindConstRes_ok H _ _ hs5,
        progReadPairs_progBindRes_ok H _ _ hrt,
        progReadPairs_progBindConstRes_ok H _ _ hnf1,
        progReadPairs_progBindConstRes_ok H _ _ hnu1]
    simp only [List.length_append, List.filter_append]
    omega

theorem finalSumcheckRoundsProg_ok_len_and_D
    (H : Hash) (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31) (cert_out : alloc.vec.Vec U8)
    (hev : evalProgram H (finalSumcheckRoundsProg p claim rhs2 f relation query) = ok cert_out) :
    (progReadPairs H (finalSumcheckRoundsProg p claim rhs2 f relation query)).length = 21 ∧
    ((progReadPairs H (finalSumcheckRoundsProg p claim rhs2 f relation query)).filter
      (fun pr => decide (isClassD pr.1))).length = 7 := by
  unfold finalSumcheckRoundsProg at hev ⊢
  have hev0 := hev
  simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hev0
  obtain ⟨cb, hcb, hev1⟩ := res_bind_eq_ok hev0
  obtain ⟨pr, hpr, hev2⟩ := res_bind_eq_ok hev1
  obtain ⟨u1, hu1, hev3⟩ := res_bind_eq_ok hev2
  have hrc : 33 ≤ verifier.candidate.one_tx.ROW_CLAIMS.val ∧
      verifier.candidate.one_tx.ROW_CLAIMS.val ≤ 39 := by
    unfold verifier.candidate.one_tx.ROW_CLAIMS; decide
  have hslen : (Array.to_slice cb).val.length = 64 := by
    simp [Array.to_slice, cb.property]
  obtain ⟨hsk_len, hsk_d⟩ := scalarKProg_readPairs_len_and_D p.state _ (Array.to_slice cb) H hrc hslen
  obtain ⟨hl_len, hl_d⟩ := finalSumcheckRoundsLoop1Prog_ok_len_and_D
    (Std.U32.wrapping_shl 1#u32 30#u32) H 6 0#usize f pr.2 u1 (alloc.vec.Vec.new U8) cert_out (by simp) hev3
  rw [progReadPairs_progBindConstRes_ok H _ _ hcb,
      progReadPairs_progBindRes_ok H _ _ hpr,
      progReadPairs_progBindConstRes_ok H _ _ hu1]
  simp only [List.length_append, List.filter_append]
  omega

/-! ## 2. Master Case-Split Theorem (`one_tx_pack_verify_case_split`) -/

private theorem try_branch_continue_eq_ok {α ε : Type} {r : core.result.Result α ε} {a : α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r =
      ok (core.ops.control_flow.ControlFlow.Continue a)) :
    r = core.result.Result.Ok a := by
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have := res_ok_inj h; cases this; rfl
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have := res_ok_inj h; cases this

private theorem try_branch_break_eq_err {α ε : Type} {r : core.result.Result α ε}
    {res : core.result.Result Never ε}
    (h : core.result.Result.Insts.CoreOpsTry.branch r =
      ok (core.ops.control_flow.ControlFlow.Break res)) :
    ∃ e, r = core.result.Result.Err e ∧ res = core.result.Result.Err e := by
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have := res_ok_inj h; cases this
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have := res_ok_inj h; cases this; exact ⟨e, rfl, rfl⟩

/-- Helper: `progReadPairs` of `progBindRes p (fun x => .done ...)` equals `progReadPairs H p`. -/
private theorem progReadPairs_progBindRes_done {α β : Type} (H : Hash)
    (p : Program Bytes State (Result α)) (f : α → Result β) :
    progReadPairs H (progBindRes p (fun x => .done (f x))) = progReadPairs H p := by
  unfold progBindRes
  rw [progReadPairs_progBind]
  cases evalProgram H p with
  | ret a => simp [Result.match.ok, progReadPairs]
  | vis e k' =>
    obtain ⟨err, herr⟩ := result_vis_eq_fail e k'; rw [herr]
    simp [Result.match.fail, progReadPairs]
  | div => simp [Result.match.div, progReadPairs]

/-- Helper: `progReadPairs` of `progBindRes p k` where `k` only binds consts and ends in `.done`
(0 oracle queries in `k`) equals `progReadPairs H p`. -/
private theorem progReadPairs_progBindRes_zero {α β : Type} (H : Hash)
    (p : Program Bytes State (Result α)) (k : α → Program Bytes State (Result β))
    (hzero : ∀ a, evalProgram H p = ok a → progReadPairs H (k a) = []) :
    progReadPairs H (progBindRes p k) = progReadPairs H p := by
  unfold progBindRes
  rw [progReadPairs_progBind]
  cases h : evalProgram H p with
  | ret a => simp [Result.match.ok, hzero a h]
  | vis e k' =>
    obtain ⟨err, herr⟩ := result_vis_eq_fail e k'; rw [herr]
    simp [Result.match.fail, progReadPairs]
  | div => simp [Result.match.div, progReadPairs]

/-- **Master Exact 4-Way Case Split** for `one_tx.verify_unobserved` run on `packed` produced by
`one_tx.pack` on the same oracle `H`:

Decomposes `P := progReadPairs H (packProg pub proof) = Prep ++ Final` where:
- `Prep` has length `≤ 115`, every query satisfies `isPrepareQuery pub`, and `0` queries satisfy `isClassD`;
- `Final` has length `21`, every query satisfies `isFinalSumcheckQuery`, and exactly `7` queries
  satisfy `isClassD` (rows `33..39`, labels `193..199`).

Then `V := progReadPairs H (verifyProg pub (Vec.deref packed))` falls into one of 4 exact cases:
0. **Opaque `MAGIC != MAGIC` stop**: `parse_packed_shape` does not return `ok (Ok ())` (impossible if
   `CoreCmpPartialEqArray.ne PartialEqU8 (Array.to_slice format.MAGIC) format.MAGIC = ok false`);
   `V = []` (`0` queries), and `verify_unobserved ≠ ok (Ok ())`.
1. **Early `fold_sums` rejection (`val2.lhs1 != val2.rhs1`)**: `V = Prep` (strict prefix of `P`,
   `0` duplex frames, `0` Merkle queries), and `verify_unobserved = ok (Err Error.Query)`.
2. **`final_sumcheck_checks` non-acceptance**: `V = P` (all `≤ 136` non-Merkle queries and all `7`
   duplex frames match verbatim; `0` Merkle queries), and `verify_unobserved ≠ ok (Ok ())`.
3. **`merged_merkle` entered** (whether `verify_unobserved` returns `ok (Ok ())` or rejects in
   Merkle): `∃ M, V = P ++ M ∧ (∀ pr ∈ M, isMerkleQuery pr.1) ∧ M.length ≤ 1254`. -/
theorem one_tx_pack_verify_case_split
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (packed : alloc.vec.Vec U8)
    (hpack : verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H =
      ok (core.result.Result.Ok packed)) :
    ∃ (Prep Final : List (Bytes × State)),
      progReadPairs H (packProg pub proof) = Prep ++ Final ∧
      Prep.length ≤ 115 ∧
      (∀ pr ∈ Prep, isPrepareQuery pub pr.1) ∧
      Prep.filter (fun pr => decide (isClassD pr.1)) = [] ∧
      Final.length = 21 ∧
      (∀ pr ∈ Final, isFinalSumcheckQuery pr.1) ∧
      (Final.filter (fun pr => decide (isClassD pr.1))).length = 7 ∧
      (
        (verifier.candidate.one_tx.parse_packed_shape (alloc.vec.Vec.deref packed) ≠
            ok (core.result.Result.Ok ()) ∧
          progReadPairs H (verifyProg pub (alloc.vec.Vec.deref packed)) = [] ∧
          verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub (alloc.vec.Vec.deref packed) H ≠
            ok (core.result.Result.Ok ())) ∨
        (progReadPairs H (verifyProg pub (alloc.vec.Vec.deref packed)) = Prep ∧
          verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub (alloc.vec.Vec.deref packed) H =
            ok (core.result.Result.Err verifier.Error.Query)) ∨
        (progReadPairs H (verifyProg pub (alloc.vec.Vec.deref packed)) = Prep ++ Final ∧
          verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub (alloc.vec.Vec.deref packed) H ≠
            ok (core.result.Result.Ok ())) ∨
        (∃ M : List (Bytes × State),
          progReadPairs H (verifyProg pub (alloc.vec.Vec.deref packed)) = (Prep ++ Final) ++ M ∧
          (∀ pr ∈ M, isMerkleQuery pr.1) ∧
          M.length ≤ 1254)
      ) := by
  -- Step 1: Unpack `packProg pub proof` execution from `hpack`
  rw [← evalProgram_packProg pub proof H] at hpack
  unfold packProg at hpack ⊢
  have hp0 := hpack
  simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hp0
  obtain ⟨r_ps, hr_ps, hp1⟩ := res_bind_eq_ok hp0
  obtain ⟨cf_ps, hcf_ps, hp2⟩ := res_bind_eq_ok hp1
  cases cf_ps with
  | Break residual =>
    cases residual with
    | Ok inv => cases inv
    | Err e =>
      simp only [evalProgram, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_tc_eq, bind_ok] at hp2
      cases res_ok_inj hp2
  | Continue v_var =>
    have hr_ps_ok : r_ps = core.result.Result.Ok v_var := try_branch_continue_eq_ok hcf_ps
    subst hr_ps_ok
    -- Prove `v_var = transport.Variant.S2` from `parse_shape`
    have hvar_s2 : v_var = transport.Variant.S2 := by
      unfold verifier.candidate.parse_shape at hr_ps
      obtain ⟨_, _, h1⟩ := res_bind_eq_ok hr_ps
      split at h1
      · cases res_ok_inj h1
      · obtain ⟨_, _, h2⟩ := res_bind_eq_ok h1
        obtain ⟨_, _, h2'⟩ := res_bind_eq_ok h2
        obtain ⟨_, _, h3⟩ := res_bind_eq_ok h2'
        split at h3
        · cases res_ok_inj h3
        · obtain ⟨_, _, h4⟩ := res_bind_eq_ok h3
          obtain ⟨_, _, h5⟩ := res_bind_eq_ok h4
          split at h5
          · cases res_ok_inj h5
          · obtain ⟨_, _, h6⟩ := res_bind_eq_ok h5
            obtain ⟨_, _, h6'⟩ := res_bind_eq_ok h6
            obtain ⟨_, _, h7⟩ := res_bind_eq_ok h6'
            split at h7
            · cases res_ok_inj h7
            · cases res_ok_inj h7; rfl
    subst hvar_s2
    dsimp only at hp2
    simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hp2
    obtain ⟨r_cs, hr_cs, hp3⟩ := res_bind_eq_ok hp2
    obtain ⟨cf_cs, hcf_cs, hp4⟩ := res_bind_eq_ok hp3
    cases cf_cs with
    | Break residual =>
      cases residual with
      | Ok inv => cases inv
      | Err e =>
        simp only [evalProgram, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_tc_eq, bind_ok] at hp4
        cases res_ok_inj hp4
    | Continue _ =>
      have hr_cs_ok : r_cs = core.result.Result.Ok () := try_branch_continue_eq_ok hcf_cs
      subst hr_cs_ok
      dsimp only at hp4
      simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hp4
      set g0 := Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO
      obtain ⟨pr2, hpr2, hp5⟩ := res_bind_eq_ok hp4
      obtain ⟨rvec, hrvec, hp6⟩ := res_bind_eq_ok hp5
      obtain ⟨cfvec, hcfvec, hp7⟩ := res_bind_eq_ok hp6
      cases cfvec with
      | Break residual =>
        cases residual with
        | Ok inv => cases inv
        | Err e =>
          simp only [evalProgram, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, bind_tc_eq, bind_ok] at hp7
          cases res_ok_inj hp7
      | Continue val_vec =>
        have hrvec_ok : rvec = core.result.Result.Ok val_vec := try_branch_continue_eq_ok hcfvec
        subst hrvec_ok
        rcases val_vec with ⟨p_prep, claim_p, rhs2_p, f_p, rel_p, qry_p⟩
        dsimp only at hp7
        simp only [evalProgram_progBindRes] at hp7
        obtain ⟨cert_out, hcert_out, hpack_nodes⟩ := res_bind_eq_ok hp7
        simp only [evalProgram] at hpack_nodes
        -- Step 2: Unpack `finalSumcheckVectorsPost` to relate intermediates to `verify_hooked`
        have hrvec0 := hrvec
        unfold finalSumcheckVectorsPost at hrvec0
        obtain ⟨cf2, hcf2, hv1⟩ := res_bind_eq_ok hrvec0
        cases cf2 with
        | Break residual =>
          cases residual with | Ok inv => cases inv | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hv1
        | Continue val =>
          obtain ⟨r3, hr3, hv2⟩ := res_bind_eq_ok hv1
          obtain ⟨cf3, hcf3, hv3⟩ := res_bind_eq_ok hv2
          cases cf3 with
          | Break residual =>
            cases residual with | Ok inv => cases inv | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hv3
          | Continue val1 =>
            obtain ⟨i_op, hi_op, hv4⟩ := res_bind_eq_ok hv3
            obtain ⟨i_nd, hi_nd, hv5⟩ := res_bind_eq_ok hv4
            obtain ⟨openings, hopenings, hv6⟩ := res_bind_eq_ok hv5
            obtain ⟨r4, hr4, hv7⟩ := res_bind_eq_ok hv6
            obtain ⟨cf4, hcf4, hv8⟩ := res_bind_eq_ok hv7
            cases cf4 with
            | Break residual =>
              cases residual with | Ok inv => cases inv | Err e =>
                simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hv8
            | Continue val2 =>
              obtain ⟨r5, hr5, hv9⟩ := res_bind_eq_ok hv8
              obtain ⟨cf5, hcf5, hv10⟩ := res_bind_eq_ok hv9
              cases cf5 with
              | Break residual =>
                cases residual with | Ok inv => cases inv | Err e =>
                  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at hv10
              | Continue v_rel =>
                obtain ⟨we0, hwe0, hv11⟩ := res_bind_eq_ok hv10
                obtain ⟨r6, hr6, hv12⟩ := res_bind_eq_ok hv11
                obtain ⟨cf6, hcf6, hv13⟩ := res_bind_eq_ok hv12
                cases cf6 with
                | Break residual =>
                  cases residual with | Ok inv => cases inv | Err e =>
                    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at hv13
                | Continue val3 =>
                  obtain ⟨we1, hwe1, hv14⟩ := res_bind_eq_ok hv13
                  obtain ⟨r7, hr7, hv15⟩ := res_bind_eq_ok hv14
                  obtain ⟨cf7, hcf7, hv16⟩ := res_bind_eq_ok hv15
                  cases cf7 with
                  | Break residual =>
                    cases residual with | Ok inv => cases inv | Err e =>
                      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at hv16
                  | Continue val4 =>
                    obtain ⟨r8, _, hv17⟩ := res_bind_eq_ok hv16
                    obtain ⟨cf8, _, hv18⟩ := res_bind_eq_ok hv17
                    cases cf8 with
                    | Break residual =>
                      cases residual with | Ok inv => cases inv | Err e =>
                        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame] at hv18
                    | Continue val5 =>
                      obtain ⟨kp, _, hv19⟩ := res_bind_eq_ok hv18
                      obtain ⟨f1, hf1, hv20⟩ := res_bind_eq_ok hv19
                      obtain ⟨relation1, _, hv21⟩ := res_bind_eq_ok hv20
                      obtain ⟨r9, _, hv22⟩ := res_bind_eq_ok hv21
                      obtain ⟨cf9, _, hv23⟩ := res_bind_eq_ok hv22
                      cases cf9 with
                      | Break residual =>
                        cases residual with | Ok inv => cases inv | Err e =>
                          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at hv23
                      | Continue val6 =>
                        obtain ⟨r10, _, hv24⟩ := res_bind_eq_ok hv23
                        obtain ⟨cf10, _, hv25⟩ := res_bind_eq_ok hv24
                        cases cf10 with
                        | Break residual =>
                          cases residual with | Ok inv => cases inv | Err e =>
                            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                              core.convert.FromSame] at hv25
                        | Continue val7 =>
                          obtain ⟨⟨a_aw, val8⟩, _, hv26⟩ := res_bind_eq_ok hv25
                          simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hv26
                          obtain ⟨s2, _, hv27⟩ := res_bind_eq_ok hv26
                          have hvec_inj := res_ok_inj hv27
                          cases hvec_inj
                          -- `f_p.val.length = 64`
                          have hf1_len : f_p.val.length = 64 :=
                            final_sumcheck_vectors_loop0_len v_rel.final_message 64
                              (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact 64#usize)
                              f_p 0#usize (by simp) (by simp [alloc.vec.Vec.with_capacity]) hf1
                          -- Step 3: Exact byte layout of `packed` from `pack_nodes_layout`
                          obtain ⟨hproof_ge, hpacked_len, _, hpacked_slice8, hpacked_cert, hcert_len⟩ :=
                            pack_nodes_layout proof p_prep.queries (alloc.vec.Vec.deref cert_out) packed hpack_nodes
                          have hpacked_ge : 28359 ≤ (alloc.vec.Vec.deref packed).val.length := by
                            simp [alloc.vec.Vec.deref, hpacked_len]
                          have hslice8_deref :
                              (alloc.vec.Vec.deref packed).val.slice 8 28359 = proof.val.slice 8 28359 := by
                            simpa [alloc.vec.Vec.deref] using hpacked_slice8
                          -- Step 4: Compute `P = Prep ++ Final`
                          set Prep := progReadPairs H (preparePackedProg pub proof verifier.candidate.one_tx.Hook.NONE g0)
                          set Final := progReadPairs H (finalSumcheckRoundsProg p_prep claim_p val2.rhs2 f_p
                            (alloc.vec.Vec.deref rel_p) (alloc.vec.Vec.deref _))
                          have hP_eq :
                              progReadPairs H (progBindConstRes (verifier.candidate.parse_shape proof) fun r =>
                                progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r) fun cf =>
                                match cf with
                                | core.ops.control_flow.ControlFlow.Break residual =>
                                  .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                    (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual)
                                | core.ops.control_flow.ControlFlow.Continue _ =>
                                  progBindConstRes (verifier.candidate.canonical_scan proof) fun r1 =>
                                  progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r1) fun cf1 =>
                                  match cf1 with
                                  | core.ops.control_flow.ControlFlow.Break residual =>
                                    .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                      (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual)
                                  | core.ops.control_flow.ControlFlow.Continue _ =>
                                    progBindRes (preparePackedProg pub proof verifier.candidate.one_tx.Hook.NONE g0) fun pr2 =>
                                    progBindConstRes (finalSumcheckVectorsPost proof pr2.1 pr2.2) fun rvec =>
                                    progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch rvec) fun cfvec =>
                                    match cfvec with
                                    | core.ops.control_flow.ControlFlow.Break residual =>
                                      .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                        (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual)
                                    | core.ops.control_flow.ControlFlow.Continue val =>
                                      let (p, claim, rhs2, f, relation, query) := val
                                      progBindRes (finalSumcheckRoundsProg p claim rhs2 f
                                        (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query)) fun cert =>
                                      .done (verifier.candidate.one_tx.pack_nodes proof p.queries (alloc.vec.Vec.deref cert))) =
                              Prep ++ Final := by
                            rw [progReadPairs_progBindConstRes_ok H _ _ hr_ps,
                                progReadPairs_progBindConstRes_ok H _ _ hcf_ps,
                                progReadPairs_progBindConstRes_ok H _ _ hr_cs,
                                progReadPairs_progBindConstRes_ok H _ _ hcf_cs,
                                progReadPairs_progBindRes_ok H _ _ hpr2,
                                progReadPairs_progBindConstRes_ok H _ _ hrvec,
                                progReadPairs_progBindConstRes_ok H _ _ hcfvec,
                                progReadPairs_progBindRes_done]
                          -- Properties of `Prep` and `Final`
                          have hPrep_len : Prep.length ≤ 115 := by
                            rw [progReadPairs_len]; exact queries_preparePackedProg_le pub proof _ g0 H
                          have hPrep_all : ∀ pr ∈ Prep, isPrepareQuery pub pr.1 :=
                            progAllQueries_mem_readPairs H _ _
                              (progAllQueries_preparePackedProg pub proof _ g0 H)
                          have hPrep_noD : Prep.filter (fun pr => decide (isClassD pr.1)) = [] :=
                            progReadPairs_filter_eq_nil_of_disjoint H
                              (fun _ h => isPrepareQuery_disjoint_isClassD h) _
                              (progAllQueries_preparePackedProg pub proof _ g0 H)
                          obtain ⟨hFinal_len, hFinal_D⟩ :=
                            finalSumcheckRoundsProg_ok_len_and_D H p_prep claim_p val2.rhs2 f_p _ _ cert_out hcert_out
                          have hFinal_all : ∀ pr ∈ Final, isFinalSumcheckQuery pr.1 :=
                            progAllQueries_mem_readPairs H _ _
                              (progAllQueries_finalSumcheckRoundsProg p_prep claim_p val2.rhs2 f_p _ _ H)
                          refine ⟨Prep, Final, hP_eq, hPrep_len, hPrep_all, hPrep_noD,
                            hFinal_len, hFinal_all, hFinal_D, ?_⟩
                          -- Step 5: Trace `verifyProg pub (Vec.deref packed)` in lockstep!
                          by_cases hpps : verifier.candidate.one_tx.parse_packed_shape (alloc.vec.Vec.deref packed) =
                              ok (core.result.Result.Ok ())
                          · -- `parse_packed_shape` succeeded with `ok (Ok ())`!
                            have hcs_packed : verifier.candidate.canonical_scan (alloc.vec.Vec.deref packed) =
                                ok (core.result.Result.Ok ()) := by
                              rw [canonical_scan_eq_of_slice8 (alloc.vec.Vec.deref packed) proof
                                hpacked_ge hproof_ge hslice8_deref]
                              exact hr_cs
                            have hprep_prog_eq :
                                preparePackedProg pub (alloc.vec.Vec.deref packed) verifier.candidate.one_tx.Hook.NONE g0 =
                                preparePackedProg pub proof verifier.candidate.one_tx.Hook.NONE g0 :=
                              preparePackedProg_eq_of_slice8 pub (alloc.vec.Vec.deref packed) proof
                                verifier.candidate.one_tx.Hook.NONE g0 hpacked_ge hproof_ge hslice8_deref
                            have hopen_packed :
                                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
                                  (alloc.vec.Vec.deref packed) { start := i_op, «end» := i_nd } = ok openings := by
                              obtain ⟨_, _, _, _, _, _, ⟨op, hop, hopv⟩, ⟨nd, hnd, hndv⟩⟩ :=
                                compact_all_offsets_exact platformWord_holds
                              rw [hop] at hi_op; have := res_ok_inj hi_op; subst this
                              rw [hnd] at hi_nd; have := res_ok_inj hi_nd; subst this
                              rw [slice_index_range_eq_of_slice_eq (alloc.vec.Vec.deref packed) proof
                                (lo := 8) (hi := 28359) op nd (by omega) (by omega) (by omega)
                                hpacked_ge hproof_ge hslice8_deref]
                              exact hopenings
                            have hrel_packed :
                                verifier.candidate.one_tx.relation_view (alloc.vec.Vec.deref packed) = ok r5 := by
                              rw [relation_view_eq_of_slice8 (alloc.vec.Vec.deref packed) proof
                                hpacked_ge hproof_ge hslice8_deref]
                              exact hr5
                            have hhook_p : verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE
                                verifier.Phase.Parsed = ok () := rfl
                            have hhook_pr : verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE
                                verifier.Phase.Prepare = ok () := rfl
                            have hhook_q0 : verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE
                                (verifier.Phase.QueryPart 5#usize 0#u8) = ok () := rfl
                            have hhook_fin : verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE
                                verifier.Phase.Final = ok () := rfl
                            have hcf_pps : core.result.Result.Insts.CoreOpsTry.branch
                                (core.result.Result.Ok () : core.result.Result Unit verifier.Error) =
                                ok (core.ops.control_flow.ControlFlow.Continue ()) := rfl
                            -- Check `val2.lhs1 != val2.rhs1` (always `ok b_fold`)
                            have hb_total : ∃ b_fold,
                                core.cmp.PartialEq.ne.trait_default
                                  aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
                                  val2.lhs1 val2.rhs1 = ok b_fold := by
                              unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
                                aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
                                aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact.eq
                                aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
                                aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
                                aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
                              repeat (first | split | simp only [bind_tc_eq, bind_ok, std_bind_assoc] | exact ⟨_, rfl⟩)
                            obtain ⟨b_fold, hb_fold⟩ := hb_total
                            cases b_fold with
                            | true =>
                              -- Case 1: `val2.lhs1 != val2.rhs1` rejects with `Err Error.Query` at `Prep`
                              right; left
                              refine ⟨?_, ?_⟩
                              · unfold verifyProg
                                rw [progReadPairs_progBindConstRes_ok H _ _ hpps,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf_pps,
                                    progReadPairs_progBindConstRes_ok H _ _ hcs_packed,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf_pps,
                                    progReadPairs_progBindConstRes_ok H _ _ hhook_p]
                                dsimp only
                                rw [show Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO = g0 from rfl,
                                    hprep_prog_eq,
                                    progReadPairs_progBindRes_ok H _ _ hpr2,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf2,
                                    progReadPairs_progBindConstRes_ok H _ _ hhook_pr,
                                    progReadPairs_progBindConstRes_ok H _ _ hr3,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf3,
                                    progReadPairs_progBindConstRes_ok H _ _ hi_op,
                                    progReadPairs_progBindConstRes_ok H _ _ hi_nd,
                                    progReadPairs_progBindConstRes_ok H _ _ hopen_packed,
                                    progReadPairs_progBindConstRes_ok H _ _ hr4,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf4,
                                    progReadPairs_progBindConstRes_ok H _ _ hb_fold]
                                simp only [↓reduceIte, progReadPairs, List.append_nil]
                                rfl
                              · rw [← evalProgram_verifyProg]
                                unfold verifyProg
                                rw [evalProgram_progBindConstRes, hpps, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf_pps, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcs_packed, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf_pps, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hhook_p, bind_tc_eq, bind_ok]
                                dsimp only
                                rw [show Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO = g0 from rfl,
                                    evalProgram_progBindRes, hprep_prog_eq, hpr2, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf2, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hhook_pr, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hr3, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf3, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hi_op, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hi_nd, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hopen_packed, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hr4, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf4, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hb_fold, bind_tc_eq, bind_ok]
                                rfl
                            | false =>
                              -- `val2.lhs1 = val2.rhs1` — both enter `final_sumcheck_checks`!
                              obtain ⟨_, _, _, ⟨offCert, hoffCert, hoffCertv⟩, _⟩ :=
                                one_tx_format_offsets_exact platformWord_holds
                              have hcert_slice_ok :
                                  ∃ cert_s,
                                    core.slice.index.Slice.index
                                      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
                                      (alloc.vec.Vec.deref packed) { start := offCert } = ok cert_s ∧
                                    cert_s.val = cert_out.val := by
                                have hcond : offCert.val ≤ (alloc.vec.Vec.deref packed).length := by
                                  simp [alloc.vec.Vec.deref, Slice.length, hpacked_len, hoffCertv]
                                refine ⟨(alloc.vec.Vec.deref packed).drop offCert, ?_, ?_⟩
                                · simp [core.slice.index.Slice.index,
                                    core.slice.index.SliceIndexRangeFromUsizeSlice.index, hcond]
                                · have hdv : ((alloc.vec.Vec.deref packed).drop offCert).val =
                                      packed.val.drop 55431 := by
                                    simp [Slice.drop, alloc.vec.Vec.deref, hoffCertv]
                                  rw [hdv, hpacked_cert]
                                  simp [alloc.vec.Vec.deref]
                              obtain ⟨cert_s, hcert_s_ok, hcert_s_val⟩ := hcert_slice_ok
                              -- Final-sumcheck coincidence: `progReadPairs` of `finalSumcheckChecksProg` = `Final`!
                              have hfinal_coin :
                                  progReadPairs H (finalSumcheckChecksProg p_prep v_rel.final_message claim_p val2.rhs2
                                    val1 cert_s verifier.candidate.one_tx.Hook.NONE) = Final :=
                                final_sumcheck_checks_coincidence H p_prep v_rel.final_message claim_p val2.rhs2 f_p
                                  _ _ val1 cert_s verifier.candidate.one_tx.Hook.NONE cert_out
                                  (by omega) hcert_out hcert_s_val
                              -- Evaluate `finalSumcheckChecksProg` to split Case 2 vs Case 3
                              have hV_mid :
                                  progReadPairs H (verifyProg pub (alloc.vec.Vec.deref packed)) =
                                  Prep ++ progReadPairs H (
                                    progBindRes (finalSumcheckChecksProg p_prep v_rel.final_message claim_p val2.rhs2
                                      val1 cert_s verifier.candidate.one_tx.Hook.NONE) fun r8 =>
                                    progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r8) fun cf8 =>
                                    match cf8 with
                                    | core.ops.control_flow.ControlFlow.Break residual =>
                                      .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                        Unit (core.convert.FromSame verifier.Error) residual)
                                    | core.ops.control_flow.ControlFlow.Continue _ =>
                                      progBindConstRes (verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE
                                        verifier.Phase.Final) fun _ =>
                                      progBindConstRes compact.OFF_FOLDED_ROOT fun i3 =>
                                      progBindConstRes compact.OFF_ROUND1 fun i4 =>
                                      progBindConstRes (core.slice.index.Slice.index
                                        (core.slice.index.SliceIndexRangeUsizeSlice U8)
                                        (alloc.vec.Vec.deref packed) { start := i3, «end» := i4 }) fun s1 =>
                                      progBindConstRes (core.array.TryFromArrayCopySlice.try_from 32#usize
                                        core.marker.CopyU8 s1) fun r9 =>
                                      progBindConstRes (core.result.Result.unwrap core.fmt.DebugTryFromSliceError r9) fun folded_root =>
                                      progBindRes (mergedMerkleProg (alloc.vec.Vec.deref packed) p_prep folded_root) fun r10 =>
                                      progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r10) fun cf9 =>
                                      match cf9 with
                                      | core.ops.control_flow.ControlFlow.Break residual =>
                                        .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                          Unit (core.convert.FromSame verifier.Error) residual)
                                      | core.ops.control_flow.ControlFlow.Continue _ =>
                                        .done (do
                                          verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE
                                            (verifier.Phase.Merkle 0#usize)
                                          ok (core.result.Result.Ok ()))) := by
                                unfold verifyProg
                                rw [progReadPairs_progBindConstRes_ok H _ _ hpps,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf_pps,
                                    progReadPairs_progBindConstRes_ok H _ _ hcs_packed,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf_pps,
                                    progReadPairs_progBindConstRes_ok H _ _ hhook_p]
                                dsimp only
                                rw [show Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO = g0 from rfl,
                                    hprep_prog_eq,
                                    progReadPairs_progBindRes_ok H _ _ hpr2,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf2,
                                    progReadPairs_progBindConstRes_ok H _ _ hhook_pr,
                                    progReadPairs_progBindConstRes_ok H _ _ hr3,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf3,
                                    progReadPairs_progBindConstRes_ok H _ _ hi_op,
                                    progReadPairs_progBindConstRes_ok H _ _ hi_nd,
                                    progReadPairs_progBindConstRes_ok H _ _ hopen_packed,
                                    progReadPairs_progBindConstRes_ok H _ _ hr4,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf4,
                                    progReadPairs_progBindConstRes_ok H _ _ hb_fold]
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                rw [progReadPairs_progBindConstRes_ok H _ _ hrel_packed,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf5,
                                    progReadPairs_progBindConstRes_ok H _ _ hwe0,
                                    progReadPairs_progBindConstRes_ok H _ _ hr6,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf6,
                                    progReadPairs_progBindConstRes_ok H _ _ hwe1,
                                    progReadPairs_progBindConstRes_ok H _ _ hr7,
                                    progReadPairs_progBindConstRes_ok H _ _ hcf7,
                                    progReadPairs_progBindConstRes_ok H _ _ hhook_q0,
                                    progReadPairs_progBindConstRes_ok H _ _ hoffCert,
                                    progReadPairs_progBindConstRes_ok H _ _ hcert_s_ok]
                                congr 2
                              have hV_eval_mid :
                                  verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub
                                    (alloc.vec.Vec.deref packed) H =
                                  evalProgram H (
                                    progBindRes (finalSumcheckChecksProg p_prep v_rel.final_message claim_p val2.rhs2
                                      val1 cert_s verifier.candidate.one_tx.Hook.NONE) fun r8 =>
                                    progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r8) fun cf8 =>
                                    match cf8 with
                                    | core.ops.control_flow.ControlFlow.Break residual =>
                                      .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                        Unit (core.convert.FromSame verifier.Error) residual)
                                    | core.ops.control_flow.ControlFlow.Continue _ =>
                                      progBindConstRes (verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE
                                        verifier.Phase.Final) fun _ =>
                                      progBindConstRes compact.OFF_FOLDED_ROOT fun i3 =>
                                      progBindConstRes compact.OFF_ROUND1 fun i4 =>
                                      progBindConstRes (core.slice.index.Slice.index
                                        (core.slice.index.SliceIndexRangeUsizeSlice U8)
                                        (alloc.vec.Vec.deref packed) { start := i3, «end» := i4 }) fun s1 =>
                                      progBindConstRes (core.array.TryFromArrayCopySlice.try_from 32#usize
                                        core.marker.CopyU8 s1) fun r9 =>
                                      progBindConstRes (core.result.Result.unwrap core.fmt.DebugTryFromSliceError r9) fun folded_root =>
                                      progBindRes (mergedMerkleProg (alloc.vec.Vec.deref packed) p_prep folded_root) fun r10 =>
                                      progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r10) fun cf9 =>
                                      match cf9 with
                                      | core.ops.control_flow.ControlFlow.Break residual =>
                                        .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                          Unit (core.convert.FromSame verifier.Error) residual)
                                      | core.ops.control_flow.ControlFlow.Continue _ =>
                                        .done (do
                                          verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE
                                            (verifier.Phase.Merkle 0#usize)
                                          ok (core.result.Result.Ok ()))) := by
                                rw [← evalProgram_verifyProg]
                                unfold verifyProg
                                rw [evalProgram_progBindConstRes, hpps, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf_pps, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcs_packed, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf_pps, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hhook_p, bind_tc_eq, bind_ok]
                                dsimp only
                                rw [show Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO = g0 from rfl,
                                    evalProgram_progBindRes, hprep_prog_eq, hpr2, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf2, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hhook_pr, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hr3, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf3, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hi_op, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hi_nd, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hopen_packed, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hr4, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf4, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hb_fold, bind_tc_eq, bind_ok]
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                rw [evalProgram_progBindConstRes, hrel_packed, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf5, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hwe0, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hr6, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf6, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hwe1, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hr7, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcf7, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hhook_q0, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hoffCert, bind_tc_eq, bind_ok,
                                    evalProgram_progBindConstRes, hcert_s_ok, bind_tc_eq, bind_ok]
                                congr 1
                              cases hfsc : evalProgram H (finalSumcheckChecksProg p_prep v_rel.final_message
                                  claim_p val2.rhs2 val1 cert_s verifier.candidate.one_tx.Hook.NONE) with
                              | vis e k' =>
                                -- Case 2 (fail during final_sumcheck_checks tail)
                                right; right; left
                                obtain ⟨err, herr⟩ := result_vis_eq_fail e k'
                                refine ⟨?_, ?_⟩
                                · rw [hV_mid]; unfold progBindRes
                                  rw [progReadPairs_progBind, hfsc, herr]
                                  simp [Result.match.fail, progReadPairs, hfinal_coin]
                                · rw [hV_eval_mid, evalProgram_progBindRes, hfsc, herr, bind_tc_eq, bind_fail]
                                  intro hcontra
                                  have hne := congrArg Result.match hcontra
                                  simp [Result.match.fail, Result.match.ok] at hne
                              | div =>
                                -- Case 2 (div during final_sumcheck_checks tail)
                                right; right; left
                                refine ⟨?_, ?_⟩
                                · rw [hV_mid]; unfold progBindRes
                                  rw [progReadPairs_progBind, hfsc]
                                  simp [Result.match.div, progReadPairs, hfinal_coin]
                                · rw [hV_eval_mid, evalProgram_progBindRes, hfsc, bind_tc_eq, bind_div]
                                  intro hcontra
                                  have hne := congrArg Result.match hcontra
                                  simp [Result.match.div, Result.match.ok] at hne
                              | ret r8 =>
                                cases r8 with
                                | Err e8 =>
                                  -- Case 2: `final_sumcheck_checks` returned `Err e8`
                                  right; right; left
                                  have hcf8 : core.result.Result.Insts.CoreOpsTry.branch
                                      (core.result.Result.Err e8 : core.result.Result Unit verifier.Error) =
                                      ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e8)) := rfl
                                  refine ⟨?_, ?_⟩
                                  · rw [hV_mid, progReadPairs_progBindRes_ok H _ _ hfsc,
                                      progReadPairs_progBindConstRes_ok H _ _ hcf8, hfinal_coin]
                                    simp [progReadPairs]
                                  · rw [hV_eval_mid, evalProgram_progBindRes, hfsc, bind_tc_eq, bind_ok,
                                      evalProgram_progBindConstRes, hcf8, bind_tc_eq, bind_ok]
                                    simp [evalProgram,
                                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                      core.convert.FromSame]
                                | Ok u8 =>
                                  -- `final_sumcheck_checks` returned `Ok ()`, now extract `folded_root` and enter `merged_merkle`
                                  cases u8
                                  rw [progReadPairs_progBindRes_ok H _ _ hfsc, hfinal_coin,
                                      progReadPairs_progBindConstRes_ok H _ _ hcf_pps,
                                      progReadPairs_progBindConstRes_ok H _ _ hhook_fin] at hV_mid
                                  -- Check whether pure `folded_root` extraction succeeds (`ok folded_root`) or fails/diverges
                                  -- First get exact offsets `OFF_FOLDED_ROOT`, `OFF_ROUND1`
                                  obtain ⟨_, _, _, ⟨fr_lo, hfr_lo, hfr_lov⟩, ⟨fr_hi, hfr_hi, hfr_hiv⟩, _, _, _⟩ :=
                                    compact_all_offsets_exact platformWord_holds
                                  rw [progReadPairs_progBindConstRes_ok H _ _ hfr_lo,
                                      progReadPairs_progBindConstRes_ok H _ _ hfr_hi] at hV_mid
                                  have hs1_ex : ∃ s1,
                                      core.slice.index.Slice.index
                                        (core.slice.index.SliceIndexRangeUsizeSlice U8)
                                        (alloc.vec.Vec.deref packed)
                                        { start := fr_lo, «end» := fr_hi } = ok s1 := by
                                    obtain ⟨s1, hs1, _⟩ := slice_index_range_ok_of_bounds
                                      (alloc.vec.Vec.deref packed) fr_lo fr_hi
                                      (by omega) (by rw [hfr_hiv]; omega)
                                    exact ⟨s1, hs1⟩
                                  obtain ⟨s1_fr, hs1_fr⟩ := hs1_ex
                                  rw [progReadPairs_progBindConstRes_ok H _ _ hs1_fr] at hV_mid
                                  -- Case split on `try_from` + `unwrap`
                                  cases hr9 : core.array.TryFromArrayCopySlice.try_from 32#usize
                                      core.marker.CopyU8 s1_fr with
                                  | vis e k' =>
                                    right; right; right
                                    obtain ⟨err, herr⟩ := result_vis_eq_fail e k'
                                    refine ⟨[], ?_, (fun _ h => by cases h), Nat.zero_le _⟩
                                    rw [hV_mid]; unfold progBindConstRes progBindRes
                                    rw [progReadPairs_progBind, hr9, herr]
                                    simp [evalProgram, Result.match.fail, progReadPairs]
                                  | div =>
                                    right; right; right
                                    refine ⟨[], ?_, (fun _ h => by cases h), Nat.zero_le _⟩
                                    rw [hV_mid]; unfold progBindConstRes progBindRes
                                    rw [progReadPairs_progBind, hr9]
                                    simp [evalProgram, Result.match.div, progReadPairs]
                                  | ret r9 =>
                                    rw [progReadPairs_progBindConstRes_ok H _ _ hr9] at hV_mid
                                    cases hfr_unw : core.result.Result.unwrap core.fmt.DebugTryFromSliceError r9 with
                                    | vis e k' =>
                                      right; right; right
                                      obtain ⟨err, herr⟩ := result_vis_eq_fail e k'
                                      refine ⟨[], ?_, (fun _ h => by cases h), Nat.zero_le _⟩
                                      rw [hV_mid]; unfold progBindConstRes progBindRes
                                      rw [progReadPairs_progBind, hfr_unw, herr]
                                      simp [evalProgram, Result.match.fail, progReadPairs]
                                    | div =>
                                      right; right; right
                                      refine ⟨[], ?_, (fun _ h => by cases h), Nat.zero_le _⟩
                                      rw [hV_mid]; unfold progBindConstRes progBindRes
                                      rw [progReadPairs_progBind, hfr_unw]
                                      simp [evalProgram, Result.match.div, progReadPairs]
                                    | ret folded_root =>
                                      -- Case 3: `mergedMerkleProg` entered!
                                      right; right; right
                                      rw [progReadPairs_progBindConstRes_ok H _ _ hfr_unw] at hV_mid
                                      have hmerkle_tail :
                                          progReadPairs H (progBindRes
                                            (mergedMerkleProg (alloc.vec.Vec.deref packed) p_prep folded_root)
                                            (fun r10 => progBindConstRes
                                              (core.result.Result.Insts.CoreOpsTry.branch r10) fun cf9 =>
                                              match cf9 with
                                              | core.ops.control_flow.ControlFlow.Break residual =>
                                                .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                                  Unit (core.convert.FromSame verifier.Error) residual)
                                              | core.ops.control_flow.ControlFlow.Continue _ =>
                                                .done (do
                                                  verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE
                                                    (verifier.Phase.Merkle 0#usize)
                                                  ok (core.result.Result.Ok ())))) =
                                          progReadPairs H (mergedMerkleProg (alloc.vec.Vec.deref packed) p_prep folded_root) := by
                                        refine progReadPairs_progBindRes_zero H _ _ fun r10 _ => ?_
                                        cases r10 with
                                        | Ok u =>
                                          have hb : core.result.Result.Insts.CoreOpsTry.branch
                                              (core.result.Result.Ok u : core.result.Result Unit verifier.Error) =
                                              ok (core.ops.control_flow.ControlFlow.Continue u) := rfl
                                          rw [progReadPairs_progBindConstRes_ok H _ _ hb]; rfl
                                        | Err e =>
                                          have hb : core.result.Result.Insts.CoreOpsTry.branch
                                              (core.result.Result.Err e : core.result.Result Unit verifier.Error) =
                                              ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := rfl
                                          rw [progReadPairs_progBindConstRes_ok H _ _ hb]; rfl
                                      rw [hmerkle_tail] at hV_mid
                                      refine ⟨progReadPairs H (mergedMerkleProg (alloc.vec.Vec.deref packed) p_prep folded_root),
                                        by rw [hV_mid, List.append_assoc],
                                        progAllQueries_mem_readPairs H _ _
                                          (progAllQueries_mergedMerkleProg _ p_prep folded_root H),
                                        by rw [progReadPairs_len]; exact queries_mergedMerkleProg_le _ p_prep folded_root H⟩
                          · -- Case 0: `parse_packed_shape` did NOT return `ok (Ok ())`
                            left
                            refine ⟨hpps, ?_, ?_⟩
                            · unfold verifyProg
                              unfold progBindConstRes progBindRes
                              rw [progReadPairs_progBind]
                              cases hpps_v : verifier.candidate.one_tx.parse_packed_shape (alloc.vec.Vec.deref packed) with
                              | vis e k' =>
                                obtain ⟨err, herr⟩ := result_vis_eq_fail e k'; rw [herr]
                                simp [evalProgram, Result.match.fail, progReadPairs]
                              | div => simp [evalProgram, Result.match.div, progReadPairs]
                              | ret r_p =>
                                cases r_p with
                                | Ok u => cases u; exact absurd hpps_v hpps
                                | Err e =>
                                  have hbr : core.result.Result.Insts.CoreOpsTry.branch
                                      (core.result.Result.Err e : core.result.Result Unit verifier.Error) =
                                      ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := rfl
                                  simp only [evalProgram, Result.match.ok, progReadPairs, List.nil_append,
                                    progReadPairs_progBind, hbr]
                            · rw [← evalProgram_verifyProg]
                              unfold verifyProg
                              simp only [evalProgram_progBindConstRes]
                              cases hpps_v : verifier.candidate.one_tx.parse_packed_shape (alloc.vec.Vec.deref packed) with
                              | vis e k' =>
                                obtain ⟨err, herr⟩ := result_vis_eq_fail e k'; rw [herr, bind_tc_eq, bind_fail]
                                intro hcontra
                                have hne := congrArg Result.match hcontra
                                simp [Result.match.fail, Result.match.ok] at hne
                              | div =>
                                rw [bind_tc_eq, bind_div]
                                intro hcontra
                                have hne := congrArg Result.match hcontra
                                simp [Result.match.div, Result.match.ok] at hne
                              | ret r_p =>
                                cases r_p with
                                | Ok u => cases u; exact absurd hpps_v hpps
                                | Err e =>
                                  simp only [bind_tc_eq, bind_ok, evalProgram_progBindConstRes,
                                    core.result.Result.Insts.CoreOpsTry.branch, evalProgram,
                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                    core.convert.FromSame]
                                  intro hcontra; cases res_ok_inj hcontra

/-! ## 3. Deliverable (1): Seven Duplex Frames Coincidence (Rows `33..39`, Labels `193..199`) -/

/-- **Deliverable (1a) — Unconditional Duplex Prefix**:
on the same oracle `H`, for every input where `one_tx.pack` returns `ok (Ok packed)`, the rows-`33..39`
duplex queries made by `verifyProg` on `packed` form a prefix (either empty on early reject or all 7)
of `packProg`'s 7 duplex queries (same bytes, same order, same answers). Zero extra hypotheses. -/
theorem verify_duplex_reads_prefix_of_pack
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (packed : alloc.vec.Vec U8)
    (hpack : verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H =
      ok (core.result.Result.Ok packed)) :
    (progReadPairs H (verifyProg pub (alloc.vec.Vec.deref packed))).filter
      (fun pr => decide (isClassD pr.1)) <+:
    (progReadPairs H (packProg pub proof)).filter
      (fun pr => decide (isClassD pr.1)) ∧
    ((progReadPairs H (packProg pub proof)).filter
      (fun pr => decide (isClassD pr.1))).length = 7 := by
  obtain ⟨Prep, Final, hP, _, _, hPrep_noD, _, _, hFinal_D, hcases⟩ :=
    one_tx_pack_verify_case_split H pub proof packed hpack
  have hP_D : (progReadPairs H (packProg pub proof)).filter (fun pr => decide (isClassD pr.1)) =
      Final.filter (fun pr => decide (isClassD pr.1)) := by
    rw [hP, List.filter_append, hPrep_noD, List.nil_append]
  refine ⟨?_, by rw [hP_D, hFinal_D]⟩
  rcases hcases with ⟨_, hV, _⟩ | ⟨hV, _⟩ | ⟨hV, _⟩ | ⟨M, hV, hM_merkle, _⟩
  · rw [hV]; exact List.nil_prefix
  · rw [hV, hPrep_noD]; exact List.nil_prefix
  · rw [hV, ← hP]
  · have hM_noD : M.filter (fun pr => decide (isClassD pr.1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro pr hpr
      simp only [decide_eq_true_eq]
      exact fun hD => isClassD_disjoint_isMerkleQuery hD (hM_merkle pr hpr)
    rw [hV, List.filter_append, hM_noD, List.append_nil, ← hP]

/-- **Deliverable (1b) — Exact 7-Duplex-Frame Coincidence on Acceptance**:
on the same oracle `H`, for every input where `one_tx.pack` returns `ok (Ok packed)` and
`one_tx.verify_unobserved` returns `ok (Ok ())`, the rows-`33..39` duplex read list of `verifyProg`
is **identical** to `packProg`'s 7 duplex reads (same query bytes, same order, same oracle answers).
Zero extra hypotheses. -/
theorem verify_duplex_reads_eq_pack_of_accept
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (packed : alloc.vec.Vec U8)
    (hpack : verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H =
      ok (core.result.Result.Ok packed))
    (hver : verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub
      (alloc.vec.Vec.deref packed) H = ok (core.result.Result.Ok ())) :
    (progReadPairs H (verifyProg pub (alloc.vec.Vec.deref packed))).filter
      (fun pr => decide (isClassD pr.1)) =
    (progReadPairs H (packProg pub proof)).filter
      (fun pr => decide (isClassD pr.1)) ∧
    ((progReadPairs H (packProg pub proof)).filter
      (fun pr => decide (isClassD pr.1))).length = 7 := by
  obtain ⟨Prep, Final, hP, _, _, hPrep_noD, _, _, hFinal_D, hcases⟩ :=
    one_tx_pack_verify_case_split H pub proof packed hpack
  have hP_D : (progReadPairs H (packProg pub proof)).filter (fun pr => decide (isClassD pr.1)) =
      Final.filter (fun pr => decide (isClassD pr.1)) := by
    rw [hP, List.filter_append, hPrep_noD, List.nil_append]
  rcases hcases with ⟨_, _, hne⟩ | ⟨_, herr⟩ | ⟨_, hne⟩ | ⟨M, hV, hM_merkle, _⟩
  · exact absurd hver hne
  · rw [hver] at herr; cases res_ok_inj herr
  · exact absurd hver hne
  · have hM_noD : M.filter (fun pr => decide (isClassD pr.1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro pr hpr
      simp only [decide_eq_true_eq]
      exact fun hD => isClassD_disjoint_isMerkleQuery hD (hM_merkle pr hpr)
    rw [hV, List.filter_append, hM_noD, List.append_nil, ← hP]
    exact ⟨rfl, by rw [hP_D, hFinal_D]⟩

/-! ## 4. Deliverable (2): Stronger Form — All 136 Non-Merkle Queries & Strictly Trailing Merkle -/

/-- **Deliverable (2a) — Unconditional Prefix + Strictly Trailing Merkle**:
on the same oracle `H`, for every input where `one_tx.pack` returns `ok (Ok packed)`, the full
chronological read list of `verifyProg` decomposes as `V_nm ++ M` where:
- `V_nm` is a prefix of `progReadPairs H (packProg pub proof)` (same bytes, same order, same answers),
- every query in `M` is a Merkle query (`isMerkleQuery`, i.e., salted leaf `L` or binary node `N`),
- `M.length ≤ 1,254`, and `M` is strictly trailing (zero interleaving; `M = []` unless `V_nm = P`).
Zero extra hypotheses. -/
theorem verify_reads_prefix_append_merkle
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (packed : alloc.vec.Vec U8)
    (hpack : verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H =
      ok (core.result.Result.Ok packed)) :
    ∃ (V_nm M : List (Bytes × State)),
      progReadPairs H (verifyProg pub (alloc.vec.Vec.deref packed)) = V_nm ++ M ∧
      V_nm <+: progReadPairs H (packProg pub proof) ∧
      (∀ pr ∈ M, isMerkleQuery pr.1) ∧
      M.length ≤ 1254 ∧
      (M ≠ [] → V_nm = progReadPairs H (packProg pub proof)) := by
  obtain ⟨Prep, Final, hP, _, _, _, _, _, _, hcases⟩ :=
    one_tx_pack_verify_case_split H pub proof packed hpack
  rcases hcases with ⟨_, hV, _⟩ | ⟨hV, _⟩ | ⟨hV, _⟩ | ⟨M, hV, hM_merkle, hM_len⟩
  · exact ⟨[], [], by simp [hV], List.nil_prefix, (fun _ h => by cases h), Nat.zero_le _, fun h => absurd rfl h⟩
  · exact ⟨Prep, [], by simp [hV], by rw [hP]; exact ⟨Final, rfl⟩,
      (fun _ h => by cases h), Nat.zero_le _, fun h => absurd rfl h⟩
  · exact ⟨Prep ++ Final, [], by simp [hV], by rw [hP],
      (fun _ h => by cases h), Nat.zero_le _, fun h => absurd rfl h⟩
  · exact ⟨Prep ++ Final, M, hV, by rw [hP],
      hM_merkle, hM_len, fun _ => hP.symm⟩

/-- **Deliverable (2b) — Exact Full 136-Query Coincidence + Strictly Trailing Merkle on Acceptance**:
on the same oracle `H`, for every input where `one_tx.pack` returns `ok (Ok packed)` and
`one_tx.verify_unobserved` returns `ok (Ok ())`, `verifyProg`'s read list is **literally**
`packProg`'s read list (`≤ 136` non-Merkle queries: 1 init, 34 chained absorbs, 94 squeeze/advance,
7 duplex frames — same bytes, same order, same answers) followed strictly by Merkle queries `M`
(`L` or `N`, length `≤ 1,254`, zero interleaving). Zero extra hypotheses. -/
theorem verify_reads_eq_pack_append_merkle_of_accept
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (packed : alloc.vec.Vec U8)
    (hpack : verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H =
      ok (core.result.Result.Ok packed))
    (hver : verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub
      (alloc.vec.Vec.deref packed) H = ok (core.result.Result.Ok ())) :
    ∃ M : List (Bytes × State),
      progReadPairs H (verifyProg pub (alloc.vec.Vec.deref packed)) =
        progReadPairs H (packProg pub proof) ++ M ∧
      (∀ pr ∈ M, isMerkleQuery pr.1) ∧
      M.length ≤ 1254 := by
  obtain ⟨Prep, Final, hP, _, _, _, _, _, _, hcases⟩ :=
    one_tx_pack_verify_case_split H pub proof packed hpack
  rcases hcases with ⟨_, _, hne⟩ | ⟨_, herr⟩ | ⟨_, hne⟩ | ⟨M, hV, hM_merkle, hM_len⟩
  · exact absurd hver hne
  · rw [hver] at herr; cases res_ok_inj herr
  · exact absurd hver hne
  · exact ⟨M, by rw [hV, ← hP], hM_merkle, hM_len⟩


end PTOP.R2L.Fix32Core
end
