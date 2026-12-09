import CpRowsPrepare

/-! # Restated Verifier-Bridge Theorems With Derivable & Over-Broad Rows Eliminated

Restates all headline theorems of `CpVerifMain` with:
1. Five custom `PA*` hypotheses **removed and replaced by already-adopted prover rows**
   (`OWNER-APPROVAL-LIST.md`):
   - `PATryReserveExactContents` → **`PTOP.R2L.C.StdVecTryReserveExactContents`** (Adopted A7-2)
   - `PAArrayMap` → **`AspisContracts.CoreArraySliceOps.arrayMapProver`** (Adopted A-1)
   - `PARangeClone` → **`Pin3Con.StdRangeCloneUsizeTotal`** (Adopted A7-3)
   - `PAOptionEqU64` → **`PTOP.R2L.X8.StdOptionEqU64`** (Adopted A-19)
   - `PAUnwrapOrElse` → **`PTOP.R2L.S57.StdResultUnwrapOrElseCircle`** (Adopted A7-4)
2. Cross-emission Aspis-closure `hAny` **removed and replaced by**:
   - **`AspisContracts.CoreIteratorAny.chunksExactU8`** (Adopted verifier row, already present
     as `ContractAny` in `model_accepted_implies_client_self_verify_ok`)
   - **`CpRows.PAIteratorAnyChunksExactU8`** (narrowest true PA stdlib mirror: zero Aspis
     closures, existential returned iterator state, restricted to `chunks_exact source 8#usize`).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpRows

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8 CpLink CpLink.VerifyBridge CpVerif CpVerif.Reverse

private theorem proof_len_of_x1_parse_packed_shape_ok (proof : Slice U8)
    (hx1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape proof = ok (.Ok ())) :
    proof.val.length = 55815 := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape at hx1
  rw [AspisRefine.Parser.packed_proof_bytes, bind_ok] at hx1
  by_cases hne : (Slice.len proof != 55815#usize) = true
  · rw [ite_eq_left hne] at hx1; cases ok_inj_l hx1
  · have heq : Slice.len proof = 55815#usize := by
      have hbf : (Slice.len proof != 55815#usize) = false := Bool.eq_false_iff.mpr hne
      simpa [bne_iff_ne] using hbf
    have hval := congrArg UScalar.val heq
    simpa [Slice.len_val] using hval

private theorem slice_index_range_eq_byteSlice_m (proof openings : Slice U8)
    (a b : Usize) (ha : a.val = 10055) (hb : b.val = 28359)
    (hlen : proof.val.length = 55815)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
      { start := a, «end» := b } = ok openings) :
    openings = AspisRefine.Parser.byteSlice proof 10055 18304 := by
  have hspec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := a, «end» := b } proof
    (by show a.val ≤ b.val; omega)
    (by simp [Slice.length, hb, hlen])
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice at h
  dsimp only at h
  rw [h] at hspec
  have hval : openings.val = proof.val.slice a.val b.val :=
    ((Aeneas.Std.WP.spec_ok openings).mp hspec).1
  apply Slice.ext
  rw [hval, ha, hb]
  simp [AspisRefine.Parser.byteSlice, Slice.from_val, List.slice]

private theorem mapArray_repeat_zero_29_m :
    mapArray trWideExact (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
    Array.repeat 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
  rw [mapArray_repeat, trWideExact_zero_w]


/-! ## 1. Restated Forward Verifier Bridge (`ProverAspis` → `AspisX1`) -/

theorem verify_unobserved_pa_to_x1_adopted
    {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (h1 : H1) (h2 : H2)
    (hd : DigestAgree d1 d2 h1 h2)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hAnyPA : PAIteratorAnyChunksExactU8)
    (hAnyX1 : AspisContracts.CoreIteratorAny.chunksExactU8)
    (hResPA : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufX1 : BufTryReserveOkX1)
    (hBoxX1 : X1BoxClaims3Ok)
    (hok : ProverAspis.verifier.candidate.one_tx.verify_unobserved d1 pub proof h1 = ok (.Ok ())) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved d2 (trPublic pub) proof h2 =
      ok (.Ok ()) := by
  have hResPA' : PATryReserveExactContents := paTryReserveExactContents_of_adopted hResPA
  unfold ProverAspis.verifier.candidate.one_tx.verify_unobserved
    ProverAspis.verifier.candidate.one_tx.verify_hooked at hok
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked
  -- Stage 1: parse_packed_shape
  rw [parse_packed_shape_eq proof]
  obtain ⟨r0, hp0, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
  cases r0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
  | Ok _ =>
    have hx1_shape : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape proof = ok (.Ok ()) := by
      rw [parse_packed_shape_eq proof, hp0, mapRes_ok]; rfl
    have hlen_proof : proof.val.length = 55815 := proof_len_of_x1_parse_packed_shape_ok proof hx1_shape
    rw [hp0, mapRes_ok, bind_ok]
    simp only [mapCoreRes, id, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
    -- Stage 2: canonical_scan
    obtain ⟨r1, hp1, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
    cases r1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
    | Ok _ =>
      have hscan_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan proof = ok (.Ok ()) :=
        canonical_scan_ok_eq proof hp1
      obtain ⟨hBaseScan, hSecScan⟩ := firstBaseScan_of_canonical_scan proof hlen_proof hscan_x1
      rw [hscan_x1, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        ProverAspis.verifier.candidate.one_tx.Hook.note,
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note] at hok ⊢
      -- Stage 3: prepare_packed (hTerminal 100% DISCHARGED!)
      obtain ⟨⟨r2, g1⟩, hp2, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
      change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r2) _ = _ at hok
      cases r2 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
      | Ok val =>
        obtain ⟨hprep_x1, hval_canon, hg1_canon⟩ :=
          pa_prepare_packed_ok_implies_x1_adopted hd hco htz hResPA' hResX1 hSmallX1 hBufX1 hBoxX1
            pub proof
            (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)
            val g1 hp2
        rw [mapArray_repeat_zero_29_m] at hprep_x1
        rw [hprep_x1, bind_ok]
        change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (trPrepared val))) _ = _
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          ProverAspis.verifier.candidate.one_tx.Hook.note,
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note,
          ← eq_compact_QUERIES] at hok ⊢
        -- Stage 4: QueryGeometry.for_range
        obtain ⟨r3, hp3, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
        cases r3 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
        | Ok val1 =>
          have hgeom_canon : CanonQueryGeometry val1 :=
            pa_query_geometry_for_range_canon val.queries val1 hp3
          have hgeom_full : CanonQueryGeometryFull val1 :=
            pa_query_geometry_for_range_canon_full val.queries val1 hp3
          change Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range val.queries 0#usize ProverAspis.compact.QUERIES) _ = _
          rw [queryGeometry_for_range_ok_eq val.queries 0#usize ProverAspis.compact.QUERIES val1 hp3, bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            ← eq_compact_OFF_OPENINGS, ← eq_compact_OFF_NODES] at hok ⊢
          obtain ⟨i0, hi0, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok; rw [hi0, bind_ok]
          obtain ⟨i1, hi1, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok; rw [hi1, bind_ok]
          obtain ⟨openings, hop, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok; rw [hop, bind_ok]
          have hi0_eq : i0 = 10055#usize := by
            have h1' : AspisX1.aspis_r1_cost_probe.compact.OFF_OPENINGS = ok i0 := by
              rw [← eq_compact_OFF_OPENINGS]; exact hi0
            exact ok_inj_l (h1'.symm.trans AspisRefine.Parser.offset_openings)
          have hi1_eq : i1 = 28359#usize := by
            have h1' : AspisX1.aspis_r1_cost_probe.compact.OFF_NODES = ok i1 := by
              rw [← eq_compact_OFF_NODES]; exact hi1
            exact ok_inj_l (h1'.symm.trans AspisRefine.Parser.packed_off_nodes)
          subst hi0_eq; subst hi1_eq
          have hop_eq : openings = AspisRefine.Parser.byteSlice proof 10055 18304 :=
            slice_index_range_eq_byteSlice_m proof openings 10055#usize 28359#usize (by simp) (by simp) hlen_proof hop
          subst hop_eq
          -- Stage 5: fold_sums
          obtain ⟨r4, hp4, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
          cases r4 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
          | Ok val2 =>
            have hlen_op : 18304 ≤ (AspisRefine.Parser.byteSlice proof 10055 18304).val.length := by
              simp [AspisRefine.Parser.byteSlice, Slice.from_val, hlen_proof]
            obtain ⟨hfold_x1, hrhs2_canon⟩ :=
              pa_fold_sums_ok_implies_x1 hResPA' hResX1 hSmallX1
                (AspisRefine.Parser.byteSlice proof 10055 18304) val.queries
                val.rho hval_canon.2.2.2.1 val.alpha hval_canon.2.2.1
                g1 hg1_canon val1 hgeom_full hlen_op hBaseScan hSecScan val2 hp4
            change Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums
              (AspisRefine.Parser.byteSlice proof 10055 18304) val.queries (trQM31 val.rho)
              (mapArray trWideExact val.alpha) (mapArray trWideExact g1) (trQueryGeometry val1)
              AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE) _ = _
            rw [hfold_x1, bind_ok]
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, trFoldSums] at hok ⊢
            -- Stage 6: WideExact != check
            rw [← eq_WideExact_ne val2.lhs1 val2.rhs1]
            obtain ⟨bne, hne, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok; rw [hne, bind_ok]
            cases bne with
            | true => simp at hok
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
              -- Stage 7: relation_view
              rw [relation_view_eq proof]
              obtain ⟨r5, hp5, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
              cases r5 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
              | Ok v =>
                rw [hp5, mapRes_ok, bind_ok]
                simp only [mapCoreRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, trView] at hok ⊢
                -- Stage 8: finish_relation_round (rounds 0 & 1)
                obtain ⟨we0, hwe0, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
                obtain ⟨hwe0_x1, hwe0_c⟩ := LiftOk.array_index_usize val.alpha 0#usize hval_canon.2.2.1 we0 hwe0
                change Aeneas.Std.bind (Array.index_usize (HasTr.tr val.alpha) 0#usize) _ = _
                rw [hwe0_x1, bind_ok]
                obtain ⟨r6, hp6, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
                cases r6 with
                | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
                | Ok val3 =>
                  obtain ⟨hfr0_x1, hval3_c⟩ :=
                    (pa_finish_relation_round_iff_x1 v.round0 we0 val.claim val3 0#usize
                      hwe0_c hval_canon.2.2.2.2.2.2).1 hp6
                  change Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.verifier.finish_relation_round v.round0 (trWideExact we0) (trWideExact val.claim) 0#usize) _ = _
                  rw [hfr0_x1, bind_ok]
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
                  obtain ⟨we1, hwe1, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
                  obtain ⟨hwe1_x1, hwe1_c⟩ := LiftOk.array_index_usize val.alpha 1#usize hval_canon.2.2.1 we1 hwe1
                  change Aeneas.Std.bind (Array.index_usize (HasTr.tr val.alpha) 1#usize) _ = _
                  rw [hwe1_x1, bind_ok]
                  obtain ⟨r7, hp7, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
                  cases r7 with
                  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
                  | Ok val4 =>
                    obtain ⟨hfr1_x1, hval4_c⟩ :=
                      (pa_finish_relation_round_iff_x1 v.round1 we1 val3 val4 1#usize
                        hwe1_c hval3_c).1 hp7
                    change Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.verifier.finish_relation_round v.round1 (trWideExact we1) (trWideExact val3) 1#usize) _ = _
                    rw [hfr1_x1, bind_ok]
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                      ProverAspis.verifier.candidate.one_tx.Hook.note,
                      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note,
                      ← eq_verifier_candidate_one_tx_format_OFF_CERTIFICATE] at hok ⊢
                    -- Stage 9: final_sumcheck_checks
                    obtain ⟨i2, hi2, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok; rw [hi2, bind_ok]
                    obtain ⟨cert, hsc, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok; rw [hsc, bind_ok]
                    obtain ⟨r8, hp8, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
                    cases r8 with
                    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
                    | Ok _ =>
                      have hfsc_x1 := pa_final_sumcheck_checks_ok_implies_x1 d1 d2 h1 h2 hd
                        val hval_canon v.final_message val4 hval4_c val2.rhs2 hrhs2_canon
                        val1 hgeom_canon cert hp8
                      rw [hfsc_x1, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                        ProverAspis.verifier.candidate.one_tx.Hook.note,
                        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note,
                        ← eq_compact_OFF_FOLDED_ROOT, ← eq_compact_OFF_ROUND1] at hok ⊢
                      -- Stage 10: folded_root slice + merged_merkle
                      obtain ⟨i3, hi3, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok; rw [hi3, bind_ok]
                      obtain ⟨i4, hi4, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok; rw [hi4, bind_ok]
                      obtain ⟨s1, hs1, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok; rw [hs1, bind_ok]
                      obtain ⟨r9, hr9, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok; rw [hr9, bind_ok]
                      obtain ⟨folded_root, hfr, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok; rw [hfr, bind_ok]
                      obtain ⟨r10, hp10, hok⟩ := CpLink.VerifyBridge.res_bind_eq_ok hok
                      cases r10 with
                      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
                      | Ok _ =>
                        rw [merged_merkle_pa_to_x1_of_contracts d1 d2 h1 h2 hd hAnyPA hAnyX1 proof val folded_root hp10, bind_ok]
                        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]


/-! ## 2. Restated Reverse Verifier Bridge (`AspisX1` → `ProverAspis`) -/

theorem verify_unobserved_x1_to_pa_adopted
    {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (h1 : H1) (h2 : H2)
    (hd : DigestAgree d1 d2 h1 h2)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hAnyPA : PAIteratorAnyChunksExactU8)
    (hAnyX1 : AspisContracts.CoreIteratorAny.chunksExactU8)
    (hResPA : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallPA : SmallTryReserveOkPA)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufPA : BufTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (hx1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved d2 (trPublic pub) proof h2 =
      ok (.Ok ())) :
    ProverAspis.verifier.candidate.one_tx.verify_unobserved d1 pub proof h1 = ok (.Ok ()) := by
  have hResPA' : PATryReserveExactContents := paTryReserveExactContents_of_adopted hResPA
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked at hx1
  unfold ProverAspis.verifier.candidate.one_tx.verify_unobserved
    ProverAspis.verifier.candidate.one_tx.verify_hooked
  -- Stage 1: parse_packed_shape
  obtain ⟨r0_x1, hx1_0, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
  cases r0_x1 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hx1
  | Ok u0 =>
    cases u0
    have hlen_proof : proof.val.length = 55815 := proof_len_of_x1_parse_packed_shape_ok proof hx1_0
    have hpa_0 : ProverAspis.verifier.candidate.one_tx.parse_packed_shape proof = ok (.Ok ()) := by
      rw [parse_packed_shape_eq proof] at hx1_0
      obtain ⟨r0_pa, hr0_pa, hmap⟩ := eq_ok_of_mapRes_ok hx1_0
      cases r0_pa with
      | Ok u => cases u; exact hr0_pa
      | Err _ => cases hmap
    rw [hpa_0, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hx1 ⊢
    -- Stage 2: canonical_scan
    obtain ⟨r1_x1, hx1_1, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
    cases r1_x1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hx1
    | Ok u1 =>
      cases u1
      obtain ⟨hBaseScan, hSecScan⟩ := firstBaseScan_of_canonical_scan proof hlen_proof hx1_1
      rw [x1_canonical_scan_ok_implies_pa proof hx1_1, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        ProverAspis.verifier.candidate.one_tx.Hook.note,
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note] at hx1 ⊢
      -- Stage 3: prepare_packed (hTerminal 100% DISCHARGED!)
      obtain ⟨⟨r2_x1, g1_x1⟩, hx1_2, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
      change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r2_x1) _ = _ at hx1
      cases r2_x1 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hx1
      | Ok val_x1 =>
        rw [← mapArray_repeat_zero_29_m] at hx1_2
        obtain ⟨val, g1, hprep_pa, hval_tr, hg1_tr, hval_canon, hg1_canon⟩ :=
          x1_prepare_packed_ok_implies_pa_adopted hd hco htz hResPA' hResX1 hSmallPA hBufPA hBoxPA
            pub proof
            (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)
            val_x1 g1_x1 hx1_2
        subst hval_tr; subst hg1_tr
        rw [hprep_pa, bind_ok]
        change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok val)) _ = _
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          ProverAspis.verifier.candidate.one_tx.Hook.note,
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note,
          trPrepared, ← eq_compact_QUERIES] at hx1 ⊢
        -- Stage 4: QueryGeometry.for_range
        obtain ⟨r3_x1, hx1_3, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
        cases r3_x1 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hx1
        | Ok val1_x1 =>
          obtain ⟨val1, hgeom_pa, hgeom_tr⟩ :=
            x1_queryGeometry_for_range_ok_implies_pa val.queries 0#usize ProverAspis.compact.QUERIES val1_x1 hx1_3
          subst hgeom_tr
          have hgeom_canon : CanonQueryGeometry val1 :=
            pa_query_geometry_for_range_canon val.queries val1 hgeom_pa
          have hgeom_full : CanonQueryGeometryFull val1 :=
            pa_query_geometry_for_range_canon_full val.queries val1 hgeom_pa
          rw [hgeom_pa, bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            ← eq_compact_OFF_OPENINGS, ← eq_compact_OFF_NODES] at hx1 ⊢
          obtain ⟨i0, hi0, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1; rw [hi0, bind_ok]
          obtain ⟨i1, hi1, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1; rw [hi1, bind_ok]
          obtain ⟨openings, hop, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1; rw [hop, bind_ok]
          have hi0_eq : i0 = 10055#usize := by
            have h1' : AspisX1.aspis_r1_cost_probe.compact.OFF_OPENINGS = ok i0 := by
              rw [← eq_compact_OFF_OPENINGS]; exact hi0
            exact ok_inj_l (h1'.symm.trans AspisRefine.Parser.offset_openings)
          have hi1_eq : i1 = 28359#usize := by
            have h1' : AspisX1.aspis_r1_cost_probe.compact.OFF_NODES = ok i1 := by
              rw [← eq_compact_OFF_NODES]; exact hi1
            exact ok_inj_l (h1'.symm.trans AspisRefine.Parser.packed_off_nodes)
          subst hi0_eq; subst hi1_eq
          have hop_eq : openings = AspisRefine.Parser.byteSlice proof 10055 18304 :=
            slice_index_range_eq_byteSlice_m proof openings 10055#usize 28359#usize (by simp) (by simp) hlen_proof hop
          subst hop_eq
          -- Stage 5: fold_sums
          obtain ⟨r4_x1, hx1_4, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
          cases r4_x1 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hx1
          | Ok val2_x1 =>
            have hlen_op : 18304 ≤ (AspisRefine.Parser.byteSlice proof 10055 18304).val.length := by
              simp [AspisRefine.Parser.byteSlice, Slice.from_val, hlen_proof]
            obtain ⟨val2, hfold_pa, hval2_tr, hrhs2_canon⟩ :=
              x1_fold_sums_ok_implies_pa hResPA' hSmallPA hResX1 hSmallX1
                (AspisRefine.Parser.byteSlice proof 10055 18304) val.queries
                val.rho hval_canon.2.2.2.1 val.alpha hval_canon.2.2.1
                g1 hg1_canon val1 hgeom_full hlen_op hBaseScan hSecScan val2_x1 hx1_4
            subst hval2_tr
            rw [hfold_pa, bind_ok]
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, trFoldSums] at hx1 ⊢
            -- Stage 6: WideExact != check
            rw [← eq_WideExact_ne val2.lhs1 val2.rhs1] at hx1
            obtain ⟨bne, hne, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1; rw [hne, bind_ok]
            cases bne with
            | true => simp at hx1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hx1 ⊢
              -- Stage 7: relation_view
              obtain ⟨r5_x1, hx1_5, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
              cases r5_x1 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hx1
              | Ok v_x1 =>
                rw [relation_view_eq proof] at hx1_5
                obtain ⟨r5_pa, hr5_pa, hmap5⟩ := eq_ok_of_mapRes_ok hx1_5
                cases r5_pa with
                | Err _ => cases hmap5
                | Ok v =>
                  have hv_tr : trView v = v_x1 := by injection hmap5
                  subst hv_tr
                  rw [hr5_pa, bind_ok]
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, trView] at hx1 ⊢
                  -- Stage 8: finish_relation_round (rounds 0 & 1, already ↔!)
                  obtain ⟨we0_x1, hwe0_x1, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
                  obtain ⟨we0, hwe0_pa, hwe0_tr, hwe0_c⟩ :=
                    RevLiftOk.array_index_usize val.alpha 0#usize hval_canon.2.2.1 we0_x1 hwe0_x1
                  dsimp only [HasTr.tr] at hwe0_tr; subst hwe0_tr
                  rw [hwe0_pa, bind_ok]
                  obtain ⟨r6_x1, hx1_6, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
                  cases r6_x1 with
                  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hx1
                  | Ok val3_x1 =>
                    -- Recover PA `val3` via `pa_finish_relation_round_iff_x1` (note `trWideExact` is surjective!)
                    let val3 : ProverAspis.aspis_core.field.wide_exact.WideExact :=
                      { c0 := { c0 := { a := val3_x1.c0.c0.a, b := val3_x1.c0.c0.b }
                                c1 := { a := val3_x1.c0.c1.a, b := val3_x1.c0.c1.b } }
                        c1 := { c0 := { a := val3_x1.c1.c0.a, b := val3_x1.c1.c0.b }
                                c1 := { a := val3_x1.c1.c1.a, b := val3_x1.c1.c1.b } } }
                    have hval3_tr : trWideExact val3 = val3_x1 := by
                      rcases val3_x1 with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl
                    rw [← hval3_tr] at hx1_6
                    obtain ⟨hfr0_pa, hval3_c⟩ :=
                      (pa_finish_relation_round_iff_x1 v.round0 we0 val.claim val3 0#usize
                        hwe0_c hval_canon.2.2.2.2.2.2).2 hx1_6
                    rw [← hval3_tr] at hx1
                    rw [hfr0_pa, bind_ok]
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hx1 ⊢
                    obtain ⟨we1_x1, hwe1_x1, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
                    obtain ⟨we1, hwe1_pa, hwe1_tr, hwe1_c⟩ :=
                      RevLiftOk.array_index_usize val.alpha 1#usize hval_canon.2.2.1 we1_x1 hwe1_x1
                    dsimp only [HasTr.tr] at hwe1_tr; subst hwe1_tr
                    rw [hwe1_pa, bind_ok]
                    obtain ⟨r7_x1, hx1_7, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
                    cases r7_x1 with
                    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hx1
                    | Ok val4_x1 =>
                      let val4 : ProverAspis.aspis_core.field.wide_exact.WideExact :=
                        { c0 := { c0 := { a := val4_x1.c0.c0.a, b := val4_x1.c0.c0.b }
                                  c1 := { a := val4_x1.c0.c1.a, b := val4_x1.c0.c1.b } }
                          c1 := { c0 := { a := val4_x1.c1.c0.a, b := val4_x1.c1.c0.b }
                                  c1 := { a := val4_x1.c1.c1.a, b := val4_x1.c1.c1.b } } }
                      have hval4_tr : trWideExact val4 = val4_x1 := by
                        rcases val4_x1 with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl
                      rw [← hval4_tr] at hx1_7 hx1
                      obtain ⟨hfr1_pa, hval4_c⟩ :=
                        (pa_finish_relation_round_iff_x1 v.round1 we1 val3 val4 1#usize
                          hwe1_c hval3_c).2 hx1_7
                      rw [hfr1_pa, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                        ProverAspis.verifier.candidate.one_tx.Hook.note,
                        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note,
                        ← eq_verifier_candidate_one_tx_format_OFF_CERTIFICATE] at hx1 ⊢
                      -- Stage 9: final_sumcheck_checks
                      obtain ⟨i2, hi2, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1; rw [hi2, bind_ok]
                      obtain ⟨cert, hsc, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1; rw [hsc, bind_ok]
                      obtain ⟨r8_x1, hx1_8, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
                      cases r8_x1 with
                      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hx1
                      | Ok u8 =>
                        cases u8
                        have hfsc_pa := x1_final_sumcheck_checks_ok_implies_pa d1 d2 h1 h2 hd
                          val hval_canon v.final_message val4 hval4_c val2.rhs2 hrhs2_canon
                          val1 hgeom_canon cert hx1_8
                        rw [hfsc_pa, bind_ok]
                        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                          ProverAspis.verifier.candidate.one_tx.Hook.note,
                          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note,
                          ← eq_compact_OFF_FOLDED_ROOT, ← eq_compact_OFF_ROUND1] at hx1 ⊢
                        -- Stage 10: folded_root slice + merged_merkle
                        obtain ⟨i3, hi3, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1; rw [hi3, bind_ok]
                        obtain ⟨i4, hi4, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1; rw [hi4, bind_ok]
                        obtain ⟨s1, hs1, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1; rw [hs1, bind_ok]
                        obtain ⟨r9, hr9, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1; rw [hr9, bind_ok]
                        obtain ⟨folded_root, hfr, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1; rw [hfr, bind_ok]
                        obtain ⟨r10_x1, hx1_10, hx1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1
                        cases r10_x1 with
                        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hx1
                        | Ok u10 =>
                          cases u10
                          rw [merged_merkle_x1_to_pa_of_contracts d1 d2 h1 h2 hd hAnyPA hAnyX1 proof val folded_root hx1_10, bind_ok]
                          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]


/-! ## 3. Restated Bidirectional Equivalence (`ProverAspis.verify_unobserved ↔ AspisX1.verify_unobserved`) -/

theorem verify_unobserved_pa_iff_x1_adopted
    {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (h1 : H1) (h2 : H2)
    (hd : DigestAgree d1 d2 h1 h2)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hAnyPA : PAIteratorAnyChunksExactU8)
    (hAnyX1 : AspisContracts.CoreIteratorAny.chunksExactU8)
    (hResPA : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallPA : SmallTryReserveOkPA)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufPA : BufTryReserveOkPA)
    (hBufX1 : BufTryReserveOkX1)
    (hBoxPA : PABoxClaims3Ok)
    (hBoxX1 : X1BoxClaims3Ok) :
    ProverAspis.verifier.candidate.one_tx.verify_unobserved d1 pub proof h1 = ok (.Ok ()) ↔
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved d2 (trPublic pub) proof h2 =
      ok (.Ok ()) :=
  ⟨verify_unobserved_pa_to_x1_adopted d1 d2 pub proof h1 h2 hd hco htz hAnyPA hAnyX1
      hResPA hResX1 hSmallX1 hBufX1 hBoxX1,
   verify_unobserved_x1_to_pa_adopted d1 d2 pub proof h1 h2 hd hco htz hAnyPA hAnyX1
      hResPA hResX1 hSmallPA hSmallX1 hBufPA hBoxPA⟩

/-! ## 4. Restated SAFETY (`prove_for_publication` → `AspisX1.verify_unobserved`) -/

/-- **Restated SAFETY Theorem**: eliminates all 5 custom `PA*` hypotheses (replacing them with
already-adopted prover rows A-1, A-19, A7-2, A7-3, A7-4) and replaces cross-emission `hAny` by
adopted verifier row `CoreIteratorAny.chunksExactU8` + narrow stdlib `PAIteratorAnyChunksExactU8`.
Remaining NEW rows needing owner approval: `hNePA`, `hAnyPA`, `hOptEqX1`, `hBoxX1`. -/
theorem prove_for_publication_ok_implies_x1_verified_adopted
    {S E H2 : Type}
    (stStore : ProverAspis.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (ent : ProverAspis.aspis_prover.state_only_entropy.EntropySource E)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2) (h2 : H2)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store store' : S) (entropy entropy' : E)
    (keys : Array (Array U8 32#usize) 8#usize)
    (published : ProverAspis.RealR1_client.publication.Publication) (entered : Usize)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 d2 () h2)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hAnyPA : PAIteratorAnyChunksExactU8)
    (hAnyX1 : AspisContracts.CoreIteratorAny.chunksExactU8)
    (hResPA : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufX1 : BufTryReserveOkX1)
    (hBoxX1 : X1BoxClaims3Ok)
    (hok : ProverAspis.RealR1_client.publication.prove_for_publication stStore ent pub compiled store entropy keys =
      ok ((.Ok published, entropy', entered), store')) :
    ∃ body : alloc.vec.Vec U8,
      body.val.length = 55815 ∧
      ProverAspis.RealR1_client.publication.frame_for_publication
        compiled.public_statement.candidate_afterstate (alloc.vec.Vec.deref body) =
        ok (.Ok published.proof) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        d2 (trPublic pub) (alloc.vec.Vec.deref body) h2 = ok (.Ok ()) := by
  obtain ⟨_, _, body, _, _, hver, hlen, hframe, _⟩ :=
    prove_for_publication_ok_implies_self_verified stStore ent pub compiled store store'
      entropy entropy' keys published entered hok
  refine ⟨body, hlen, hframe, ?_⟩
  exact verify_unobserved_pa_to_x1_adopted
    ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 d2
    pub (alloc.vec.Vec.deref body) () h2 hd hco htz hAnyPA hAnyX1
    hResPA hResX1 hSmallX1 hBufX1 hBoxX1 hver

/-! ## 5. Restated LIVENESS HALF (`ModelAccepts` → `ProverAspis.verify_unobserved`) -/

theorem model_accepted_implies_pa_verify_unobserved_ok_adopted
    {H1 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1) (h1 : H1)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (X : AspisR1.LiteralByteProtocol.Extractor)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK)
    (hBox : AspisBlitzRustClean.ClaimsBoxOK)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hAnyPA : PAIteratorAnyChunksExactU8)
    (hResPA : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufPA : BufTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (c : AspisRefine.Stage2.EntryContext)
    (H : AspisRefine.Oracle)
    (hd : DigestAgree d1 (AspisRefine.dig H) h1 ())
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8)
    (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (hpre : AspisRefine.Join.PublicPre (trPublic pub))
    (hcons : ∀ sp, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic (trPublic pub) = .ok sp →
      AspisBlitzRustConvW14.TransitionConsistent sp)
    (himg : AspisRefine.Stage2.InputImage (trPublic pub) proof input)
    (hnbad : ¬ AspisRefine.Stage2.Bad D X c H input)
    (hncoinc : ∀ source, AspisRefine.Parser.packedBufferedParsePath proof source →
      ¬ AspisBlitzRustConvW15.CirclePointsCoincideAt H (trPublic pub) source.2)
    (hmodel : AspisRefine.Transport.ModelAccepts D H input) :
    ProverAspis.verifier.candidate.one_tx.verify_unobserved d1 pub proof h1 = ok (.Ok ()) := by
  have hx1_hooked :
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked
        (AspisRefine.dig H) (trPublic pub) proof ()
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE = .ok (.Ok ()) :=
    AspisBlitzRustClean.verify_hooked_converse_off_clean D X
      ContractAny ContractReserve
      hAlloc hBox c H (trPublic pub) proof input hpre hcons himg hnbad hncoinc hmodel
  have hx1_unobs :
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        (AspisRefine.dig H) (trPublic pub) proof () = ok (.Ok ()) := hx1_hooked
  exact verify_unobserved_x1_to_pa_adopted d1 (AspisRefine.dig H) pub proof h1 () hd
    hco htz hAnyPA ContractAny hResPA ContractReserve hSmallPA hSmallX1 hBufPA hBoxPA hx1_unobs

/-- **Restated LIVENESS HALF Theorem** (specialized to `HostSha256`): eliminates all 5 custom
`PA*` hypotheses (replacing them with already-adopted prover rows A-1, A-19, A7-2, A7-3, A7-4)
and replaces cross-emission `hAny` by narrow stdlib `PAIteratorAnyChunksExactU8` (reusing the
already-present adopted `ContractAny`).
Remaining NEW rows needing owner approval: `hNePA`, `hAnyPA`, `hOptEqX1`, `hBoxPA`. -/
theorem model_accepted_implies_client_self_verify_ok_adopted
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (X : AspisR1.LiteralByteProtocol.Extractor)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK)
    (hBox : AspisBlitzRustClean.ClaimsBoxOK)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hAnyPA : PAIteratorAnyChunksExactU8)
    (hResPA : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufPA : BufTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (c : AspisRefine.Stage2.EntryContext)
    (H : AspisRefine.Oracle)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8)
    (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (hpre : AspisRefine.Join.PublicPre (trPublic pub))
    (hcons : ∀ sp, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic (trPublic pub) = .ok sp →
      AspisBlitzRustConvW14.TransitionConsistent sp)
    (himg : AspisRefine.Stage2.InputImage (trPublic pub) proof input)
    (hnbad : ¬ AspisRefine.Stage2.Bad D X c H input)
    (hncoinc : ∀ source, AspisRefine.Parser.packedBufferedParsePath proof source →
      ¬ AspisBlitzRustConvW15.CirclePointsCoincideAt H (trPublic pub) source.2)
    (hmodel : AspisRefine.Transport.ModelAccepts D H input) :
    ProverAspis.verifier.candidate.one_tx.verify_unobserved
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pub proof () = ok (.Ok ()) :=
  model_accepted_implies_pa_verify_unobserved_ok_adopted
    ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 ()
    D X ContractAny ContractReserve
    hAlloc hBox hco htz hAnyPA hResPA hSmallPA hSmallX1 hBufPA hBoxPA
    c H hd pub proof input hpre hcons himg hnbad hncoinc hmodel

#print axioms verify_unobserved_pa_to_x1_adopted
#print axioms verify_unobserved_x1_to_pa_adopted
#print axioms verify_unobserved_pa_iff_x1_adopted
#print axioms prove_for_publication_ok_implies_x1_verified_adopted
#print axioms model_accepted_implies_pa_verify_unobserved_ok_adopted
#print axioms model_accepted_implies_client_self_verify_ok_adopted

end CpRows
end
