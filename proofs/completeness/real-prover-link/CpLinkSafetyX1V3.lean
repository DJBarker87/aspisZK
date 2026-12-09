import PlatformWord
import CpLinkSafetyX1V2
import CpLinkVerifySecondFold
import CpLinkVerifyPrepare

/-! # Composed C1 Safety Bridge v3 (`prove_for_publication` → `AspisX1.verify_unobserved`)

Upgrades `CpLinkSafetyX1V2` by **completely discharging BOTH remaining stages** of
`verify_hooked` (`hPrepare` Stage 3 via `CpLinkVerifyPrepare` and `hFoldSums` Stage 5 via
`CpLinkVerifySecondFold`):

- **All 10 / 10 stages of `verify_hooked` discharged**:
  1. `parse_packed_shape` (extracts `proof.val.length = 55815` unconditionally from `Ok ()`),
  2. `canonical_scan` (unconditional; extracts `FirstBaseScan` and second-fold decode witnesses),
  3. `prepare_packed` (**DISCHARGED** via `pa_prepare_packed_ok_implies_x1`, modulo ONLY the
     single pure-algebraic leaf `hTerminal` for `r0.Public.terminal_qm31`),
  4. `QueryGeometry.for_range` (unconditional; extracts `CanonQueryGeometryFull`),
  5. `fold_sums` (**DISCHARGED** via `pa_fold_sums_ok_implies_x1`, Cluster 4 `base_lane` ↔
     `base_lanes_tight` + `second_fold`),
  6. `WideExact !=` (unconditional),
  7. `relation_view` (unconditional),
  8. `finish_relation_round` (discharged via `pa_finish_relation_round_iff_x1`, Cluster 1),
  9. `final_sumcheck_checks` (discharged via `pa_final_sumcheck_checks_ok_implies_x1`, Cluster 5),
  10. `merged_merkle` (modulo `DigestAgree` + `Iterator.any.default`).

**Remaining hypotheses (explicitly named)**:
- **1 application-level leaf**: `hTerminal` (`r0.Public.terminal_qm31` agreement + canonicality).
- **Standard Rust stdlib / host digest contracts**: `hd` (`DigestAgree`), `hSliceNe8`, `hSliceNe7`,
  `hAny`, `hResPA` (`PATryReserveExactContents`), `hResX1` (`tryReserveExact`), `hSmallX1` (`n ≤ 416`),
  `hBufX1` (`n ≤ 14759`), `hBoxX1` (`X1BoxClaims3Ok`), `hUnwrapPA`/`hUnwrapX1` (`unwrap_or_else`),
  `hMapPA`/`hMapX1` (`Array.map`).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open PTOP.R2L.S8 CpLink.VerifyBridge

private theorem proof_len_of_parse_packed_shape_ok (proof : Slice U8)
    (hpa : ProverAspis.verifier.candidate.one_tx.parse_packed_shape proof = ok (.Ok ())) :
    proof.val.length = 55815 := by
  have hx1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape proof = ok (.Ok ()) := by
    rw [parse_packed_shape_eq proof, hpa, mapRes_ok]; rfl
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape at hx1
  rw [AspisRefine.Parser.packed_proof_bytes, bind_ok] at hx1
  by_cases hne : (Slice.len proof != 55815#usize) = true
  · rw [ite_eq_left hne] at hx1; cases ok_inj_l hx1
  · have heq : Slice.len proof = 55815#usize := by
      have hbf : (Slice.len proof != 55815#usize) = false := Bool.eq_false_iff.mpr hne
      simpa [bne_iff_ne] using hbf
    have hval := congrArg UScalar.val heq
    simpa [Slice.len_val] using hval

private theorem slice_index_range_eq_byteSlice (proof openings : Slice U8)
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

private theorem mapArray_repeat_zero_29 :
    mapArray trWideExact (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
    Array.repeat 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
  rw [mapArray_repeat, trWideExact_zero_w]

/-- **10/10 Stage Cross-Emission Verifier Bridge (`ProverAspis` → `AspisX1`, v3)**:
If `ProverAspis.verifier.candidate.one_tx.verify_unobserved` accepts a proof, then
`AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved` accepts it,
with **all 10 stages of `verify_hooked` discharged** modulo ONLY the single pure-algebraic
leaf `hTerminal` (`r0.Public.terminal_qm31`) plus standard Rust stdlib / host digest contracts. -/
theorem verify_unobserved_pa_to_x1_v3
    {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (h1 : H1) (h2 : H2)
    (hd : DigestAgree d1 d2 h1 h2)
    (hAny : ∀ ce,
      _root_.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce () =
      AspisX1.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce ())
    (hResPA : PATryReserveExactContents)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufX1 : BufTryReserveOkX1)
    (hBoxX1 : X1BoxClaims3Ok)
    (hTerminal : ∀ pub claims alpha ch out,
      HasCanon.canon claims → HasCanon.canon alpha → CanonChallenges ch →
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
        pub claims alpha ch = ok (.Ok out) →
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
        (trPublic pub) (mapArray (mapArray trQM31) claims) (mapArray trQM31 alpha) (trChallenges ch) =
        ok (.Ok (trQM31 out)) ∧
      PVQM31.CanonQM31 out)
    (hok : ProverAspis.verifier.candidate.one_tx.verify_unobserved d1 pub proof h1 = ok (.Ok ())) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved d2 (trPublic pub) proof h2 =
      ok (.Ok ()) := by
  unfold ProverAspis.verifier.candidate.one_tx.verify_unobserved
    ProverAspis.verifier.candidate.one_tx.verify_hooked at hok
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked
  -- Stage 1: parse_packed_shape (extracts proof.val.length = 55815)
  rw [parse_packed_shape_eq proof]
  obtain ⟨r0, hp0, hok⟩ := res_bind_eq_ok hok
  cases r0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
  | Ok _ =>
    have hlen_proof : proof.val.length = 55815 :=
      proof_len_of_parse_packed_shape_ok proof hp0
    rw [hp0, mapRes_ok, bind_ok]
    simp only [mapCoreRes, id, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
    -- Stage 2: canonical_scan (extracts FirstBaseScan + second-fold decode witnesses)
    obtain ⟨r1, hp1, hok⟩ := res_bind_eq_ok hok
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
      -- Stage 3: prepare_packed — DISCHARGED via CpLinkVerifyPrepare!
      obtain ⟨⟨r2, g1⟩, hp2, hok⟩ := res_bind_eq_ok hok
      change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r2) _ = _ at hok
      cases r2 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
      | Ok val =>
        obtain ⟨hprep_x1, hval_canon, hg1_canon⟩ :=
          pa_prepare_packed_ok_implies_x1 hd hResPA hResX1 hSmallX1 hBufX1 hBoxX1
            hTerminal pub proof
            (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)
            val g1 hp2
        rw [mapArray_repeat_zero_29] at hprep_x1
        rw [hprep_x1, bind_ok]
        change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (trPrepared val))) _ = _
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          ProverAspis.verifier.candidate.one_tx.Hook.note,
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note,
          ← eq_compact_QUERIES] at hok ⊢
        -- Stage 4: QueryGeometry.for_range (extracts CanonQueryGeometry + CanonQueryGeometryFull!)
        obtain ⟨r3, hp3, hok⟩ := res_bind_eq_ok hok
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
          obtain ⟨i0, hi0, hok⟩ := res_bind_eq_ok hok; rw [hi0, bind_ok]
          obtain ⟨i1, hi1, hok⟩ := res_bind_eq_ok hok; rw [hi1, bind_ok]
          obtain ⟨openings, hop, hok⟩ := res_bind_eq_ok hok; rw [hop, bind_ok]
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
            slice_index_range_eq_byteSlice proof openings 10055#usize 28359#usize (by simp) (by simp) hlen_proof hop
          subst hop_eq
          -- Stage 5: fold_sums — DISCHARGED via CpLinkVerifySecondFold!
          obtain ⟨r4, hp4, hok⟩ := res_bind_eq_ok hok
          cases r4 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
          | Ok val2 =>
            have hlen_op : 18304 ≤ (AspisRefine.Parser.byteSlice proof 10055 18304).val.length := by
              simp [AspisRefine.Parser.byteSlice, Slice.from_val, hlen_proof]
            obtain ⟨hfold_x1, hrhs2_canon⟩ :=
              pa_fold_sums_ok_implies_x1 hResPA hResX1 hSmallX1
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
            obtain ⟨bne, hne, hok⟩ := res_bind_eq_ok hok; rw [hne, bind_ok]
            cases bne with
            | true => simp at hok
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
              -- Stage 7: relation_view
              rw [relation_view_eq proof]
              obtain ⟨r5, hp5, hok⟩ := res_bind_eq_ok hok
              cases r5 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
              | Ok v =>
                rw [hp5, mapRes_ok, bind_ok]
                simp only [mapCoreRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, trView] at hok ⊢
                -- Stage 8: finish_relation_round (rounds 0 & 1)
                obtain ⟨we0, hwe0, hok⟩ := res_bind_eq_ok hok
                obtain ⟨hwe0_x1, hwe0_c⟩ := LiftOk.array_index_usize val.alpha 0#usize hval_canon.2.2.1 we0 hwe0
                change Aeneas.Std.bind (Array.index_usize (HasTr.tr val.alpha) 0#usize) _ = _
                rw [hwe0_x1, bind_ok]
                obtain ⟨r6, hp6, hok⟩ := res_bind_eq_ok hok
                cases r6 with
                | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
                | Ok val3 =>
                  obtain ⟨hfr0_x1, hval3_c⟩ :=
                    (pa_finish_relation_round_iff_x1 v.round0 we0 val.claim val3 0#usize
                      hwe0_c hval_canon.2.2.2.2.2.2).1 hp6
                  change Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.verifier.finish_relation_round v.round0 (trWideExact we0) (trWideExact val.claim) 0#usize) _ = _
                  rw [hfr0_x1, bind_ok]
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
                  obtain ⟨we1, hwe1, hok⟩ := res_bind_eq_ok hok
                  obtain ⟨hwe1_x1, hwe1_c⟩ := LiftOk.array_index_usize val.alpha 1#usize hval_canon.2.2.1 we1 hwe1
                  change Aeneas.Std.bind (Array.index_usize (HasTr.tr val.alpha) 1#usize) _ = _
                  rw [hwe1_x1, bind_ok]
                  obtain ⟨r7, hp7, hok⟩ := res_bind_eq_ok hok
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
                    obtain ⟨i2, hi2, hok⟩ := res_bind_eq_ok hok; rw [hi2, bind_ok]
                    obtain ⟨cert, hsc, hok⟩ := res_bind_eq_ok hok; rw [hsc, bind_ok]
                    obtain ⟨r8, hp8, hok⟩ := res_bind_eq_ok hok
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
                      obtain ⟨i3, hi3, hok⟩ := res_bind_eq_ok hok; rw [hi3, bind_ok]
                      obtain ⟨i4, hi4, hok⟩ := res_bind_eq_ok hok; rw [hi4, bind_ok]
                      obtain ⟨s1, hs1, hok⟩ := res_bind_eq_ok hok; rw [hs1, bind_ok]
                      obtain ⟨r9, hr9, hok⟩ := res_bind_eq_ok hok; rw [hr9, bind_ok]
                      obtain ⟨folded_root, hfr, hok⟩ := res_bind_eq_ok hok; rw [hfr, bind_ok]
                      obtain ⟨r10, hp10, hok⟩ := res_bind_eq_ok hok
                      cases r10 with
                      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
                      | Ok _ =>
                        rw [merged_merkle_ok_eq d1 d2 h1 h2 hd hAny proof val folded_root hp10, bind_ok]
                        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

/-- **C1 Cross-Emission Safety of `prove_for_publication` (v3 — ALL 10 VERIFIER STAGES CLOSED)**:
Whenever the emitted prover `RealR1_client.publication.prove_for_publication` returns
`ok ((.Ok published, ...), store')`, its 55,815-byte packed `body` framed into `published.proof`
passes `AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved`, with **all 10 of 10
verifier stages discharged**, leaving ONLY the single pure-algebraic leaf `hTerminal`
(`r0.Public.terminal_qm31`) plus standard Rust stdlib / host digest contracts. -/
theorem prove_for_publication_ok_implies_x1_verified_v3
    {S E H2 : Type}
    (stStore : StateOnlyMaskNonceStore S) (ent : EntropySource E)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2) (h2 : H2)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store store' : S) (entropy entropy' : E)
    (keys : Array (Array U8 32#usize) 8#usize)
    (published : RealR1_client.publication.Publication) (entered : Usize)
    (hd : DigestAgree prover.HostSha256.Insts.Aspis_coreDigestDigest32 d2 () h2)
    (hAny : ∀ ce,
      _root_.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce () =
      AspisX1.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce ())
    (hResPA : PATryReserveExactContents)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufX1 : BufTryReserveOkX1)
    (hBoxX1 : X1BoxClaims3Ok)
    (hTerminal : ∀ pub claims alpha ch out,
      HasCanon.canon claims → HasCanon.canon alpha → CanonChallenges ch →
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
        pub claims alpha ch = ok (.Ok out) →
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
        (trPublic pub) (mapArray (mapArray trQM31) claims) (mapArray trQM31 alpha) (trChallenges ch) =
        ok (.Ok (trQM31 out)) ∧
      PVQM31.CanonQM31 out)
    (hok : RealR1_client.publication.prove_for_publication stStore ent pub compiled store entropy keys =
      ok ((.Ok published, entropy', entered), store')) :
    ∃ body : alloc.vec.Vec U8,
      body.val.length = 55815 ∧
      RealR1_client.publication.frame_for_publication
        compiled.public_statement.candidate_afterstate (alloc.vec.Vec.deref body) =
        ok (.Ok published.proof) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        d2 (trPublic pub) (alloc.vec.Vec.deref body) h2 = ok (.Ok ()) := by
  obtain ⟨_, _, body, _, _, hver, hlen, hframe, _⟩ :=
    prove_for_publication_ok_implies_self_verified stStore ent pub compiled store store'
      entropy entropy' keys published entered hok
  refine ⟨body, hlen, hframe, ?_⟩
  exact verify_unobserved_pa_to_x1_v3 prover.HostSha256.Insts.Aspis_coreDigestDigest32 d2
    pub (alloc.vec.Vec.deref body) () h2 hd hAny
    hResPA hResX1 hSmallX1 hBufX1 hBoxX1 hTerminal hver

#print axioms verify_unobserved_pa_to_x1_v3
#print axioms prove_for_publication_ok_implies_x1_verified_v3

end CpLink
