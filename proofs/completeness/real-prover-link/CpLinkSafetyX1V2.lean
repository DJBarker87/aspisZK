import PlatformWord
import CpLinkSafety
import CpLinkVerifyFinalChecks

/-! # Composed C1 Safety Bridge v2 (`prove_for_publication` → `AspisX1.verify_unobserved`)

Upgrades `CpLinkSafetyX1` by **completely discharging 2 of the 4 feature-flag-differing stages**
of `verify_unobserved` (`hFinishRound` and `hFinalSumcheck`), plus proving `CanonQueryGeometry`
unconditionally from `QueryGeometry.for_range`:

- **Discharged (8 / 10 stages of `verify_hooked`)**:
  1. `parse_packed_shape` (modulo `Slice.ne` stdlib agreement),
  2. `canonical_scan` (**unconditional**),
  4. `QueryGeometry.for_range` (**unconditional** + proves `CanonQueryGeometry`),
  6. `WideExact !=` (**unconditional**),
  7. `relation_view` (**unconditional**),
  8. `finish_relation_round` (rounds 0 & 1) (**DISCHARGED** via `pa_finish_relation_round_iff_x1`, Cluster 1),
  9. `final_sumcheck_checks` (**DISCHARGED** via `pa_final_sumcheck_checks_ok_implies_x1`, Cluster 5 + all Stage 9 sub-stages),
  10. `merged_merkle` (modulo `Digest32` + `Iterator.any.default`).
- **Remaining open C1 stages (2 / 10)**:
  3. `hPrepare`: `prepare_packed` (Cluster 2 `r1_semantic`; note Cluster 3 `decode_k` is already proved in `CpLinkVerifyFieldBridge`),
  5. `hFoldSums`: `fold_sums` (Cluster 4 `base_lane` vs `base_lanes_tight` + `second_fold`).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open PTOP.R2L.S8 CpLink.VerifyBridge

/-- Upgraded 10-stage cross-emission verifier bridge (`ProverAspis` → `AspisX1`)
with `finish_relation_round` (Stage 8) and `final_sumcheck_checks` (Stage 9)
completely discharged. -/
theorem verify_unobserved_pa_to_x1_v2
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
    (hPrepare : ∀ val g1,
      ProverAspis.verifier.candidate.one_tx.prepare_packed d1 pub proof h1
        ProverAspis.verifier.candidate.one_tx.Hook.NONE
        (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
        ok (.Ok val, g1) →
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed d2 (trPublic pub) proof h2
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
        (Array.repeat 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO) =
        ok (.Ok (trPrepared val), mapArray trWideExact g1) ∧
      CanonPrepared val)
    (hFoldSums : ∀ openings val g1 val1 val2,
      ProverAspis.verifier.candidate.one_tx.fold_sums openings val.queries val.rho val.alpha g1 val1
        ProverAspis.verifier.candidate.one_tx.Hook.NONE = ok (.Ok val2) →
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums openings
        (trPrepared val).queries (trPrepared val).rho (trPrepared val).alpha
        (mapArray trWideExact g1) (trQueryGeometry val1)
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE = ok (.Ok (trFoldSums val2)) ∧
      CanonWide val2.rhs2)
    (hok : ProverAspis.verifier.candidate.one_tx.verify_unobserved d1 pub proof h1 = ok (.Ok ())) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved d2 (trPublic pub) proof h2 =
      ok (.Ok ()) := by
  unfold ProverAspis.verifier.candidate.one_tx.verify_unobserved
    ProverAspis.verifier.candidate.one_tx.verify_hooked at hok
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked
  -- Stage 1: parse_packed_shape
  rw [parse_packed_shape_eq proof]
  obtain ⟨r0, hp0, hok⟩ := res_bind_eq_ok hok
  cases r0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
  | Ok _ =>
    rw [hp0, mapRes_ok, bind_ok]
    simp only [mapCoreRes, id, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
    -- Stage 2: canonical_scan
    obtain ⟨r1, hp1, hok⟩ := res_bind_eq_ok hok
    cases r1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
    | Ok _ =>
      rw [canonical_scan_ok_eq proof hp1, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        ProverAspis.verifier.candidate.one_tx.Hook.note,
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note] at hok ⊢
      -- Stage 3: prepare_packed
      obtain ⟨⟨r2, g1⟩, hp2, hok⟩ := res_bind_eq_ok hok
      change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r2) _ = _ at hok
      cases r2 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
      | Ok val =>
        obtain ⟨hprep_x1, hval_canon⟩ := hPrepare val g1 hp2
        rw [hprep_x1, bind_ok]
        change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (trPrepared val))) _ = _
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          ProverAspis.verifier.candidate.one_tx.Hook.note,
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note,
          ← eq_compact_QUERIES] at hok ⊢
        -- Stage 4: QueryGeometry.for_range (bridge + canonicality proved!)
        obtain ⟨r3, hp3, hok⟩ := res_bind_eq_ok hok
        cases r3 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
        | Ok val1 =>
          have hgeom_canon : CanonQueryGeometry val1 :=
            pa_query_geometry_for_range_canon val.queries val1 hp3
          change Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range val.queries 0#usize ProverAspis.compact.QUERIES) _ = _
          rw [queryGeometry_for_range_ok_eq val.queries 0#usize ProverAspis.compact.QUERIES val1 hp3, bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            ← eq_compact_OFF_OPENINGS, ← eq_compact_OFF_NODES] at hok ⊢
          obtain ⟨i0, hi0, hok⟩ := res_bind_eq_ok hok; rw [hi0, bind_ok]
          obtain ⟨i1, hi1, hok⟩ := res_bind_eq_ok hok; rw [hi1, bind_ok]
          obtain ⟨openings, hop, hok⟩ := res_bind_eq_ok hok; rw [hop, bind_ok]
          -- Stage 5: fold_sums
          obtain ⟨r4, hp4, hok⟩ := res_bind_eq_ok hok
          cases r4 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
          | Ok val2 =>
            obtain ⟨hfold_x1, hrhs2_canon⟩ := hFoldSums openings val g1 val1 val2 hp4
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
                -- Stage 8: finish_relation_round (rounds 0 & 1) — DISCHARGED!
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
                    -- Stage 9: final_sumcheck_checks — DISCHARGED!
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

/-- **C1 Cross-Emission Safety of `prove_for_publication` (v2)**:
Whenever `RealR1_client.publication.prove_for_publication` returns `ok ((.Ok published, ...), store')`,
its 55,815-byte packed `body` framed into `published.proof` passes
`AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved`, with **8 of 10 verifier
stages discharged** (`parse_packed_shape`, `canonical_scan`, `QueryGeometry.for_range`,
`WideExact !=`, `relation_view`, `finish_relation_round`, `final_sumcheck_checks`, `merged_merkle`),
leaving ONLY `hPrepare` (Stage 3) and `hFoldSums` (Stage 5) plus `hd`/`hSliceNe8`/`hSliceNe7`/`hAny`. -/
theorem prove_for_publication_ok_implies_x1_verified_v2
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
    (hok : RealR1_client.publication.prove_for_publication stStore ent pub compiled store entropy keys =
      ok ((.Ok published, entropy', entered), store'))
    (hPrepare : ∀ proof val g1,
      ProverAspis.verifier.candidate.one_tx.prepare_packed
        prover.HostSha256.Insts.Aspis_coreDigestDigest32 pub proof ()
        ProverAspis.verifier.candidate.one_tx.Hook.NONE
        (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
        ok (.Ok val, g1) →
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed d2 (trPublic pub) proof h2
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
        (Array.repeat 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO) =
        ok (.Ok (trPrepared val), mapArray trWideExact g1) ∧
      CanonPrepared val)
    (hFoldSums : ∀ openings val g1 val1 val2,
      ProverAspis.verifier.candidate.one_tx.fold_sums openings val.queries val.rho val.alpha g1 val1
        ProverAspis.verifier.candidate.one_tx.Hook.NONE = ok (.Ok val2) →
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums openings
        (trPrepared val).queries (trPrepared val).rho (trPrepared val).alpha
        (mapArray trWideExact g1) (trQueryGeometry val1)
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE = ok (.Ok (trFoldSums val2)) ∧
      CanonWide val2.rhs2) :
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
  exact verify_unobserved_pa_to_x1_v2 prover.HostSha256.Insts.Aspis_coreDigestDigest32 d2
    pub (alloc.vec.Vec.deref body) () h2 hd hAny
    (hPrepare (alloc.vec.Vec.deref body)) hFoldSums hver

#print axioms verify_unobserved_pa_to_x1_v2
#print axioms prove_for_publication_ok_implies_x1_verified_v2

end CpLink
