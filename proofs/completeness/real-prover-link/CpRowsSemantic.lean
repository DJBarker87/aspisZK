import CpRowsCircle

/-! # Stage 3A (`r1_semantic.verify_unobserved`) Using Adopted `A7-4: StdResultUnwrapOrElseCircle`

Restates both directions of `r1_semantic.verify_unobserved` from `CpVerifReverseSemantic`
replacing the unadopted polymorphic hypothesis `PAUnwrapOrElse` with the already-adopted
monomorphic prover row `A7-4: PTOP.R2L.S57.StdResultUnwrapOrElseCircle`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpRows

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8 CpLink.VerifyBridge CpVerif CpVerif.Reverse CpVerif.TerminalBridge

private theorem canonPublicFee_of_pa_public_transcript
    {H1 : Type _} {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    {h1 : H1} {c1_root : Array U8 32#usize} {t0 : ProverAspis.r1_wire.SemanticTranscript H1}
    (ht : ProverAspis.r1_semantic.public_transcript d1 pub h1 c1_root = ok (.Ok t0)) :
    CanonPublicFee pub := by
  unfold ProverAspis.r1_semantic.public_transcript at ht
  obtain ⟨r, hr, ht⟩ := res_bind_eq_ok ht
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,
      ProverAspis.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
      ProverAspis.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at ht
  | Ok out =>
    exact canonPublicFee_of_pa_public_bytes pub out hr

private theorem canonPublicFee_of_x1_public_transcript
    {H2 : Type _} {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    {h2 : H2} {c1_root : Array U8 32#usize}
    {t0 : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2}
    (ht : AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript d2 (trPublic pub) h2 c1_root = ok (.Ok t0)) :
    CanonPublicFee pub := by
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript at ht
  obtain ⟨r, hr, ht⟩ := res_bind_eq_ok ht
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,
      AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
      AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at ht
  | Ok out =>
    exact canonPublicFee_of_x1_public_bytes pub out hr


/-! ## 2. Closed Forward `r1_semantic.verify_unobserved` (`hTerminal` Discharged) -/

private theorem pa_prefix_record_lift_rs (p : ProverAspis.r1_wire.Prefix) (row : U8) :
    LiftOk (ProverAspis.r1_wire.Prefix.record p row)
      (AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.record (trPrefix p) row) := by
  unfold ProverAspis.r1_wire.Prefix.record AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.record
  simp only [trPrefix, Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.ite
  · intro _; exact LiftOkWith.ok trivial
  · intro _; apply LiftOkWith.bind_eq; intro s
    intro r hr; have h := ok_inj_l hr; subst h; exact ⟨by simp [HasTr.tr, mapCoreResult, mapSlice_id_rs], fun _ _ => trivial⟩

private theorem pa_prefix_payload_lift_rs (p : ProverAspis.r1_wire.Prefix) (row : U8) :
    LiftOk (ProverAspis.r1_wire.Prefix.payload p row)
      (AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.payload (trPrefix p) row) := by
  unfold ProverAspis.r1_wire.Prefix.payload AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.payload
  apply LiftOkWith.bind (pa_prefix_record_lift_rs p row); intro r hr
  apply LiftOkWith.bind (LiftOk.try_branch r hr); intro cf _
  cases cf with
  | Break res => dsimp only [HasTr.tr, mapOpsCF]; exact LiftOk.from_residual res
  | Continue val =>
    dsimp only [HasTr.tr, mapOpsCF]; rw [mapSlice_id_rs]
    apply LiftOkWith.bind_eq; intro s
    intro out hout; have h := ok_inj_l hout; subst h
    exact ⟨by simp [HasTr.tr, mapCoreResult, mapSlice_id_rs], fun _ _ => trivial⟩

private theorem pa_sample_block_validated_lift_rs
    {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (row : U8) (framed : Slice U8) :
    LiftOkWith (fun p => (mapCoreResult id trR1WireError p.1, trSemanticTranscript h2 p.2))
      (fun p => p.2.hash = h1)
      (ProverAspis.r1_wire.SemanticTranscript.sample_block_validated d1 t row framed)
      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated d2
        (trSemanticTranscript h2 t) row framed) := by
  unfold ProverAspis.r1_wire.SemanticTranscript.sample_block_validated
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated
  simp only [trSemanticTranscript, Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.ite
  · intro _; intro out hout; have h := ok_inj_l hout; subst h; exact ⟨rfl, ht⟩
  · intro _; rw [ht]
    intro res hres
    obtain ⟨ab, hab, hres⟩ := ok_of_bind_ok_l hres
    rw [← hd.digest_eq, hab, bind_ok]
    obtain ⟨bl, hbl, hres⟩ := ok_of_bind_ok_l hres
    rw [← hd.digest_eq, hbl, bind_ok]
    obtain ⟨st, hst, hres⟩ := ok_of_bind_ok_l hres
    rw [← hd.digest_eq, hst, bind_ok]
    have h := ok_inj_l hres; subst h
    exact ⟨rfl, rfl⟩

private theorem pa_circle_validated_lift_adopted
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (rec : ProverAspis.r1_wire.ValidatedRecord)
    (hrow2526 : rec.row = 25#u8 ∨ rec.row = 26#u8)
    (z : ProverAspis.aspis_core.circle.SecureCirclePoint)
    (t' : ProverAspis.r1_wire.SemanticTranscript H1)
    (hpa : ProverAspis.r1_wire.SemanticTranscript.circle_validated d1 t rec = ok (.Ok z, t')) :
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated d2
      (trSemanticTranscript h2 t) (trValidatedRecord rec) =
      ok (.Ok (trSecureCirclePoint z), trSemanticTranscript h2 t') ∧
    HasCanon.canon z ∧ t'.hash = h1 := by
  rcases rec with ⟨row, framed⟩
  dsimp only at hrow2526
  rcases hrow2526 with rfl | rfl
  · rw [circle_validated_row25_pa] at hpa
    dsimp only [trValidatedRecord]
    rw [circle_validated_row25_x1]
    obtain ⟨⟨r, t1⟩, hr, hpa⟩ := ok_of_bind_ok_l hpa
    obtain ⟨hr_x1, ht1_h⟩ := pa_sample_block_validated_lift_rs hd t ht 25#u8 framed (r, t1) hr
    rw [hr_x1, bind_ok]
    cases r with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at hpa
    | Ok blk =>
      dsimp only [mapCoreResult]
      rw [let_prod_branch_ok_rs] at hpa ⊢; dsimp only at hpa ⊢
      obtain ⟨scp, hscp, hpa⟩ := ok_of_bind_ok_l hpa
      obtain ⟨hscp_x1, hscp_c⟩ := pa_circle_sample_lift_adopted blk .First scp hscp
      dsimp only [id, trCircleRow] at hscp_x1 ⊢
      rw [hscp_x1, bind_ok]
      have heq := ok_inj_l hpa
      have h1' : scp = z := by injection heq with h1 _; injection h1
      have h2' : t1 = t' := by injection heq
      subst h1'; subst h2'
      exact ⟨rfl, hscp_c, ht1_h⟩
  · rw [circle_validated_row26_pa] at hpa
    dsimp only [trValidatedRecord]
    rw [circle_validated_row26_x1]
    obtain ⟨⟨r, t1⟩, hr, hpa⟩ := ok_of_bind_ok_l hpa
    obtain ⟨hr_x1, ht1_h⟩ := pa_sample_block_validated_lift_rs hd t ht 26#u8 framed (r, t1) hr
    rw [hr_x1, bind_ok]
    cases r with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at hpa
    | Ok blk =>
      dsimp only [mapCoreResult]
      rw [let_prod_branch_ok_rs] at hpa ⊢; dsimp only at hpa ⊢
      obtain ⟨scp, hscp, hpa⟩ := ok_of_bind_ok_l hpa
      obtain ⟨hscp_x1, hscp_c⟩ := pa_circle_sample_lift_adopted blk .Second scp hscp
      dsimp only [id, trCircleRow] at hscp_x1 ⊢
      rw [hscp_x1, bind_ok]
      have heq := ok_inj_l hpa
      have h1' : scp = z := by injection heq with h1 _; injection h1
      have h2' : t1 = t' := by injection heq
      subst h1'; subst h2'
      exact ⟨rfl, hscp_c, ht1_h⟩


theorem pa_r1_semantic_verify_unobserved_ok_implies_x1_adopted
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBoxX1 : X1BoxClaims3Ok)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (bytes : Slice U8)
    (v : ProverAspis.r1_semantic.Verified H1)
    (hpa : ProverAspis.r1_semantic.verify_unobserved d1 pub bytes h1 = ok (.Ok v)) :
    AspisX1.aspis_r1_cost_probe.r1_semantic.verify_unobserved d2 (trPublic pub) bytes h2 =
      ok (.Ok (trVerified h2 v)) ∧
    CanonVerified v ∧ v.transcript.hash = h1 := by
  unfold ProverAspis.r1_semantic.verify_unobserved at hpa
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_unobserved
  obtain ⟨r0, hr0, hpa⟩ := ok_of_bind_ok_l hpa
  cases r0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hpa
  | Ok p =>
    have hr0_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.parse bytes = ok (.Ok (trPrefix p)) :=
      (pa_prefix_parse_lift bytes (.Ok p) hr0).1
    rw [hr0_x1, bind_ok]
    rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
    obtain ⟨r1, hr1, hpa⟩ := ok_of_bind_ok_l hpa
    cases r1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at hpa
    | Ok t0 =>
      have hpub_fee : CanonPublicFee pub := canonPublicFee_of_pa_public_transcript hr1
      obtain ⟨hr1_x1, ht0_h⟩ := pa_public_transcript_lift hd pub p.c1_root (.Ok t0) hr1
      have hr1_x1' : AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript d2 (trPublic pub) h2 (trPrefix p).c1_root =
          ok (.Ok (trSemanticTranscript h2 t0)) := hr1_x1
      rw [hr1_x1', bind_ok]
      rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
      obtain ⟨⟨r2, t1⟩, hr2, hpa⟩ := ok_of_bind_ok_l hpa
      cases r2 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at hpa
      | Ok ch =>
        obtain ⟨hr2_x1, hch_c, ht1_h⟩ := pa_r1_wire_begin_lift hd p t0 ht0_h (.Ok ch, t1) hr2
        have hr2_x1' : AspisX1.aspis_r1_cost_probe.r1_wire.begin d2 (trPrefix p) (trSemanticTranscript h2 t0) =
            ok (.Ok (trChallenges ch), trSemanticTranscript h2 t1) := hr2_x1
        rw [hr2_x1', bind_ok]
        rw [let_prod_branch_ok_rs] at hpa ⊢; dsimp only at hpa ⊢
        unfold ProverAspis.r1_semantic.verify_finish_unobserved at hpa
        unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved
        obtain ⟨rr, hrr, hpa⟩ := ok_of_bind_ok_l hpa
        cases rr with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hpa
        | Ok tup =>
          rcases tup with ⟨running, alpha, t2, rc⟩
          obtain ⟨hrr_x1, hrun_c, halpha_c, ht2_h⟩ :=
            pa_semantic_rounds_ok_implies_x1 hd p t1 ht1_h running alpha t2 rc hrr
          rw [hrr_x1, bind_ok]
          rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
          rw [let_prod4_rs] at hpa; rw [let_prod3_rs]
          obtain ⟨rcl, hrcl, hpa⟩ := ok_of_bind_ok_l hpa
          cases rcl with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok] at hpa
          | Ok claims =>
            obtain ⟨hrcl_x1, hcl_c⟩ := pa_r1_semantic_claims_ok_implies_x1 hResX1 hSmallX1 hBoxX1 p claims hrcl
            rw [hrcl_x1, bind_ok]
            rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
            obtain ⟨rt, hrt, hpa⟩ := ok_of_bind_ok_l hpa
            cases rt with
            | Err _ => simp [core.result.Result.map_err,
                ProverAspis.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
                ProverAspis.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok] at hpa
            | Ok term =>
              -- DISCHARGED via CpVerif.TerminalBridge.pa_terminal_qm31_ok_implies_x1!
              obtain ⟨hrt_x1, hterm_c⟩ :=
                TerminalBridge.pa_terminal_qm31_ok_implies_x1 hco htz
                  pub hpub_fee claims alpha ch term hcl_c halpha_c hch_c hrt
              rw [hrt_x1, bind_ok]
              simp only [core.result.Result.map_err, bind_ok] at hpa ⊢
              rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
              have hfrom16 : LiftOk
                  (core.array.from_fn 16#usize
                    (ProverAspis.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d1) claims)
                  (core.array.from_fn _
                    (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d2)
                    (mapArray (mapArray trQM31) claims)) := by
                intro a_pa ha_pa
                have hpa_s := core.array.from_fn.spec_stateless 16#usize
                  (ProverAspis.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d1) claims
                  (post := fun j p => (∀ hj : j < 16, p.1 = (claims.val[0]'(by simp)).val[j]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega)) ∧ p.2 = claims)
                  (by intro i hi
                      have hi16 : i.val < 16 := hi
                      unfold ProverAspis.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                        ProverAspis.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                      dsimp only
                      have h0 : Array.index_usize claims 0#usize = ok (claims.val[0]'(by simp)) := by simp [Array.index_usize]
                      have hi' : Array.index_usize (claims.val[0]'(by simp)) i = ok ((claims.val[0]'(by simp)).val[i.val]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega)) := by
                        simp [Array.index_usize, show i.val < 29 by omega]
                      rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                  (by intro _ _ hv; exact hv.2)
                obtain ⟨a_pa', ha_pa', hget_pa⟩ := wp_to_ok_l hpa_s
                have haeq : a_pa = a_pa' := ok_inj_l (ha_pa.symm.trans ha_pa'); subst haeq
                have hx1_s := core.array.from_fn.spec_stateless 16#usize
                  (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d2)
                  (mapArray (mapArray trQM31) claims)
                  (post := fun j p => (∀ hj : j < 16, p.1 = trQM31 ((claims.val[0]'(by simp)).val[j]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega))) ∧ p.2 = mapArray (mapArray trQM31) claims)
                  (by intro i hi
                      have hi16 : i.val < 16 := hi
                      unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                        AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                      dsimp only
                      have h0 : Array.index_usize (mapArray (mapArray trQM31) claims) 0#usize =
                          ok (mapArray trQM31 (claims.val[0]'(by simp))) := by simp [Array.index_usize, mapArray_val]
                      have hi' : Array.index_usize (mapArray trQM31 (claims.val[0]'(by simp))) i =
                          ok (trQM31 ((claims.val[0]'(by simp)).val[i.val]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega))) := by
                        simp [Array.index_usize, mapArray_val, show i.val < 29 by omega]
                      rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                  (by intro _ _ hv; exact hv.2)
                obtain ⟨a_x1, ha_x1, hget_x1⟩ := wp_to_ok_l hx1_s
                dsimp only at hget_pa hget_x1
                refine ⟨?_, ?_⟩
                · have hax : a_x1 = mapArray trQM31 a_pa := by
                    apply array_eq_of_val_eq_l; apply List.ext_getElem (by simp)
                    intro j hj1 _
                    have hj16 : j < 16 := by simpa using hj1
                    simp only [mapArray_val, List.getElem_map]
                    rw [(hget_x1 j (by simpa using hj16)).1 hj16, (hget_pa j (by simpa using hj16)).1 hj16]
                  dsimp only [HasTr.tr]; exact hax ▸ ha_x1
                · intro q hq
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
                  have hj16 : j < 16 := by simpa using hj
                  rw [(hget_pa j (by simpa using hj16)).1 hj16]
                  exact hcl_c _ (List.getElem_mem _) _ (List.getElem_mem _)
              have hfrom10 : LiftOk
                  (core.array.from_fn 10#usize
                    (ProverAspis.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d1) claims)
                  (core.array.from_fn _
                    (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d2)
                    (mapArray (mapArray trQM31) claims)) := by
                intro a_pa ha_pa
                have hpa_s := core.array.from_fn.spec_stateless 10#usize
                  (ProverAspis.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d1) claims
                  (post := fun j p => (∀ hj : j < 10, p.1 = (claims.val[0]'(by simp)).val[16 + j]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega)) ∧ p.2 = claims)
                  (by intro i hi
                      have hi10 : i.val < 10 := hi
                      unfold ProverAspis.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                        ProverAspis.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                      dsimp only; simp only [Aeneas.Std.lift, bind_ok]
                      have hadd : (Usize.wrapping_add 16#usize i).val = 16 + i.val := by
                        have := hsz_usize_rs
                        unfold Usize.wrapping_add
                        rw [UScalar.wrapping_add_val_eq]
                        have h16 : (16#usize : Usize).val = 16 := rfl; rw [h16]
                        exact Nat.mod_eq_of_lt (by omega)
                      have h0 : Array.index_usize claims 0#usize = ok (claims.val[0]'(by simp)) := by simp [Array.index_usize]
                      have hi' : Array.index_usize (claims.val[0]'(by simp)) (Usize.wrapping_add 16#usize i) =
                          ok ((claims.val[0]'(by simp)).val[16 + i.val]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega)) := by
                        simp [Array.index_usize, hadd, show 16 + i.val < 29 by omega]
                      rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                  (by intro _ _ hv; exact hv.2)
                obtain ⟨a_pa', ha_pa', hget_pa⟩ := wp_to_ok_l hpa_s
                have haeq : a_pa = a_pa' := ok_inj_l (ha_pa.symm.trans ha_pa'); subst haeq
                have hx1_s := core.array.from_fn.spec_stateless 10#usize
                  (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d2)
                  (mapArray (mapArray trQM31) claims)
                  (post := fun j p => (∀ hj : j < 10, p.1 = trQM31 ((claims.val[0]'(by simp)).val[16 + j]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega))) ∧ p.2 = mapArray (mapArray trQM31) claims)
                  (by intro i hi
                      have hi10 : i.val < 10 := hi
                      unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                        AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                      dsimp only; simp only [Aeneas.Std.lift, bind_ok]
                      have hadd : (Usize.wrapping_add 16#usize i).val = 16 + i.val := by
                        have := hsz_usize_rs
                        unfold Usize.wrapping_add
                        rw [UScalar.wrapping_add_val_eq]
                        have h16 : (16#usize : Usize).val = 16 := rfl; rw [h16]
                        exact Nat.mod_eq_of_lt (by omega)
                      have h0 : Array.index_usize (mapArray (mapArray trQM31) claims) 0#usize =
                          ok (mapArray trQM31 (claims.val[0]'(by simp))) := by simp [Array.index_usize, mapArray_val]
                      have hi' : Array.index_usize (mapArray trQM31 (claims.val[0]'(by simp))) (Usize.wrapping_add 16#usize i) =
                          ok (trQM31 ((claims.val[0]'(by simp)).val[16 + i.val]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega))) := by
                        simp [Array.index_usize, mapArray_val, hadd, show 16 + i.val < 29 by omega]
                      rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                  (by intro _ _ hv; exact hv.2)
                obtain ⟨a_x1, ha_x1, hget_x1⟩ := wp_to_ok_l hx1_s
                dsimp only at hget_pa hget_x1
                refine ⟨?_, ?_⟩
                · have hax : a_x1 = mapArray trQM31 a_pa := by
                    apply array_eq_of_val_eq_l; apply List.ext_getElem (by simp)
                    intro j hj1 _
                    have hj10 : j < 10 := by simpa using hj1
                    simp only [mapArray_val, List.getElem_map]
                    rw [(hget_x1 j (by simpa using hj10)).1 hj10, (hget_pa j (by simpa using hj10)).1 hj10]
                  dsimp only [HasTr.tr]; exact hax ▸ ha_x1
                · intro q hq
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
                  have hj10 : j < 10 := by simpa using hj
                  rw [(hget_pa j (by simpa using hj10)).1 hj10]
                  exact hcl_c _ (List.getElem_mem _) _ (List.getElem_mem _)
              obtain ⟨a16, ha16, hpa⟩ := ok_of_bind_ok_l hpa
              obtain ⟨ha16_x1, ha16_c⟩ := hfrom16 a16 ha16
              dsimp only [HasTr.tr] at ha16_x1; rw [ha16_x1, bind_ok]
              obtain ⟨a10, ha10, hpa⟩ := ok_of_bind_ok_l hpa
              obtain ⟨ha10_x1, ha10_c⟩ := hfrom10 a10 ha10
              dsimp only [HasTr.tr] at ha10_x1; rw [ha10_x1, bind_ok]
              obtain ⟨cl0, hcl0, hpa⟩ := ok_of_bind_ok_l hpa
              obtain ⟨hcl0_x1, hcl0_c⟩ := LiftOk.array_index_usize claims 0#usize hcl_c cl0 hcl0
              dsimp only [HasTr.tr] at hcl0_x1; rw [hcl0_x1, bind_ok]
              obtain ⟨eg, heg, hpa⟩ := ok_of_bind_ok_l hpa
              obtain ⟨heg_x1, heg_c⟩ := LiftOk.array_index_usize cl0 27#usize hcl0_c eg heg
              dsimp only [HasTr.tr] at heg_x1; rw [heg_x1, bind_ok]
              obtain ⟨mask, hmask, hpa⟩ := ok_of_bind_ok_l hpa
              obtain ⟨hmask_x1, hmask_c⟩ :=
                pa_state_only_selected_mask_value_lift a16 ha16_c a10 ha10_c eg heg_c alpha halpha_c mask hmask
              dsimp only [HasTr.tr] at hmask_x1; rw [hmask_x1, bind_ok]
              obtain ⟨r4, hr4, hpa⟩ := ok_of_bind_ok_l hpa
              cases r4 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at hpa
              | Ok vr25 =>
                have hr4_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record (trPrefix p) 25#u8 =
                    ok (.Ok (trValidatedRecord vr25)) :=
                  (pa_prefix_validated_record_lift p 25#u8 (.Ok vr25) hr4).1
                have hvr25_row : vr25.row = 25#u8 := by
                  unfold ProverAspis.r1_wire.Prefix.validated_record at hr4
                  obtain ⟨rec, hrec, hr4⟩ := ok_of_bind_ok_l hr4
                  cases rec with
                  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame.from] at hr4
                  | Ok s =>
                    rw [branch_ok_bind_rs] at hr4; dsimp only at hr4
                    have h := ok_inj_l hr4; injection h with h; rw [← h]
                rw [hr4_x1, bind_ok]
                rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
                obtain ⟨r5, hr5, hpa⟩ := ok_of_bind_ok_l hpa
                cases r5 with
                | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from, bind_tc_ok] at hpa
                | Ok extra =>
                  obtain ⟨hr5_x1, hextra_idx⟩ := pa_decode_k_ok_implies_x1 29#usize vr25 87#usize extra (by decide) hr5
                  have hextra_c : HasCanon.canon extra := by
                    intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                    exact hextra_idx j (by simpa using hj)
                  rw [hr5_x1, bind_ok]
                  rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
                  obtain ⟨q1, hq1, hpa⟩ := ok_of_bind_ok_l hpa
                  obtain ⟨hq1_x1, hq1_c⟩ := qm31_mul_lift ch.eta term hch_c.2.2.2.2.2 hterm_c q1 hq1
                  dsimp only [HasTr.tr] at hq1_x1
                  rw [show (trChallenges ch).eta = trQM31 ch.eta from rfl, hq1_x1, bind_ok]
                  obtain ⟨q2, hq2, hpa⟩ := ok_of_bind_ok_l hpa
                  obtain ⟨hq2_x1, hq2_c⟩ := qm31_add_lift mask q1 hmask_c hq1_c q2 hq2
                  dsimp only [HasTr.tr] at hq2_x1; rw [hq2_x1, bind_ok]
                  obtain ⟨q3, hq3, hpa⟩ := ok_of_bind_ok_l hpa
                  obtain ⟨hq3_x1, hq3_c⟩ := LiftOk.array_index_usize extra 28#usize hextra_c q3 hq3
                  dsimp only [HasTr.tr] at hq3_x1; rw [hq3_x1, bind_ok]
                  obtain ⟨mterm, hmterm, hpa⟩ := ok_of_bind_ok_l hpa
                  obtain ⟨hmterm_x1, _⟩ := qm31_add_lift q2 q3 hq2_c hq3_c mterm hmterm
                  dsimp only [HasTr.tr] at hmterm_x1; rw [hmterm_x1, bind_ok]
                  obtain ⟨b, hb, hpa⟩ := ok_of_bind_ok_l hpa
                  rw [← pa_qm31_ne_eq_rs, hb, bind_ok]
                  cases b with
                  | true => cases ok_inj_l hpa
                  | false =>
                    rw [if_neg (by decide : ¬ (false = true))] at hpa ⊢
                    have hst_pa : ProverAspis.r1_wire.SemanticTranscript.impl.state d1 t2 = ok t2.state := rfl
                    have hst_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.impl.state d2 (trSemanticTranscript h2 t2) = ok t2.state := rfl
                    rw [hst_pa, bind_ok] at hpa; rw [hst_x1, bind_ok]
                    rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
                    obtain ⟨⟨r6, t3⟩, hr6, hpa⟩ := ok_of_bind_ok_l hpa
                    cases r6 with
                    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame.from, bind_tc_ok] at hpa
                    | Ok z0 =>
                      obtain ⟨hr6_x1, hz0_c, ht3_h⟩ :=
                        pa_circle_validated_lift_adopted hd t2 ht2_h vr25 (.inl hvr25_row) z0 t3 hr6
                      rw [hr6_x1, bind_ok]
                      rw [let_prod_branch_ok_rs] at hpa ⊢; dsimp only at hpa ⊢
                      obtain ⟨r7, hr7, hpa⟩ := ok_of_bind_ok_l hpa
                      cases r7 with
                      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame.from, bind_tc_ok] at hpa
                      | Ok vr26 =>
                        have hr7_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record (trPrefix p) 26#u8 =
                            ok (.Ok (trValidatedRecord vr26)) :=
                          (pa_prefix_validated_record_lift p 26#u8 (.Ok vr26) hr7).1
                        have hvr26_row : vr26.row = 26#u8 := by
                          unfold ProverAspis.r1_wire.Prefix.validated_record at hr7
                          obtain ⟨rec, hrec, hr7⟩ := ok_of_bind_ok_l hr7
                          cases rec with
                          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                              core.convert.FromSame.from] at hr7
                          | Ok s =>
                            rw [branch_ok_bind_rs] at hr7; dsimp only at hr7
                            have h := ok_inj_l hr7; injection h with h; rw [← h]
                        rw [hr7_x1, bind_ok]
                        rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
                        obtain ⟨r8, hr8, hpa⟩ := ok_of_bind_ok_l hpa
                        cases r8 with
                        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame.from, bind_tc_ok] at hpa
                        | Ok bz1 =>
                          obtain ⟨hr8_x1, hbz1_idx⟩ := pa_decode_k_ok_implies_x1 29#usize vr26 0#usize bz1 (by decide) hr8
                          have hbz1_c : HasCanon.canon bz1 := by
                            intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                            exact hbz1_idx j (by simpa using hj)
                          rw [hr8_x1, bind_ok]
                          rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
                          rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
                          obtain ⟨⟨r9, t4⟩, hr9, hpa⟩ := ok_of_bind_ok_l hpa
                          cases r9 with
                          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                              core.convert.FromSame.from, bind_tc_ok] at hpa
                          | Ok z1 =>
                            obtain ⟨hr9_x1, hz1_c, ht4_h⟩ :=
                              pa_circle_validated_lift_adopted hd t3 ht3_h vr26 (.inr hvr26_row) z1 t4 hr9
                            rw [hr9_x1, bind_ok]
                            rw [let_prod_branch_ok_rs] at hpa ⊢; dsimp only at hpa ⊢
                            obtain ⟨b1, hb1, hpa⟩ := ok_of_bind_ok_l hpa
                            rw [← pa_scp_eq_eq_rs, hb1, bind_ok]
                            cases b1 with
                            | true => cases ok_inj_l hpa
                            | false =>
                              rw [if_neg (by decide : ¬ (false = true))] at hpa ⊢
                              obtain ⟨r10, hr10, hpa⟩ := ok_of_bind_ok_l hpa
                              cases r10 with
                              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                  core.convert.FromSame.from, bind_tc_ok] at hpa
                              | Ok pay2 =>
                                have hr10_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.payload (trPrefix p) 2#u8 =
                                    ok (.Ok pay2) := by
                                  simpa [HasTr.tr, mapCoreResult, mapSlice_id_rs] using (pa_prefix_payload_lift_rs p 2#u8 (.Ok pay2) hr10).1
                                rw [hr10_x1, bind_ok]
                                rw [branch_ok_bind_rs] at hpa ⊢; dsimp only at hpa ⊢
                                obtain ⟨r11, hr11, hpa⟩ := ok_of_bind_ok_l hpa
                                rw [hr11, bind_ok]
                                obtain ⟨a3, ha3, hpa⟩ := ok_of_bind_ok_l hpa
                                rw [ha3, bind_ok]
                                have hv_eq : ({
                                    roots := Array.make 2#usize [p.c1_root, a3]
                                    challenges := ch
                                    alpha := alpha
                                    claims := claims
                                    extra := extra
                                    before_z1 := bz1
                                    state_before_z0 := t2.state
                                    z := Array.make 2#usize [z0, z1]
                                    transcript := t4
                                    round_checks := rc
                                    terminal := term
                                    masked_terminal := mterm
                                  } : ProverAspis.r1_semantic.Verified H1) = v := by
                                  have := ok_inj_l hpa; injection this
                                subst hv_eq
                                refine ⟨?_, ⟨hch_c, halpha_c, hcl_c, hextra_c, hbz1_c, ?_⟩, ht4_h⟩
                                · apply congrArg ok; apply congrArg core.result.Result.Ok
                                  unfold trVerified; congr 1
                                · intro zp hzp
                                  have hzl : (Array.make 2#usize [z0, z1]).val = [z0, z1] := rfl
                                  change zp ∈ (Array.make 2#usize [z0, z1]).val at hzp
                                  rw [hzl] at hzp
                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp
                                  rcases hzp with rfl | rfl <;> assumption


theorem x1_r1_semantic_verify_unobserved_ok_implies_pa_adopted
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (bytes : Slice U8)
    (v_x1 : AspisX1.aspis_r1_cost_probe.r1_semantic.Verified H2)
    (hx1 : AspisX1.aspis_r1_cost_probe.r1_semantic.verify_unobserved d2 (trPublic pub) bytes h2 = ok (.Ok v_x1)) :
    ∃ v_pa : ProverAspis.r1_semantic.Verified H1,
      ProverAspis.r1_semantic.verify_unobserved d1 pub bytes h1 = ok (.Ok v_pa) ∧
      trVerified h2 v_pa = v_x1 ∧
      CanonVerified v_pa ∧ v_pa.transcript.hash = h1 := by
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_unobserved at hx1
  unfold ProverAspis.r1_semantic.verify_unobserved
  obtain ⟨r0_x1, hr0_x1, hx1⟩ := ok_of_bind_ok_l hx1
  obtain ⟨r0_pa, hr0_pa, htr0, _⟩ := pa_prefix_parse_rev bytes r0_x1 hr0_x1
  dsimp only [HasTr.tr] at htr0; subst htr0
  rw [hr0_pa, bind_ok]
  cases r0_pa with
  | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hx1
  | Ok p =>
    have hvp : ValidPrefixRecords p := validPrefixRecords_of_pa_prefix_parse bytes p hr0_pa
    dsimp only [mapCoreResult] at hx1
    rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
    obtain ⟨r1_x1, hr1_x1, hx1⟩ := ok_of_bind_ok_l hx1
    obtain ⟨r1_pa, hr1_pa, htr1, hr1_h⟩ := pa_public_transcript_rev hd pub p.c1_root r1_x1 hr1_x1
    subst htr1
    rw [hr1_pa, bind_ok]
    cases r1_pa with
    | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at hx1
    | Ok t0 =>
      have hpub_fee : CanonPublicFee pub := canonPublicFee_of_pa_public_transcript hr1_pa
      dsimp only [mapCoreResult] at hx1
      rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
      obtain ⟨⟨r2_x1, t1_x1⟩, hr2_x1, hx1⟩ := ok_of_bind_ok_l hx1
      obtain ⟨⟨r2_pa, t1⟩, hr2_pa, htr2, hr2_c, ht1_h⟩ :=
        pa_r1_wire_begin_rev hd p t0 hr1_h (r2_x1, t1_x1) hr2_x1
      have htr2a : mapCoreResult trChallenges trR1WireError r2_pa = r2_x1 := congrArg Prod.fst htr2
      have htr2b : trSemanticTranscript h2 t1 = t1_x1 := congrArg Prod.snd htr2
      subst htr2a; subst htr2b
      rw [hr2_pa, bind_ok]
      cases r2_pa with
      | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at hx1
      | Ok ch =>
        dsimp only [mapCoreResult] at hx1
        rw [let_prod_branch_ok_rs] at hx1 ⊢; dsimp only at hx1 ⊢
        unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved at hx1
        unfold ProverAspis.r1_semantic.verify_finish_unobserved
        obtain ⟨rr_x1, hrr_x1, hx1⟩ := ok_of_bind_ok_l hx1
        cases rr_x1 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hx1
        | Ok tup_x1 =>
          rcases tup_x1 with ⟨run_x1, alpha_x1, t2_x1⟩
          obtain ⟨running, alpha, t2, rc, hrr_pa, hrun_tr, halpha_tr, ht2_tr, hrun_c, halpha_c, ht2_h⟩ :=
            x1_semantic_rounds_ok_implies_pa hd p hvp t1 ht1_h run_x1 alpha_x1 t2_x1 hrr_x1
          subst hrun_tr; subst halpha_tr; subst ht2_tr
          rw [hrr_pa, bind_ok]
          rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
          rw [let_prod3_rs] at hx1; rw [let_prod4_rs]
          obtain ⟨rcl_x1, hrcl_x1, hx1⟩ := ok_of_bind_ok_l hx1
          cases rcl_x1 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok] at hx1
          | Ok claims_x1 =>
            obtain ⟨claims, hrcl_pa, hcl_tr, hcl_c⟩ :=
              x1_r1_semantic_claims_ok_implies_pa hResPA hSmallPA hBoxPA p hvp claims_x1 hrcl_x1
            subst hcl_tr
            rw [hrcl_pa, bind_ok]
            rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
            obtain ⟨rt_x1, hrt_x1, hx1⟩ := ok_of_bind_ok_l hx1
            cases rt_x1 with
            | Err _ => simp [core.result.Result.map_err,
                AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
                AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok] at hx1
            | Ok term_x1 =>
              -- DISCHARGED via CpVerif.TerminalBridge.x1_terminal_qm31_ok_implies_pa!
              obtain ⟨hrt_pa, hterm_c⟩ :=
                TerminalBridge.x1_terminal_qm31_ok_implies_pa hco htz
                  pub hpub_fee claims alpha ch term_x1 hcl_c halpha_c hr2_c hrt_x1
              let term := untrQM31 term_x1
              have hterm_tr : trQM31 term = term_x1 := trQM31_untrQM31 term_x1
              rw [hrt_pa, bind_ok]
              simp only [core.result.Result.map_err, bind_ok] at hx1 ⊢
              rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
              -- `from_fn 16` & `from_fn 10`
              have hfrom16_pa := core.array.from_fn.spec_stateless 16#usize
                (ProverAspis.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d1) claims
                (post := fun j p => (∀ hj : j < 16, p.1 = (claims.val[0]'(by simp)).val[j]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega)) ∧ p.2 = claims)
                (by intro i hi
                    have hi16 : i.val < 16 := hi
                    unfold ProverAspis.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                      ProverAspis.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                    dsimp only
                    have h0 : Array.index_usize claims 0#usize = ok (claims.val[0]'(by simp)) := by simp [Array.index_usize]
                    have hi' : Array.index_usize (claims.val[0]'(by simp)) i = ok ((claims.val[0]'(by simp)).val[i.val]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega)) := by
                      simp [Array.index_usize, show i.val < 29 by omega]
                    rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                (by intro _ _ hv; exact hv.2)
              obtain ⟨a16, ha16_pa, hget16_pa⟩ := wp_to_ok_l hfrom16_pa
              dsimp only at hget16_pa
              have ha16_c : HasCanon.canon a16 := by
                intro q hq; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
                have hj16 : j < 16 := by simpa using hj
                rw [(hget16_pa j (by simpa using hj16)).1 hj16]
                exact hcl_c _ (List.getElem_mem _) _ (List.getElem_mem _)
              have hfrom16_x1 := core.array.from_fn.spec_stateless 16#usize
                (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d2)
                (mapArray (mapArray trQM31) claims)
                (post := fun j p => (∀ hj : j < 16, p.1 = trQM31 ((claims.val[0]'(by simp)).val[j]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega))) ∧ p.2 = mapArray (mapArray trQM31) claims)
                (by intro i hi
                    have hi16 : i.val < 16 := hi
                    unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                      AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                    dsimp only
                    have h0 : Array.index_usize (mapArray (mapArray trQM31) claims) 0#usize =
                        ok (mapArray trQM31 (claims.val[0]'(by simp))) := by simp [Array.index_usize, mapArray_val]
                    have hi' : Array.index_usize (mapArray trQM31 (claims.val[0]'(by simp))) i =
                        ok (trQM31 ((claims.val[0]'(by simp)).val[i.val]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega))) := by
                      simp [Array.index_usize, mapArray_val, show i.val < 29 by omega]
                    rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                (by intro _ _ hv; exact hv.2)
              obtain ⟨a16_x1', ha16_x1', hget16_x1⟩ := wp_to_ok_l hfrom16_x1
              dsimp only at hget16_x1
              have ha16_tr : a16_x1' = mapArray trQM31 a16 := by
                apply array_eq_of_val_eq_l; apply List.ext_getElem (by simp)
                intro j hj1 _; have hj16 : j < 16 := by simpa using hj1
                simp only [mapArray_val, List.getElem_map]
                rw [(hget16_x1 j (by simpa using hj16)).1 hj16, (hget16_pa j (by simpa using hj16)).1 hj16]
              rw [ha16_tr] at ha16_x1'
              rw [ha16_x1', bind_ok] at hx1; rw [ha16_pa, bind_ok]
              have hfrom10_pa := core.array.from_fn.spec_stateless 10#usize
                (ProverAspis.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d1) claims
                (post := fun j p => (∀ hj : j < 10, p.1 = (claims.val[0]'(by simp)).val[16 + j]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega)) ∧ p.2 = claims)
                (by intro i hi
                    have hi10 : i.val < 10 := hi
                    unfold ProverAspis.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                      ProverAspis.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                    dsimp only; simp only [Aeneas.Std.lift, bind_ok]
                    have hadd : (Usize.wrapping_add 16#usize i).val = 16 + i.val := by
                      have := hsz_usize_rs
                      unfold Usize.wrapping_add
                      rw [UScalar.wrapping_add_val_eq]
                      have h16 : (16#usize : Usize).val = 16 := rfl; rw [h16]
                      exact Nat.mod_eq_of_lt (by omega)
                    have h0 : Array.index_usize claims 0#usize = ok (claims.val[0]'(by simp)) := by simp [Array.index_usize]
                    have hi' : Array.index_usize (claims.val[0]'(by simp)) (Usize.wrapping_add 16#usize i) =
                        ok ((claims.val[0]'(by simp)).val[16 + i.val]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega)) := by
                      simp [Array.index_usize, hadd, show 16 + i.val < 29 by omega]
                    rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                (by intro _ _ hv; exact hv.2)
              obtain ⟨a10, ha10_pa, hget10_pa⟩ := wp_to_ok_l hfrom10_pa
              dsimp only at hget10_pa
              have ha10_c : HasCanon.canon a10 := by
                intro q hq; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
                have hj10 : j < 10 := by simpa using hj
                rw [(hget10_pa j (by simpa using hj10)).1 hj10]
                exact hcl_c _ (List.getElem_mem _) _ (List.getElem_mem _)
              have hfrom10_x1 := core.array.from_fn.spec_stateless 10#usize
                (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d2)
                (mapArray (mapArray trQM31) claims)
                (post := fun j p => (∀ hj : j < 10, p.1 = trQM31 ((claims.val[0]'(by simp)).val[16 + j]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega))) ∧ p.2 = mapArray (mapArray trQM31) claims)
                (by intro i hi
                    have hi10 : i.val < 10 := hi
                    unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                      AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                    dsimp only; simp only [Aeneas.Std.lift, bind_ok]
                    have hadd : (Usize.wrapping_add 16#usize i).val = 16 + i.val := by
                      have := hsz_usize_rs
                      unfold Usize.wrapping_add
                      rw [UScalar.wrapping_add_val_eq]
                      have h16 : (16#usize : Usize).val = 16 := rfl; rw [h16]
                      exact Nat.mod_eq_of_lt (by omega)
                    have h0 : Array.index_usize (mapArray (mapArray trQM31) claims) 0#usize =
                        ok (mapArray trQM31 (claims.val[0]'(by simp))) := by simp [Array.index_usize, mapArray_val]
                    have hi' : Array.index_usize (mapArray trQM31 (claims.val[0]'(by simp))) (Usize.wrapping_add 16#usize i) =
                        ok (trQM31 ((claims.val[0]'(by simp)).val[16 + i.val]'(by rw [(claims.val[0]'(by simp)).property]; simp; omega))) := by
                      simp [Array.index_usize, mapArray_val, hadd, show 16 + i.val < 29 by omega]
                    rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                (by intro _ _ hv; exact hv.2)
              obtain ⟨a10_x1', ha10_x1', hget10_x1⟩ := wp_to_ok_l hfrom10_x1
              dsimp only at hget10_x1
              have ha10_tr : a10_x1' = mapArray trQM31 a10 := by
                apply array_eq_of_val_eq_l; apply List.ext_getElem (by simp)
                intro j hj1 _; have hj10 : j < 10 := by simpa using hj1
                simp only [mapArray_val, List.getElem_map]
                rw [(hget10_x1 j (by simpa using hj10)).1 hj10, (hget10_pa j (by simpa using hj10)).1 hj10]
              rw [ha10_tr] at ha10_x1'
              rw [ha10_x1', bind_ok] at hx1; rw [ha10_pa, bind_ok]
              obtain ⟨cl0_x1, hcl0_x1, hx1⟩ := ok_of_bind_ok_l hx1
              obtain ⟨cl0, hcl0_pa, hcl0_tr, hcl0_c⟩ := RevLiftOk.array_index_usize claims 0#usize hcl_c cl0_x1 hcl0_x1
              dsimp only [HasTr.tr] at hcl0_tr; subst hcl0_tr; rw [hcl0_pa, bind_ok]
              obtain ⟨eg_x1, heg_x1, hx1⟩ := ok_of_bind_ok_l hx1
              obtain ⟨eg, heg_pa, heg_tr, heg_c⟩ := RevLiftOk.array_index_usize cl0 27#usize hcl0_c eg_x1 heg_x1
              dsimp only [HasTr.tr] at heg_tr; subst heg_tr; rw [heg_pa, bind_ok]
              obtain ⟨mask_x1, hmask_x1, hx1⟩ := ok_of_bind_ok_l hx1
              obtain ⟨mask, hmask_pa, hmask_tr, hmask_c⟩ :=
                pa_state_only_selected_mask_value_rev a16 ha16_c a10 ha10_c eg heg_c alpha halpha_c mask_x1 hmask_x1
              dsimp only [HasTr.tr] at hmask_tr; subst hmask_tr; rw [hmask_pa, bind_ok]
              -- Row 25 extra + terminal check + z0
              obtain ⟨r4_x1, hr4_x1, hx1⟩ := ok_of_bind_ok_l hx1
              obtain ⟨r4_pa, hr4_pa, htr4, _⟩ := pa_prefix_validated_record_rev p 25#u8 r4_x1 hr4_x1
              dsimp only [HasTr.tr] at htr4; subst htr4; rw [hr4_pa, bind_ok]
              cases r4_pa with
              | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at hx1
              | Ok vr25 =>
                have hvr25_row : vr25.row = 25#u8 := by
                  unfold ProverAspis.r1_wire.Prefix.validated_record at hr4_pa
                  obtain ⟨rec, _, hr4_pa⟩ := ok_of_bind_ok_l hr4_pa
                  cases rec with
                  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame.from] at hr4_pa
                  | Ok _ =>
                    rw [branch_ok_bind_rs] at hr4_pa; dsimp only at hr4_pa
                    have h := ok_inj_l hr4_pa; injection h with h; rw [← h]
                have hvr25_valid : ∀ s, ProverAspis.r1_wire.ValidatedRecord.payload vr25 = ok s → ValidRecordFields s := by
                  obtain ⟨s0, hs0, hvf⟩ := hvp 25#u8 vr25 (by decide) hr4_pa
                  intro s hs; exact (ok_inj_l (hs.symm.trans hs0)) ▸ hvf
                dsimp only [mapCoreResult] at hx1
                rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
                obtain ⟨r5_x1, hr5_x1, hx1⟩ := ok_of_bind_ok_l hx1
                cases r5_x1 with
                | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from, bind_tc_ok] at hx1
                | Ok extra_x1 =>
                  obtain ⟨extra, hextra_pa, hextra_tr, hextra_c⟩ :=
                    x1_decode_k_ok_implies_pa 29#usize vr25 87#usize extra_x1 (by decide) hvr25_valid hr5_x1
                  subst hextra_tr; rw [hextra_pa, bind_ok]
                  rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
                  obtain ⟨q1_x1, hq1_x1, hx1⟩ := ok_of_bind_ok_l hx1
                  rw [← hterm_tr] at hq1_x1
                  obtain ⟨q1, hq1_pa, hq1_tr, hq1_c⟩ := qm31_mul_rev ch.eta term hr2_c.2.2.2.2.2 hterm_c q1_x1 hq1_x1
                  dsimp only [HasTr.tr] at hq1_tr; subst hq1_tr; rw [hq1_pa, bind_ok]
                  obtain ⟨q2_x1, hq2_x1, hx1⟩ := ok_of_bind_ok_l hx1
                  obtain ⟨q2, hq2_pa, hq2_tr, hq2_c⟩ := qm31_add_rev mask q1 hmask_c hq1_c q2_x1 hq2_x1
                  dsimp only [HasTr.tr] at hq2_tr; subst hq2_tr; rw [hq2_pa, bind_ok]
                  obtain ⟨q3_x1, hq3_x1, hx1⟩ := ok_of_bind_ok_l hx1
                  obtain ⟨q3, hq3_pa, hq3_tr, hq3_c⟩ := RevLiftOk.array_index_usize extra 28#usize hextra_c q3_x1 hq3_x1
                  dsimp only [HasTr.tr] at hq3_tr; subst hq3_tr; rw [hq3_pa, bind_ok]
                  obtain ⟨mterm_x1, hmterm_x1, hx1⟩ := ok_of_bind_ok_l hx1
                  obtain ⟨mterm, hmterm_pa, hmterm_tr, _⟩ := qm31_add_rev q2 q3 hq2_c hq3_c mterm_x1 hmterm_x1
                  dsimp only [HasTr.tr] at hmterm_tr; subst hmterm_tr; rw [hmterm_pa, bind_ok]
                  obtain ⟨b, hb, hx1⟩ := ok_of_bind_ok_l hx1
                  rw [← pa_qm31_ne_eq_rs] at hb; rw [hb, bind_ok]
                  cases b with
                  | true => cases ok_inj_l hx1
                  | false =>
                    rw [if_neg (by decide : ¬ (false = true))] at hx1 ⊢
                    have hst_pa : ProverAspis.r1_wire.SemanticTranscript.impl.state d1 t2 = ok t2.state := rfl
                    have hst_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.impl.state d2 (trSemanticTranscript h2 t2) = ok t2.state := rfl
                    rw [hst_x1, bind_ok] at hx1; rw [hst_pa, bind_ok]
                    rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
                    obtain ⟨⟨r6_x1, t3_x1⟩, hr6_x1, hx1⟩ := ok_of_bind_ok_l hx1
                    cases r6_x1 with
                    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame.from, bind_tc_ok] at hx1
                    | Ok z0_x1 =>
                      obtain ⟨z0, t3, hr6_pa, hz0_tr, ht3_tr, hz0_c, ht3_h⟩ :=
                        pa_circle_validated_rev_adopted hd t2 ht2_h vr25 (.inl hvr25_row) z0_x1 t3_x1 hr6_x1
                      subst hz0_tr; subst ht3_tr; rw [hr6_pa, bind_ok]
                      rw [let_prod_branch_ok_rs] at hx1 ⊢; dsimp only at hx1 ⊢
                      obtain ⟨r7_x1, hr7_x1, hx1⟩ := ok_of_bind_ok_l hx1
                      obtain ⟨r7_pa, hr7_pa, htr7, _⟩ := pa_prefix_validated_record_rev p 26#u8 r7_x1 hr7_x1
                      dsimp only [HasTr.tr] at htr7; subst htr7; rw [hr7_pa, bind_ok]
                      cases r7_pa with
                      | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame.from, bind_tc_ok] at hx1
                      | Ok vr26 =>
                        have hvr26_row : vr26.row = 26#u8 := by
                          unfold ProverAspis.r1_wire.Prefix.validated_record at hr7_pa
                          obtain ⟨rec, _, hr7_pa⟩ := ok_of_bind_ok_l hr7_pa
                          cases rec with
                          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                              core.convert.FromSame.from] at hr7_pa
                          | Ok _ =>
                            rw [branch_ok_bind_rs] at hr7_pa; dsimp only at hr7_pa
                            have h := ok_inj_l hr7_pa; injection h with h; rw [← h]
                        have hvr26_valid : ∀ s, ProverAspis.r1_wire.ValidatedRecord.payload vr26 = ok s → ValidRecordFields s := by
                          obtain ⟨s0, hs0, hvf⟩ := hvp 26#u8 vr26 (by decide) hr7_pa
                          intro s hs; exact (ok_inj_l (hs.symm.trans hs0)) ▸ hvf
                        dsimp only [mapCoreResult] at hx1
                        rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
                        obtain ⟨r8_x1, hr8_x1, hx1⟩ := ok_of_bind_ok_l hx1
                        cases r8_x1 with
                        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame.from, bind_tc_ok] at hx1
                        | Ok bz1_x1 =>
                          obtain ⟨bz1, hbz1_pa, hbz1_tr, hbz1_c⟩ :=
                            x1_decode_k_ok_implies_pa 29#usize vr26 0#usize bz1_x1 (by decide) hvr26_valid hr8_x1
                          subst hbz1_tr; rw [hbz1_pa, bind_ok]
                          rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
                          rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
                          obtain ⟨⟨r9_x1, t4_x1⟩, hr9_x1, hx1⟩ := ok_of_bind_ok_l hx1
                          cases r9_x1 with
                          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                              core.convert.FromSame.from, bind_tc_ok] at hx1
                          | Ok z1_x1 =>
                            obtain ⟨z1, t4, hr9_pa, hz1_tr, ht4_tr, hz1_c, ht4_h⟩ :=
                              pa_circle_validated_rev_adopted hd t3 ht3_h vr26 (.inr hvr26_row) z1_x1 t4_x1 hr9_x1
                            subst hz1_tr; subst ht4_tr; rw [hr9_pa, bind_ok]
                            rw [let_prod_branch_ok_rs] at hx1 ⊢; dsimp only at hx1 ⊢
                            obtain ⟨b1, hb1, hx1⟩ := ok_of_bind_ok_l hx1
                            rw [← pa_scp_eq_eq_rs] at hb1; rw [hb1, bind_ok]
                            cases b1 with
                            | true => cases ok_inj_l hx1
                            | false =>
                              rw [if_neg (by decide : ¬ (false = true))] at hx1 ⊢
                              obtain ⟨r10_x1, hr10_x1, hx1⟩ := ok_of_bind_ok_l hx1
                              obtain ⟨r10_pa, hr10_pa, htr10, _⟩ := pa_prefix_payload_rev p 2#u8 r10_x1 hr10_x1
                              dsimp only [HasTr.tr] at htr10; subst htr10; rw [hr10_pa, bind_ok]
                              cases r10_pa with
                              | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                  core.convert.FromSame.from, bind_tc_ok] at hx1
                              | Ok pay2 =>
                                dsimp only [mapCoreResult, mapSlice_id_rs] at hx1
                                rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
                                obtain ⟨r11, hr11, hx1⟩ := ok_of_bind_ok_l hx1
                                rw [mapSlice_id_rs] at hr11; rw [hr11, bind_ok]
                                obtain ⟨a3, ha3, hx1⟩ := ok_of_bind_ok_l hx1; rw [ha3, bind_ok]
                                have hv_x1_eq : ({
                                    roots := Array.make 2#usize [p.c1_root, a3]
                                    challenges := trChallenges ch
                                    alpha := mapArray trQM31 alpha
                                    claims := mapArray (mapArray trQM31) claims
                                    extra := mapArray trQM31 extra
                                    before_z1 := mapArray trQM31 bz1
                                    state_before_z0 := t2.state
                                    z := Array.make 2#usize [trSecureCirclePoint z0, trSecureCirclePoint z1]
                                    transcript := trSemanticTranscript h2 t4
                                  } : AspisX1.aspis_r1_cost_probe.r1_semantic.Verified H2) = v_x1 := by
                                  have := ok_inj_l hx1; injection this
                                subst hv_x1_eq
                                refine ⟨{
                                    roots := Array.make 2#usize [p.c1_root, a3]
                                    challenges := ch
                                    alpha := alpha
                                    claims := claims
                                    extra := extra
                                    before_z1 := bz1
                                    state_before_z0 := t2.state
                                    z := Array.make 2#usize [z0, z1]
                                    transcript := t4
                                    round_checks := rc
                                    terminal := term
                                    masked_terminal := mterm
                                  }, rfl, ?_, ⟨hr2_c, halpha_c, hcl_c, hextra_c, hbz1_c, ?_⟩, ht4_h⟩
                                · unfold trVerified; congr 1
                                · intro zp hzp
                                  have hzl : (Array.make 2#usize [z0, z1]).val = [z0, z1] := rfl
                                  change zp ∈ (Array.make 2#usize [z0, z1]).val at hzp
                                  rw [hzl] at hzp
                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp
                                  rcases hzp with rfl | rfl <;> assumption


#print axioms pa_r1_semantic_verify_unobserved_ok_implies_x1_adopted
#print axioms x1_r1_semantic_verify_unobserved_ok_implies_pa_adopted

end CpRows
end
