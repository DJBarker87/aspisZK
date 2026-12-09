import CpVerifReverseWire
import CpVerifReverseFold
import CpVerifTerminal

/-! # Stage 3A Closed Forward & Reverse Bridge (`r1_semantic.verify_unobserved`)

Provides both directions for `r1_semantic.verify_unobserved` with **`hTerminal` 100% discharged**
via `CpVerif.TerminalBridge.pa_terminal_qm31_ok_implies_x1` and `x1_terminal_qm31_ok_implies_pa`:

1. `pa_r1_semantic_verify_unobserved_ok_implies_x1_closed` (PA → X1, zero `hTerminal` hypothesis)
2. `x1_r1_semantic_verify_unobserved_ok_implies_pa` (X1 → PA, zero `hTerminal` hypothesis)

Wire & transcript helpers live in `CpVerifReverseWire` to keep peak RSS well below 6 GiB.
32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpVerif.Reverse

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8 CpLink.VerifyBridge CpVerif CpVerif.TerminalBridge

private theorem pa_heap_filled_ok_rs
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    {T : Type} (c : core.marker.Copy T) (n : Usize) (hn : n.val ≤ 416) (value : T)
    (hcl : c.cloneInst.clone value = ok value) :
    ∃ out : alloc.vec.Vec T,
      ProverAspis.aspis_core.r0.heap.filled c n value = ok (.Ok out) ∧
      out.val = List.replicate n.val value := by
  unfold ProverAspis.aspis_core.r0.heap.filled
  obtain ⟨v', hv'⟩ := hSmallPA (alloc.vec.Vec.new T) n hn
  have heq := hResPA (alloc.vec.Vec.new T) n (.Ok ()) v' hv'
  subst heq
  rw [hv', bind_ok]
  simp! [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.resize, alloc.vec.Vec.new, hcl, List.resize]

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

private theorem pa_circle_validated_lift_rs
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
      obtain ⟨hscp_x1, hscp_c⟩ := pa_circle_sample_lift blk .First scp hscp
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
      obtain ⟨hscp_x1, hscp_c⟩ := pa_circle_sample_lift blk .Second scp hscp
      dsimp only [id, trCircleRow] at hscp_x1 ⊢
      rw [hscp_x1, bind_ok]
      have heq := ok_inj_l hpa
      have h1' : scp = z := by injection heq with h1 _; injection h1
      have h2' : t1 = t' := by injection heq
      subst h1'; subst h2'
      exact ⟨rfl, hscp_c, ht1_h⟩

/-- **Closed Forward `r1_semantic.verify_unobserved` (`hTerminal` 100% Discharged)**:
Extracts `CanonPublicFee pub` from `public_transcript` and discharges `r0.Public.terminal_qm31`
via `CpVerif.TerminalBridge.pa_terminal_qm31_ok_implies_x1`. -/
theorem pa_r1_semantic_verify_unobserved_ok_implies_x1_closed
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
                        pa_circle_validated_lift_rs hd t2 ht2_h vr25 (.inl hvr25_row) z0 t3 hr6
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
                              pa_circle_validated_lift_rs hd t3 ht3_h vr26 (.inr hvr26_row) z1 t4 hr9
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


private theorem pa_semantic_boundary_rev
    (poly : Array ProverAspis.aspis_core.field.QM31 28#usize) (hp : HasCanon.canon poly) :
    RevLiftOk (ProverAspis.r1_semantic.semantic_boundary poly)
      (AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_boundary (mapArray trQM31 poly)) := by
  apply RevLiftOkWith.of_lift_total (pa_semantic_boundary_lift poly hp)
  have hloop : ∀ (rem : Nat) (i : Usize) (acc : ProverAspis.aspis_core.field.QM31),
      i.val + rem = 28 → PVQM31.CanonQM31 acc →
      ∃ out, ProverAspis.r1_semantic.semantic_boundary_loop poly acc i = ok out := by
    intro rem; induction rem with
    | zero =>
      intro i acc hi _
      refine ⟨acc, ?_⟩
      unfold ProverAspis.r1_semantic.semantic_boundary_loop; rw [loop.eq_1]
      have hge : ¬ (i < 28#usize) := by intro h; change i.val < 28 at h; omega
      simp [ProverAspis.r1_semantic.semantic_boundary_loop.body, hge]
    | succ rem ih =>
      intro i acc hi hacc
      have hlt : i < 28#usize := by change i.val < 28; omega
      have hq_idx : Array.index_usize poly i = ok (poly.val[i.val]'(by rw [poly.property]; simp; omega)) := by
        simp [Array.index_usize, show i.val < 28 by omega]
      have hq_c : PVQM31.CanonQM31 (poly.val[i.val]'(by rw [poly.property]; simp; omega)) :=
        hp _ (List.getElem_mem _)
      obtain ⟨acc1, hacc1, cacc1, _⟩ := pa_qm31_add_refines acc _ hacc hq_c
      have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        have hsz := hsz_usize_rs
        unfold Usize.wrapping_add; rw [UScalar.wrapping_add_val_eq]
        have h1 : (1#usize : Usize).val = 1 := rfl; rw [h1]
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨out, hout⟩ := ih (Usize.wrapping_add i 1#usize) acc1 (by omega) cacc1
      refine ⟨out, ?_⟩
      unfold ProverAspis.r1_semantic.semantic_boundary_loop; rw [loop.eq_1]
      have hbody : ProverAspis.r1_semantic.semantic_boundary_loop.body poly acc i =
          ok (.cont (acc1, Usize.wrapping_add i 1#usize)) := by
        unfold ProverAspis.r1_semantic.semantic_boundary_loop.body
        simp only [hlt, ↓reduceIte, hq_idx, hacc1, lift, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hout
  unfold ProverAspis.r1_semantic.semantic_boundary
  have h0 : Array.index_usize poly 0#usize = ok (poly.val[0]'(by rw [poly.property]; decide)) := by
    simp [Array.index_usize]
  rw [h0, bind_ok]
  exact hloop 28 0#usize _ rfl (hp _ (List.getElem_mem _))

/-- PA totality for `r1_semantic.semantic_value` (when `round < 10`), giving reverse bridge via
`RevLiftOkWith.of_lift_total`. -/
private theorem pa_semantic_value_rev
    (poly : Array ProverAspis.aspis_core.field.QM31 28#usize) (hp : HasCanon.canon poly)
    (alpha : Array ProverAspis.aspis_core.field.QM31 10#usize) (ha : HasCanon.canon alpha)
    (round : Usize) (hround : round.val < 10) :
    RevLiftOk (ProverAspis.r1_semantic.semantic_value poly alpha round)
      (AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_value
        (mapArray trQM31 poly) (mapArray trQM31 alpha) round) := by
  apply RevLiftOkWith.of_lift_total (pa_semantic_value_lift poly hp alpha ha round)
  have hloop : ∀ (k : Nat) (i : Usize) (val : ProverAspis.aspis_core.field.QM31),
      i.val = k → k ≤ 28 → PVQM31.CanonQM31 val →
      ∃ out, ProverAspis.r1_semantic.semantic_value_loop poly alpha round val i = ok out := by
    intro k; induction k with
    | zero =>
      intro i val hi _ _
      refine ⟨val, ?_⟩
      unfold ProverAspis.r1_semantic.semantic_value_loop; rw [loop.eq_1]
      have h0 : ¬ (i > 0#usize) := by intro h; change 0 < i.val at h; omega
      simp [ProverAspis.r1_semantic.semantic_value_loop.body, h0]
    | succ k ih =>
      intro i val hi hle hval
      have hgt : i > 0#usize := by change 0 < i.val; omega
      have him1_val : (Usize.wrapping_sub i 1#usize).val = k := by
        have hsz := hsz_usize_rs
        unfold Usize.wrapping_sub; rw [UScalar.wrapping_sub_val_eq]
        have h1 : (1#usize : Usize).val = 1 := rfl; rw [h1, hi]
        rw [show k + 1 + (UScalar.size UScalarTy.Usize - 1) = UScalar.size UScalarTy.Usize + k by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hq_idx : Array.index_usize alpha round = ok (alpha.val[round.val]'(by rw [alpha.property]; simp; omega)) := by
        simp [Array.index_usize, hround]
      have hq2_idx : Array.index_usize poly (Usize.wrapping_sub i 1#usize) =
          ok (poly.val[k]'(by rw [poly.property]; simp; omega)) := by
        simp [Array.index_usize, him1_val, show k < 28 by omega]
      obtain ⟨q1, hq1, _, cq1⟩ := pa_qm31_mul_eq_x1 val (alpha.val[round.val]'(by rw [alpha.property]; simp; omega)) hval (ha _ (List.getElem_mem _))
      obtain ⟨val1, hval1, cval1, _⟩ := pa_qm31_add_refines q1 (poly.val[k]'(by rw [poly.property]; simp; omega)) cq1 (hp _ (List.getElem_mem _))
      obtain ⟨out, hout⟩ := ih (Usize.wrapping_sub i 1#usize) val1 him1_val (by omega) cval1
      refine ⟨out, ?_⟩
      unfold ProverAspis.r1_semantic.semantic_value_loop; rw [loop.eq_1]
      have hbody : ProverAspis.r1_semantic.semantic_value_loop.body poly alpha round val i =
          ok (.cont (val1, Usize.wrapping_sub i 1#usize)) := by
        unfold ProverAspis.r1_semantic.semantic_value_loop.body
        simp only [hgt, ↓reduceIte, lift, bind_ok, hq_idx, hq1, hq2_idx, hval1]
      simp only [uncurry, hbody, bind_ok]; exact hout
  unfold ProverAspis.r1_semantic.semantic_value
  exact hloop 28 28#usize ProverAspis.aspis_core.field.QM31.ZERO rfl (le_refl _) canon_qm31_zero

private theorem x1_semantic_round_ok_implies_pa
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (p : ProverAspis.r1_wire.Prefix) (hvp : ValidPrefixRecords p)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (alpha : Array ProverAspis.aspis_core.field.QM31 10#usize) (ha : HasCanon.canon alpha)
    (running : ProverAspis.aspis_core.field.QM31) (hrun : PVQM31.CanonQM31 running)
    (round : Usize) (hround : round.val < 10)
    (rc : Array (Array ProverAspis.aspis_core.field.QM31 3#usize) 10#usize)
    (val_x1 : AspisX1.aspis_core.field.QM31)
    (alpha1_x1 : Array AspisX1.aspis_core.field.QM31 10#usize)
    (t1_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2)
    (hx1 : AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_round d2
      (trPrefix p) (trSemanticTranscript h2 t) (mapArray trQM31 alpha) (trQM31 running) round =
      ok (.Ok (val_x1, alpha1_x1, t1_x1))) :
    ∃ val alpha1 t1 rc1,
      ProverAspis.r1_semantic.semantic_round d1 p t alpha running round rc =
        ok (.Ok (val, alpha1, t1, rc1)) ∧
      trQM31 val = val_x1 ∧ mapArray trQM31 alpha1 = alpha1_x1 ∧
      trSemanticTranscript h2 t1 = t1_x1 ∧
      PVQM31.CanonQM31 val ∧ HasCanon.canon alpha1 ∧ t1.hash = h1 := by
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_round at hx1
  unfold ProverAspis.r1_semantic.semantic_round
  simp only [Aeneas.Std.lift, bind_ok] at hx1 ⊢
  obtain ⟨r_x1, hr_x1, hx1⟩ := ok_of_bind_ok_l hx1
  obtain ⟨r_pa, hr_pa, htr_r, _⟩ := pa_prefix_validated_record_rev p _ r_x1 hr_x1
  dsimp only [HasTr.tr] at htr_r; subst htr_r
  rw [hr_pa, bind_ok]
  cases r_pa with
  | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hx1
  | Ok vr =>
    dsimp only [mapCoreResult] at hx1
    rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
    have hrow14 : (14#u8 : U8) ≤ U8.wrapping_add 15#u8 (UScalar.cast UScalarTy.U8 round) := by
      have hcast : (UScalar.cast UScalarTy.U8 round).val = round.val := by
        rw [UScalar.cast_val_eq]
        have h8 : UScalarTy.U8.numBits = 8 := rfl; rw [h8]
        exact Nat.mod_eq_of_lt (by omega)
      change 14 ≤ (U8.wrapping_add 15#u8 (UScalar.cast UScalarTy.U8 round)).val
      unfold U8.wrapping_add; rw [UScalar.wrapping_add_val_eq, hcast]
      have h15 : (15#u8 : U8).val = 15 := rfl; rw [h15]
      have hsz : UScalar.size UScalarTy.U8 = 256 := by rw [UScalar.size]; rfl
      rw [hsz, Nat.mod_eq_of_lt (by omega)]; omega
    have hvr_valid : ∀ s, ProverAspis.r1_wire.ValidatedRecord.payload vr = ok s → ValidRecordFields s := by
      obtain ⟨s0, hs0, hvf⟩ := hvp _ vr hrow14 hr_pa
      intro s hs; exact (ok_inj_l (hs.symm.trans hs0)) ▸ hvf
    obtain ⟨r1_x1, hr1_x1, hx1⟩ := ok_of_bind_ok_l hx1
    cases r1_x1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at hx1
    | Ok poly_x1 =>
      obtain ⟨poly, hpoly_pa, hpoly_tr, hpoly_c⟩ :=
        x1_decode_k_ok_implies_pa 28#usize vr 0#usize poly_x1 (by decide) hvr_valid hr1_x1
      subst hpoly_tr
      rw [hpoly_pa, bind_ok]
      rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
      obtain ⟨bd_x1, hbd_x1, hx1⟩ := ok_of_bind_ok_l hx1
      obtain ⟨bd, hbd_pa, hbd_tr, _⟩ := pa_semantic_boundary_rev poly hpoly_c bd_x1 hbd_x1
      dsimp only [HasTr.tr] at hbd_tr; subst hbd_tr
      rw [hbd_pa, bind_ok]
      obtain ⟨b, hb, hx1⟩ := ok_of_bind_ok_l hx1
      rw [← pa_qm31_ne_eq_rs] at hb; rw [hb, bind_ok]
      cases b with
      | true => cases ok_inj_l hx1
      | false =>
        rw [if_neg (by decide : ¬ (false = true))] at hx1 ⊢
        rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
        obtain ⟨⟨r2_x1, t1'_x1⟩, hr2_x1, hx1⟩ := ok_of_bind_ok_l hx1
        obtain ⟨⟨r2_pa, t1'⟩, hr2_pa, htr2, hr2_c, ht1'_h⟩ :=
          pa_semantic_validated_rev hd t ht vr (r2_x1, t1'_x1) hr2_x1
        have htr2a : mapCoreResult trQM31 trR1WireError r2_pa = r2_x1 := congrArg Prod.fst htr2
        have htr2b : trSemanticTranscript h2 t1' = t1'_x1 := congrArg Prod.snd htr2
        subst htr2a; subst htr2b
        rw [hr2_pa, bind_ok]
        cases r2_pa with
        | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok] at hx1
        | Ok v1 =>
          dsimp only [mapCoreResult] at hx1
          rw [let_prod_branch_ok_rs] at hx1 ⊢; try dsimp only at hx1 ⊢
          obtain ⟨a1_x1, ha1_x1, hx1⟩ := ok_of_bind_ok_l hx1
          obtain ⟨a1', ha1_pa, ha1_tr, ha1_c⟩ := RevLiftOk.array_update alpha round v1 ha hr2_c a1_x1 ha1_x1
          dsimp only [HasTr.tr] at ha1_tr; subst ha1_tr
          rw [ha1_pa, bind_ok]
          obtain ⟨val'_x1, hval'_x1, hx1⟩ := ok_of_bind_ok_l hx1
          obtain ⟨val', hval'_pa, hval'_tr, hval'_c⟩ :=
            pa_semantic_value_rev poly hpoly_c a1' ha1_c round hround val'_x1 hval'_x1
          dsimp only [HasTr.tr] at hval'_tr; subst hval'_tr
          rw [hval'_pa, bind_ok]
          obtain ⟨rc1', hrc1', _⟩ := wp_to_ok_l (Array.update_spec rc round (Array.make 3#usize [running, bd, val']) (by simp; exact hround))
          rw [hrc1', bind_ok]
          have heq := ok_inj_l hx1; injection heq with heq
          obtain ⟨h1', h2', h3'⟩ : trQM31 val' = val_x1 ∧ mapArray trQM31 a1' = alpha1_x1 ∧
              trSemanticTranscript h2 t1' = t1_x1 := by
            simpa [Prod.mk.injEq] using heq
          exact ⟨val', a1', t1', rc1', rfl, h1', h2', h3', hval'_c, ha1_c, ht1'_h⟩

theorem x1_semantic_rounds_ok_implies_pa
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (p : ProverAspis.r1_wire.Prefix) (hvp : ValidPrefixRecords p)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (running_x1 : AspisX1.aspis_core.field.QM31)
    (alpha_x1 : Array AspisX1.aspis_core.field.QM31 10#usize)
    (t_out_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2)
    (hx1 : AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_rounds d2 (trPrefix p) (trSemanticTranscript h2 t) =
      ok (.Ok (running_x1, alpha_x1, t_out_x1))) :
    ∃ running alpha t_out rc_out,
      ProverAspis.r1_semantic.semantic_rounds d1 p t = ok (.Ok (running, alpha, t_out, rc_out)) ∧
      trQM31 running = running_x1 ∧ mapArray trQM31 alpha = alpha_x1 ∧
      trSemanticTranscript h2 t_out = t_out_x1 ∧
      PVQM31.CanonQM31 running ∧ HasCanon.canon alpha ∧ t_out.hash = h1 := by
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_rounds at hx1
  unfold ProverAspis.r1_semantic.semantic_rounds
  obtain ⟨r0_x1, hr0_x1, hx1⟩ := ok_of_bind_ok_l hx1
  obtain ⟨r0_pa, hr0_pa, htr0, _⟩ := pa_prefix_validated_record_rev p 14#u8 r0_x1 hr0_x1
  dsimp only [HasTr.tr] at htr0; subst htr0
  rw [hr0_pa, bind_ok]
  cases r0_pa with
  | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hx1
  | Ok vr0 =>
    dsimp only [mapCoreResult] at hx1
    rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
    have hvr0_valid : ∀ s, ProverAspis.r1_wire.ValidatedRecord.payload vr0 = ok s → ValidRecordFields s := by
      obtain ⟨s0, hs0, hvf⟩ := hvp 14#u8 vr0 (le_refl _) hr0_pa
      intro s hs; exact (ok_inj_l (hs.symm.trans hs0)) ▸ hvf
    obtain ⟨r1_x1, hr1_x1, hx1⟩ := ok_of_bind_ok_l hx1
    cases r1_x1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at hx1
    | Ok val0_x1 =>
      obtain ⟨val0, hval0_pa, hval0_tr, hval0_c⟩ :=
        x1_decode_k_ok_implies_pa 1#usize vr0 0#usize val0_x1 (by decide) hvr0_valid hr1_x1
      subst hval0_tr
      rw [hval0_pa, bind_ok]
      rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
      obtain ⟨run0_x1, hrun0_x1, hx1⟩ := ok_of_bind_ok_l hx1
      obtain ⟨run0, hrun0_pa, hrun0_tr, hrun0_c⟩ := RevLiftOk.array_index_usize val0 0#usize hval0_c run0_x1 hrun0_x1
      dsimp only [HasTr.tr] at hrun0_tr; subst hrun0_tr
      rw [hrun0_pa, bind_ok]
      have hrep10 : Array.repeat 10#usize AspisX1.aspis_core.field.QM31.ZERO =
          mapArray trQM31 (Array.repeat 10#usize ProverAspis.aspis_core.field.QM31.ZERO) := by
        rw [mapArray_repeat, trQM31_zero_l]
      have hrep10_c : HasCanon.canon (Array.repeat 10#usize ProverAspis.aspis_core.field.QM31.ZERO) :=
        canon_array_repeat canon_qm31_zero
      rw [hrep10] at hx1
      have hround : ∀ {t_i : ProverAspis.r1_wire.SemanticTranscript H1}
          {a_i : Array ProverAspis.aspis_core.field.QM31 10#usize}
          {run_i : ProverAspis.aspis_core.field.QM31}
          {rc_i : Array (Array ProverAspis.aspis_core.field.QM31 3#usize) 10#usize}
          {rnd : Usize}
          {k_pa : (ProverAspis.aspis_core.field.QM31 × Array ProverAspis.aspis_core.field.QM31 10#usize ×
                   ProverAspis.r1_wire.SemanticTranscript H1 × Array (Array ProverAspis.aspis_core.field.QM31 3#usize) 10#usize) →
                   Result (core.result.Result (ProverAspis.aspis_core.field.QM31 × Array ProverAspis.aspis_core.field.QM31 10#usize ×
                     ProverAspis.r1_wire.SemanticTranscript H1 × Array (Array ProverAspis.aspis_core.field.QM31 3#usize) 10#usize)
                     ProverAspis.r1_wire.Error)}
          {k_x1 : (AspisX1.aspis_core.field.QM31 × Array AspisX1.aspis_core.field.QM31 10#usize ×
                   AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2) →
                   Result (core.result.Result (AspisX1.aspis_core.field.QM31 × Array AspisX1.aspis_core.field.QM31 10#usize ×
                     AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2)
                     AspisX1.aspis_r1_cost_probe.r1_wire.Error)},
          t_i.hash = h1 → HasCanon.canon a_i → PVQM31.CanonQM31 run_i → rnd.val < 10 →
          (do
            let r ← AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_round d2
              (trPrefix p) (trSemanticTranscript h2 t_i) (mapArray trQM31 a_i) (trQM31 run_i) rnd
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | .Continue x => k_x1 x
            | .Break res => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame _) res) =
            ok (.Ok (running_x1, alpha_x1, t_out_x1)) →
          (∀ v1 a1 t1 rc1, PVQM31.CanonQM31 v1 → HasCanon.canon a1 → t1.hash = h1 →
            k_x1 (trQM31 v1, mapArray trQM31 a1, trSemanticTranscript h2 t1) = ok (.Ok (running_x1, alpha_x1, t_out_x1)) →
            ∃ running alpha t_out rc_out,
              k_pa (v1, a1, t1, rc1) = ok (.Ok (running, alpha, t_out, rc_out)) ∧
              trQM31 running = running_x1 ∧ mapArray trQM31 alpha = alpha_x1 ∧
              trSemanticTranscript h2 t_out = t_out_x1 ∧
              PVQM31.CanonQM31 running ∧ HasCanon.canon alpha ∧ t_out.hash = h1) →
          ∃ running alpha t_out rc_out,
            (do
              let r ← ProverAspis.r1_semantic.semantic_round d1 p t_i a_i run_i rnd rc_i
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | .Continue x => k_pa x
              | .Break res => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame _) res) =
              ok (.Ok (running, alpha, t_out, rc_out)) ∧
            trQM31 running = running_x1 ∧ mapArray trQM31 alpha = alpha_x1 ∧
            trSemanticTranscript h2 t_out = t_out_x1 ∧
            PVQM31.CanonQM31 running ∧ HasCanon.canon alpha ∧ t_out.hash = h1 := by
        intro t_i a_i run_i rc_i rnd k_pa k_x1 hti hai hruni hrnd hx hcont
        obtain ⟨r, hr, hx⟩ := ok_of_bind_ok_l hx
        cases r with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from] at hx
        | Ok tup =>
          rcases tup with ⟨v_x1, a_x1, t_x1⟩
          obtain ⟨v1, a1, t1, rc1, hpa1, hv1_tr, ha1_tr, ht1_tr, hv1_c, ha1_c, ht1_h⟩ :=
            x1_semantic_round_ok_implies_pa hd p hvp t_i hti a_i hai run_i hruni rnd hrnd rc_i v_x1 a_x1 t_x1 hr
          rw [branch_ok_bind_rs] at hx; dsimp only at hx
          rw [← hv1_tr, ← ha1_tr, ← ht1_tr] at hx
          obtain ⟨running, alpha, t_out, rc_out, hk, rest⟩ := hcont v1 a1 t1 rc1 hv1_c ha1_c ht1_h hx
          refine ⟨running, alpha, t_out, rc_out, ?_, rest⟩
          rw [hpa1, bind_ok, branch_ok_bind_rs]; exact hk
      refine hround ht hrep10_c hrun0_c (by decide) hx1 (fun v0 a0 t0 rc0 hv0 ha0 ht0 hx1 => ?_)
      refine hround ht0 ha0 hv0 (by decide) hx1 (fun v1 a1 t1 rc1 hv1 ha1 ht1 hx1 => ?_)
      refine hround ht1 ha1 hv1 (by decide) hx1 (fun v2 a2 t2 rc2 hv2 ha2 ht2 hx1 => ?_)
      refine hround ht2 ha2 hv2 (by decide) hx1 (fun v3 a3 t3 rc3 hv3 ha3 ht3 hx1 => ?_)
      refine hround ht3 ha3 hv3 (by decide) hx1 (fun v4 a4 t4 rc4 hv4 ha4 ht4 hx1 => ?_)
      refine hround ht4 ha4 hv4 (by decide) hx1 (fun v5 a5 t5 rc5 hv5 ha5 ht5 hx1 => ?_)
      refine hround ht5 ha5 hv5 (by decide) hx1 (fun v6 a6 t6 rc6 hv6 ha6 ht6 hx1 => ?_)
      refine hround ht6 ha6 hv6 (by decide) hx1 (fun v7 a7 t7 rc7 hv7 ha7 ht7 hx1 => ?_)
      refine hround ht7 ha7 hv7 (by decide) hx1 (fun v8 a8 t8 rc8 hv8 ha8 ht8 hx1 => ?_)
      refine hround ht8 ha8 hv8 (by decide) hx1 (fun v9 a9 t9 rc9 hv9 ha9 ht9 hx1 => ?_)
      have heq := ok_inj_l hx1; injection heq with heq
      obtain ⟨h1', h2', h3'⟩ : trQM31 v9 = running_x1 ∧ mapArray trQM31 a9 = alpha_x1 ∧
          trSemanticTranscript h2 t9 = t_out_x1 := by simpa [Prod.mk.injEq] using heq
      exact ⟨v9, a9, t9, rc9, rfl, h1', h2', h3', hv9, ha9, ht9⟩

theorem x1_r1_semantic_claims_ok_implies_pa
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (p : ProverAspis.r1_wire.Prefix) (hvp : ValidPrefixRecords p)
    (claims_x1 : Array (Array AspisX1.aspis_core.field.QM31 29#usize) 3#usize)
    (hx1 : AspisX1.aspis_r1_cost_probe.r1_semantic.claims (trPrefix p) = ok (.Ok claims_x1)) :
    ∃ claims : Array (Array ProverAspis.aspis_core.field.QM31 29#usize) 3#usize,
      ProverAspis.r1_semantic.claims p = ok (.Ok claims) ∧
      mapArray (mapArray trQM31) claims = claims_x1 ∧
      HasCanon.canon claims := by
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.claims at hx1
  unfold ProverAspis.r1_semantic.claims
  obtain ⟨r_x1, hr_x1, hx1⟩ := ok_of_bind_ok_l hx1
  obtain ⟨r_pa, hr_pa, htr_r, _⟩ := pa_prefix_validated_record_rev p 25#u8 r_x1 hr_x1
  dsimp only [HasTr.tr] at htr_r; subst htr_r
  rw [hr_pa, bind_ok]
  cases r_pa with
  | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hx1
  | Ok vr =>
    dsimp only [mapCoreResult] at hx1
    rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
    have hvr_valid : ∀ s, ProverAspis.r1_wire.ValidatedRecord.payload vr = ok s → ValidRecordFields s := by
      obtain ⟨s0, hs0, hvf⟩ := hvp 25#u8 vr (by decide) hr_pa
      intro s hs; exact (ok_inj_l (hs.symm.trans hs0)) ▸ hvf
    obtain ⟨r1, _, hx1⟩ := ok_of_bind_ok_l hx1
    obtain ⟨r2, hr2, hx1⟩ := ok_of_bind_ok_l hx1
    cases r2 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at hx1
    | Ok _ =>
      rw [branch_ok_bind_rs] at hx1; dsimp only at hx1
      obtain ⟨_, _, hx1⟩ := ok_of_bind_ok_l hx1
      obtain ⟨_, _, hx1⟩ := ok_of_bind_ok_l hx1
      obtain ⟨r4, _, hx1⟩ := ok_of_bind_ok_l hx1
      cases r4 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at hx1
      | Ok val1_x1 =>
        rw [branch_ok_bind_rs] at hx1; dsimp only at hx1
        have hcl29_pa :
            (Array.Insts.CoreMarkerCopy 29#usize ProverAspis.aspis_core.field.QM31.Insts.CoreMarkerCopy).cloneInst.clone
              (Array.repeat 29#usize ProverAspis.aspis_core.field.QM31.ZERO) =
              ok (Array.repeat 29#usize ProverAspis.aspis_core.field.QM31.ZERO) := by
          obtain ⟨a', ha', heq⟩ := wp_to_ok_l
            (core.array.CloneArray.clone_spec ProverAspis.aspis_core.field.QM31.Insts.CoreCloneClone
              (Array.repeat 29#usize ProverAspis.aspis_core.field.QM31.ZERO) (fun _ _ => rfl))
          exact heq ▸ ha'
        obtain ⟨v_pa, hv_pa, hv_val⟩ := pa_heap_filled_ok_rs hResPA hSmallPA
          (Array.Insts.CoreMarkerCopy 29#usize ProverAspis.aspis_core.field.QM31.Insts.CoreMarkerCopy)
          3#usize (by decide) (Array.repeat 29#usize ProverAspis.aspis_core.field.QM31.ZERO) hcl29_pa
        have hv_len : v_pa.val.length = 3 := by rw [hv_val]; decide
        obtain ⟨s_pa, val1_pa, hs_pa, hbox_pa⟩ := hBoxPA v_pa hv_len
        rw [hv_pa, bind_ok]
        simp only [core.result.Result.map_err, bind_ok]
        rw [branch_ok_bind_rs]; dsimp only
        rw [hs_pa, bind_ok, hbox_pa, bind_ok]
        simp only [core.result.Result.map_err, bind_ok]
        rw [branch_ok_bind_rs]; dsimp only
        obtain ⟨r5, hr5, hx1⟩ := ok_of_bind_ok_l hx1
        cases r5 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hx1
        | Ok c0_x1 =>
          obtain ⟨c0, hc0_pa, hc0_tr, hc0_c⟩ := x1_decode_k_ok_implies_pa 29#usize vr 0#usize c0_x1 (by decide) hvr_valid hr5
          subst hc0_tr; rw [hc0_pa, bind_ok]
          rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
          obtain ⟨⟨_, back0⟩, hmut0, hx1⟩ := ok_of_bind_ok_l hx1
          have hmut0_x1 : Array.index_mut_usize val1_x1 0#usize = ok (val1_x1.val[0]'(by simp), val1_x1.set 0#usize) := by
            obtain ⟨p0, hp0, hp1, hp2⟩ := wp_to_ok_l (Array.index_mut_usize_spec val1_x1 0#usize (by simp))
            rw [hp0]; exact congrArg ok (Prod.ext hp1 hp2)
          have hback0 : back0 = val1_x1.set 0#usize := congrArg Prod.snd (ok_inj_l (hmut0.symm.trans hmut0_x1))
          subst hback0
          have hmut0_pa : Array.index_mut_usize val1_pa 0#usize = ok (val1_pa.val[0]'(by simp), val1_pa.set 0#usize) := by
            obtain ⟨p0, hp0, hp1, hp2⟩ := wp_to_ok_l (Array.index_mut_usize_spec val1_pa 0#usize (by simp))
            rw [hp0]; exact congrArg ok (Prod.ext hp1 hp2)
          have hlet2 : ∀ {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ),
              (do let (x, y) := (a, b); f x y) = f a b := fun _ _ _ => rfl
          rw [hmut0_pa, bind_ok, hlet2]
          obtain ⟨r6, hr6, hx1⟩ := ok_of_bind_ok_l hx1
          cases r6 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok] at hx1
          | Ok c1_x1 =>
            obtain ⟨c1, hc1_pa, hc1_tr, hc1_c⟩ := x1_decode_k_ok_implies_pa 29#usize vr 29#usize c1_x1 (by decide) hvr_valid hr6
            subst hc1_tr; rw [hc1_pa, bind_ok]
            rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
            obtain ⟨⟨_, back1⟩, hmut1, hx1⟩ := ok_of_bind_ok_l hx1
            have hmut1_x1 : Array.index_mut_usize (val1_x1.set 0#usize (mapArray trQM31 c0)) 1#usize =
                ok ((val1_x1.set 0#usize (mapArray trQM31 c0)).val[1]'(by simp), (val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize) := by
              obtain ⟨p0, hp0, hp1, hp2⟩ := wp_to_ok_l (Array.index_mut_usize_spec (val1_x1.set 0#usize (mapArray trQM31 c0)) 1#usize (by simp))
              rw [hp0]; exact congrArg ok (Prod.ext hp1 hp2)
            have hback1 : back1 = (val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize :=
              congrArg Prod.snd (ok_inj_l (hmut1.symm.trans hmut1_x1))
            subst hback1
            have hmut1_pa : Array.index_mut_usize (val1_pa.set 0#usize c0) 1#usize =
                ok ((val1_pa.set 0#usize c0).val[1]'(by simp), (val1_pa.set 0#usize c0).set 1#usize) := by
              obtain ⟨p0, hp0, hp1, hp2⟩ := wp_to_ok_l (Array.index_mut_usize_spec (val1_pa.set 0#usize c0) 1#usize (by simp))
              rw [hp0]; exact congrArg ok (Prod.ext hp1 hp2)
            rw [hmut1_pa, bind_ok, hlet2]
            obtain ⟨r7, hr7, hx1⟩ := ok_of_bind_ok_l hx1
            cases r7 with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok] at hx1
            | Ok c2_x1 =>
              obtain ⟨c2, hc2_pa, hc2_tr, hc2_c⟩ := x1_decode_k_ok_implies_pa 29#usize vr 58#usize c2_x1 (by decide) hvr_valid hr7
              subst hc2_tr; rw [hc2_pa, bind_ok]
              rw [branch_ok_bind_rs] at hx1 ⊢; dsimp only at hx1 ⊢
              obtain ⟨out2_x1, hupd2_x1, hx1⟩ := ok_of_bind_ok_l hx1
              have hupd2_x1' : Array.update ((val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize (mapArray trQM31 c1))
                  2#usize (mapArray trQM31 c2) =
                  ok (((val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize (mapArray trQM31 c1)).set 2#usize (mapArray trQM31 c2)) := by
                obtain ⟨a', ha', heq⟩ := wp_to_ok_l (Array.update_spec ((val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize (mapArray trQM31 c1)) 2#usize (mapArray trQM31 c2) (by simp))
                exact heq ▸ ha'
              have hout2_eq : out2_x1 = (((val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize (mapArray trQM31 c1)).set 2#usize (mapArray trQM31 c2)) :=
                ok_inj_l (hupd2_x1.symm.trans hupd2_x1')
              subst hout2_eq
              have hcl_x1 : (((val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize (mapArray trQM31 c1)).set 2#usize (mapArray trQM31 c2)) = claims_x1 := by
                have := ok_inj_l hx1; injection this
              subst hcl_x1
              have hupd2_pa : Array.update ((val1_pa.set 0#usize c0).set 1#usize c1) 2#usize c2 =
                  ok (((val1_pa.set 0#usize c0).set 1#usize c1).set 2#usize c2) := by
                obtain ⟨a', ha', heq⟩ := wp_to_ok_l (Array.update_spec ((val1_pa.set 0#usize c0).set 1#usize c1) 2#usize c2 (by simp))
                exact heq ▸ ha'
              rw [hupd2_pa, bind_ok]
              have hval_pa : (((val1_pa.set 0#usize c0).set 1#usize c1).set 2#usize c2).val = [c0, c1, c2] := by
                apply List.ext_getElem (by simp); intro j _ hj2
                have hj3 : j < 3 := by simpa using hj2
                interval_cases j <;> simp [Array.set]
              have hval_x1 : (((val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize (mapArray trQM31 c1)).set 2#usize (mapArray trQM31 c2)).val =
                  [mapArray trQM31 c0, mapArray trQM31 c1, mapArray trQM31 c2] := by
                apply List.ext_getElem (by simp); intro j _ hj2
                have hj3 : j < 3 := by simpa using hj2
                interval_cases j <;> simp [Array.set]
              refine ⟨((val1_pa.set 0#usize c0).set 1#usize c1).set 2#usize c2, rfl, ?_, ?_⟩
              · apply array_eq_of_val_eq_l; rw [mapArray_val, hval_pa, hval_x1]; rfl
              · intro row hrow; rw [hval_pa] at hrow
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
                rcases hrow with rfl | rfl | rfl <;> assumption


/-! ## 6. Reverse `state_only_selected_mask_value` & `r1_semantic.verify_unobserved` -/

private theorem pa_cm31_mul_i_rev (v : ProverAspis.aspis_core.field.CM31) (hv : PVQM31.CanonCM31 v) :
    RevLiftOk (ProverAspis.aspis_core.state_only_hiding.cm31_mul_i v)
      (AspisX1.aspis_core.state_only_hiding.cm31_mul_i (trCM31 v)) := by
  unfold ProverAspis.aspis_core.state_only_hiding.cm31_mul_i
    AspisX1.aspis_core.state_only_hiding.cm31_mul_i
  apply RevLiftOkWith.bind (pa_m31_neg_rev v.b hv.2); intro m hm
  exact cm31_new_rev m v.a hm hv.1

private theorem pa_cm31_mul_r_rev (v : ProverAspis.aspis_core.field.CM31) (hv : PVQM31.CanonCM31 v) :
    RevLiftOk (ProverAspis.aspis_core.state_only_hiding.cm31_mul_r v)
      (AspisX1.aspis_core.state_only_hiding.cm31_mul_r (trCM31 v)) := by
  unfold ProverAspis.aspis_core.state_only_hiding.cm31_mul_r
    AspisX1.aspis_core.state_only_hiding.cm31_mul_r
  apply RevLiftOkWith.bind (m31_add_rev v.a v.a hv.1 hv.1); intro m hm
  apply RevLiftOkWith.bind (m31_sub_rev m v.b hm hv.2); intro m1 hm1
  apply RevLiftOkWith.bind (m31_add_rev v.b v.b hv.2 hv.2); intro m2 hm2
  apply RevLiftOkWith.bind (m31_add_rev v.a m2 hv.1 hm2); intro m3 hm3
  exact cm31_new_rev m1 m3 hm1 hm3

private theorem pa_mul_tower_basis_rev (v : ProverAspis.aspis_core.field.QM31)
    (hv : PVQM31.CanonQM31 v) (k : Usize) :
    RevLiftOk (ProverAspis.aspis_core.state_only_hiding.mul_tower_basis v k)
      (AspisX1.aspis_core.state_only_hiding.mul_tower_basis (trQM31 v) k) := by
  unfold ProverAspis.aspis_core.state_only_hiding.mul_tower_basis
    AspisX1.aspis_core.state_only_hiding.mul_tower_basis
  cases hk : k.val with
  | zero => exact RevLiftOkWith.ok rfl hv
  | succ n =>
    cases n with
    | zero =>
      apply RevLiftOkWith.bind (pa_cm31_mul_i_rev v.c0 hv.1); intro c0 hc0
      apply RevLiftOkWith.bind (pa_cm31_mul_i_rev v.c1 hv.2); intro c1 hc1
      exact RevLiftOkWith.ok rfl ⟨hc0, hc1⟩
    | succ n =>
      cases n with
      | zero =>
        apply RevLiftOkWith.bind (pa_cm31_mul_r_rev v.c1 hv.2); intro c0 hc0
        exact RevLiftOkWith.ok rfl ⟨hc0, hv.1⟩
      | succ n =>
        cases n with
        | zero =>
          apply RevLiftOkWith.bind (pa_cm31_mul_r_rev v.c1 hv.2); intro c hc
          apply RevLiftOkWith.bind (pa_cm31_mul_i_rev c hc); intro c0 hc0
          apply RevLiftOkWith.bind (pa_cm31_mul_i_rev v.c0 hv.1); intro c1 hc1
          exact RevLiftOkWith.ok rfl ⟨hc0, hc1⟩
        | succ _ =>
          intro _ h; exact (fail_ne_ok_l _ _ h).elim

private theorem pa_mask_power_26_rev (x : ProverAspis.aspis_core.field.QM31) (hx : PVQM31.CanonQM31 x) :
    RevLiftOk (ProverAspis.aspis_core.state_only_hiding.mask_power_26 x)
      (AspisX1.aspis_core.state_only_hiding.mask_power_26 (trQM31 x)) := by
  unfold ProverAspis.aspis_core.state_only_hiding.mask_power_26
    AspisX1.aspis_core.state_only_hiding.mask_power_26
  apply RevLiftOkWith.bind (qm31_square_rev x hx); intro x2 hx2
  apply RevLiftOkWith.bind (qm31_square_rev x2 hx2); intro x4 hx4
  apply RevLiftOkWith.bind (qm31_square_rev x4 hx4); intro x8 hx8
  apply RevLiftOkWith.bind (qm31_square_rev x8 hx8); intro x16 hx16
  apply RevLiftOkWith.bind (qm31_mul_rev x16 x8 hx16 hx8); intro q hq
  exact qm31_mul_rev q x2 hq hx2

private theorem pa_selected_mask_linears_rev
    (point : Array ProverAspis.aspis_core.field.QM31 10#usize) (hp : HasCanon.canon point) :
    RevLiftOk (ProverAspis.aspis_core.state_only_hiding.selected_mask_linears point)
      (AspisX1.aspis_core.state_only_hiding.selected_mask_linears (mapArray trQM31 point)) := by
  unfold ProverAspis.aspis_core.state_only_hiding.selected_mask_linears
    AspisX1.aspis_core.state_only_hiding.selected_mask_linears
  have hrounds : ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS =
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS := by
    unfold ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS; rfl
  rw [← hrounds, ← trQM31_zero_l]
  have hloop : RevLiftOk
      (ProverAspis.aspis_core.state_only_hiding.selected_mask_linears_loop point
        ProverAspis.aspis_core.field.QM31.ZERO ProverAspis.aspis_core.field.QM31.ZERO
        ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS)
      (AspisX1.aspis_core.state_only_hiding.selected_mask_linears_loop (mapArray trQM31 point)
        (trQM31 ProverAspis.aspis_core.field.QM31.ZERO) (trQM31 ProverAspis.aspis_core.field.QM31.ZERO)
        ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS) := by
    unfold ProverAspis.aspis_core.state_only_hiding.selected_mask_linears_loop
      AspisX1.aspis_core.state_only_hiding.selected_mask_linears_loop
    apply RevLiftOkWith.loop (trS := HasTr.tr) (trR := HasTr.tr)
      (PS := HasCanon.canon) (PR := HasCanon.canon)
    · intro ⟨suf, wt, v⟩ ⟨hsuf, hwt, _⟩
      unfold ProverAspis.aspis_core.state_only_hiding.selected_mask_linears_loop.body
        AspisX1.aspis_core.state_only_hiding.selected_mask_linears_loop.body
      apply RevLiftOkWith.ite
      · intro _; simp only [Aeneas.Std.lift, bind_ok]
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize point _ hp); intro q hq
        apply RevLiftOkWith.bind (qm31_add_rev suf q hsuf hq); intro suf1 hsuf1
        apply RevLiftOkWith.ite
        · intro _; apply RevLiftOkWith.bind (qm31_add_rev wt suf1 hwt hsuf1); intro wt1 hwt1
          exact RevLiftOkWith.ok rfl ⟨hsuf1, hwt1, trivial⟩
        · intro _; exact RevLiftOkWith.ok rfl ⟨hsuf1, hwt, trivial⟩
      · intro _; exact RevLiftOkWith.ok rfl ⟨hsuf, hwt⟩
    · exact ⟨canon_qm31_zero, canon_qm31_zero, trivial⟩
  apply RevLiftOkWith.bind hloop; intro ⟨suf, wt⟩ ⟨hsuf, hwt⟩
  apply RevLiftOkWith.bind (qm31_mul_m31_rev suf 3#u32 hsuf (by show (3#u32).val < 2147483647; decide)); intro q hq
  apply RevLiftOkWith.bind (qm31_mul_m31_rev wt 22#u32 hwt (by show (22#u32).val < 2147483647; decide)); intro q1 hq1
  apply RevLiftOkWith.bind (qm31_add_rev q q1 hq hq1); intro q2 hq2
  apply RevLiftOkWith.bind (qm31_mul_m31_rev suf 275#u32 hsuf (by show (275#u32).val < 2147483647; decide)); intro q3 hq3
  apply RevLiftOkWith.bind (qm31_mul_m31_rev wt 150#u32 hwt (by show (150#u32).val < 2147483647; decide)); intro q4 hq4
  apply RevLiftOkWith.bind (qm31_add_rev q3 q4 hq3 hq4); intro q5 hq5
  exact RevLiftOkWith.ok rfl ⟨hq2, hq5⟩

theorem pa_state_only_selected_mask_value_rev
    (c1 : Array ProverAspis.aspis_core.field.QM31 16#usize) (hc1 : HasCanon.canon c1)
    (mc1 : Array ProverAspis.aspis_core.field.QM31 10#usize) (hmc1 : HasCanon.canon mc1)
    (eg : ProverAspis.aspis_core.field.QM31) (heg : PVQM31.CanonQM31 eg)
    (point : Array ProverAspis.aspis_core.field.QM31 10#usize) (hp : HasCanon.canon point) :
    RevLiftOk (ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value c1 mc1 eg point)
      (AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value
        (mapArray trQM31 c1) (mapArray trQM31 mc1) (trQM31 eg) (mapArray trQM31 point)) := by
  unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value
    AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value
  apply RevLiftOkWith.bind (pa_selected_mask_linears_rev point hp); intro ⟨lin, elin⟩ ⟨hlin, helin⟩
  have hrep : Array.repeat 27#usize AspisX1.aspis_core.field.QM31.ZERO =
      HasTr.tr (Array.repeat 27#usize ProverAspis.aspis_core.field.QM31.ZERO) := by
    rw [← trQM31_zero_l]; exact (mapArray_repeat trQM31 _).symm
  have hrep_c : HasCanon.canon (Array.repeat 27#usize ProverAspis.aspis_core.field.QM31.ZERO) :=
    canon_array_repeat canon_qm31_zero
  have hC1 : ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS =
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS := by
    unfold ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS; rfl
  have hMC1 : ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS =
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS := by
    unfold ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS; rfl
  have hFE : ProverAspis.aspis_core.state_only_hiding.FACTOR_EXPONENTS =
      AspisX1.aspis_core.state_only_hiding.FACTOR_EXPONENTS := by
    unfold ProverAspis.aspis_core.state_only_hiding.FACTOR_EXPONENTS
      AspisX1.aspis_core.state_only_hiding.FACTOR_EXPONENTS; rfl
  have hMFE : ProverAspis.aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS =
      AspisX1.aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS := by
    unfold ProverAspis.aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS
      AspisX1.aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS; rfl
  have hFD : ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE =
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE := by
    unfold ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE; rfl
  rw [hrep, ← hC1, ← hMC1, ← hFD]
  have hloop0 : ∀ coeffs, HasCanon.canon coeffs →
      RevLiftOk
        (ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
          { start := 0#usize, «end» := ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS } c1 coeffs)
        (AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
          { start := 0#usize, «end» := ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS }
          (mapArray trQM31 c1) (HasTr.tr coeffs)) := by
    intro coeffs hco
    unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
      AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
    apply RevLiftOkWith.loop (trS := HasTr.tr) (trR := HasTr.tr) (PS := HasCanon.canon) (PR := HasCanon.canon)
    · intro ⟨it, a⟩ ⟨_, ha⟩
      unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0.body
        AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0.body
      rw [← hFE]
      apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
      cases o with
      | none => exact RevLiftOkWith.ok rfl ha
      | some col =>
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize c1 col hc1); intro q hq
        simp only [Aeneas.Std.lift, bind_ok]
        apply RevLiftOkWith.bind (pa_mul_tower_basis_rev q hq _); intro q1 hq1
        apply RevLiftOkWith.bind_eq; intro i1
        apply RevLiftOkWith.bind (RevLiftOk.array_update a _ q1 ha hq1); intro a1 ha1
        exact RevLiftOkWith.ok rfl ⟨trivial, ha1⟩
    · exact ⟨trivial, hco⟩
  have hloop1 : ∀ coeffs, HasCanon.canon coeffs →
      RevLiftOk
        (ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
          { start := 0#usize, «end» := ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS } mc1 coeffs)
        (AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
          { start := 0#usize, «end» := ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS }
          (mapArray trQM31 mc1) (HasTr.tr coeffs)) := by
    intro coeffs hco
    unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
      AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
    apply RevLiftOkWith.loop (trS := HasTr.tr) (trR := HasTr.tr) (PS := HasCanon.canon) (PR := HasCanon.canon)
    · intro ⟨it, a⟩ ⟨_, ha⟩
      unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1.body
        AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1.body
      rw [← hMFE]
      apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
      cases o with
      | none => exact RevLiftOkWith.ok rfl ha
      | some col =>
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize mc1 col hmc1); intro q hq
        simp only [Aeneas.Std.lift, bind_ok]
        apply RevLiftOkWith.bind (pa_mul_tower_basis_rev q hq _); intro q1 hq1
        apply RevLiftOkWith.bind_eq; intro i1
        apply RevLiftOkWith.bind (RevLiftOk.array_update a _ q1 ha hq1); intro a1 ha1
        exact RevLiftOkWith.ok rfl ⟨trivial, ha1⟩
    · exact ⟨trivial, hco⟩
  apply RevLiftOkWith.bind (hloop0 _ hrep_c); intro coeffs1 hcoeffs1
  apply RevLiftOkWith.bind (hloop1 coeffs1 hcoeffs1); intro coeffs2 hcoeffs2
  obtain ⟨plin_pa, plin_x1, hplin_pa, hplin_x1, hplin_mul⟩ := pa_prepared_qm31_mul_eq_x1 lin hlin
  dsimp only [HasTr.tr]
  rw [hplin_pa, hplin_x1, bind_ok, bind_ok]
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize coeffs2 _ hcoeffs2); intro shared hshared
  have hloop2 : RevLiftOk
      (ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2
        coeffs2 plin_pa shared
        ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE)
      (AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2
        (HasTr.tr coeffs2) plin_x1 (trQM31 shared)
        ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE) := by
    unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2
      AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2
    apply RevLiftOkWith.loop (trS := HasTr.tr) (trR := HasTr.tr) (PS := HasCanon.canon) (PR := HasCanon.canon)
    · intro ⟨sh, ex⟩ ⟨hsh, _⟩
      unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body
        AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body
      apply RevLiftOkWith.ite
      · intro _; simp only [Aeneas.Std.lift, bind_ok]
        have hpmul : RevLiftOk (ProverAspis.aspis_core.field.PreparedQm31Multiplier.mul plin_pa sh)
            (AspisX1.aspis_core.field.PreparedQm31Multiplier.mul plin_x1 (trQM31 sh)) := by
          intro q_x1 hq_x1
          obtain ⟨z, hz1, hz2, cz⟩ := hplin_mul sh hsh
          exact ⟨z, hz1, ok_inj_l (hz2.symm.trans hq_x1), cz⟩
        apply RevLiftOkWith.bind hpmul; intro q hq
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize coeffs2 _ hcoeffs2); intro q1 hq1
        apply RevLiftOkWith.bind (qm31_add_rev q q1 hq hq1); intro sh1 hsh1
        exact RevLiftOkWith.ok rfl ⟨hsh1, trivial⟩
      · intro _; exact RevLiftOkWith.ok rfl hsh
    · exact ⟨hshared, trivial⟩
  apply RevLiftOkWith.bind hloop2; intro sh hsh
  apply RevLiftOkWith.bind (pa_mask_power_26_rev elin helin); intro q hq
  dsimp only [HasTr.tr]; rw [← trQM31_one_rs]
  apply RevLiftOkWith.bind (qm31_add_rev ProverAspis.aspis_core.field.QM31.ONE q canon_qm31_one hq); intro q1 hq1
  apply RevLiftOkWith.bind (qm31_mul_rev q1 eg hq1 heg); intro q2 hq2
  exact qm31_add_rev sh q2 hsh hq2

/-- **Reverse `r1_semantic.verify_unobserved` (`AspisX1` → `ProverAspis`, `hTerminal` Discharged)**:
If `AspisX1...r1_semantic.verify_unobserved` returns `ok (.Ok v_x1)`, then
`ProverAspis.r1_semantic.verify_unobserved` returns `ok (.Ok v_pa)` with `trVerified h2 v_pa = v_x1`,
`CanonVerified v_pa`, and `v_pa.transcript.hash = h1`. -/
theorem x1_r1_semantic_verify_unobserved_ok_implies_pa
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
                        pa_circle_validated_rev hd t2 ht2_h vr25 (.inl hvr25_row) z0_x1 t3_x1 hr6_x1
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
                              pa_circle_validated_rev hd t3 ht3_h vr26 (.inr hvr26_row) z1_x1 t4_x1 hr9_x1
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

#print axioms pa_r1_semantic_verify_unobserved_ok_implies_x1_closed
#print axioms x1_r1_semantic_verify_unobserved_ok_implies_pa

end CpVerif.Reverse
end
