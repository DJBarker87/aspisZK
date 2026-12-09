import CpVerifReverseWeights
import CpLinkVerifyFinalChecks

/-! # Stage 9 Reverse Bridge (`final_sumcheck_checks`: `AspisX1` → `ProverAspis`)

Proves `x1_final_sumcheck_checks_ok_implies_pa`: if `AspisX1...final_sumcheck_checks`
returns `ok (.Ok ())` on canonical inputs, then `ProverAspis...final_sumcheck_checks`
returns `ok (.Ok ())`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

noncomputable section
namespace CpVerif.Reverse

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8 CpLink.VerifyBridge

private theorem pa_ROW_ROUND_eq_x1_rev :
    ProverAspis.verifier.candidate.one_tx.ROW_ROUND =
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.ROW_ROUND := by
  unfold ProverAspis.verifier.candidate.one_tx.ROW_ROUND
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.ROW_ROUND
  rfl

theorem pa_final_message_at_rev (final_message : Slice U8)
    (eq : Array ProverAspis.aspis_core.field.QM31 64#usize)
    (heq : HasCanon.canon eq) :
    RevLiftOk
      (ProverAspis.verifier.candidate.one_tx.final_message_at final_message eq)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_message_at final_message (HasTr.tr eq)) := by
  unfold ProverAspis.verifier.candidate.one_tx.final_message_at
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_message_at
  apply RevLiftOkWith.bind pa_eby_new_rev
  intro f_dot _
  unfold ProverAspis.verifier.candidate.one_tx.final_message_at_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_message_at_loop
  refine RevLiftOk.loop ?_ (({ start := 0#usize, «end» := 64#usize } : core.ops.range.Range Usize), f_dot)
    ⟨trivial, trivial⟩
  intro ⟨iter, dot⟩ _
  unfold ProverAspis.verifier.candidate.one_tx.final_message_at_loop.body
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_message_at_loop.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
  cases o with
  | none =>
    apply RevLiftOkWith.bind (pa_eby_finish_rev dot); intro we hwe
    exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok we)) rfl hwe
  | some j =>
    apply RevLiftOkWith.bind
      (RevLiftOkWith.of_mapRes (pa_weights_field_eq_x1 final_message j)
        (pa_weights_field_canon final_message j))
    intro we _
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize eq j heq); intro q _
    apply RevLiftOkWith.bind (pa_eby_push_rev dot we q); intro ⟨r, dot1⟩ _
    cases r with
    | Ok _ => exact RevLiftOkWith.ok (a := ControlFlow.cont (iter1, dot1)) rfl ⟨trivial, trivial⟩
    | Err _ => exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse)) rfl trivial

theorem pa_final_rounds_rev {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (certificate : Slice U8)
    (start : ProverAspis.aspis_core.field.wide_exact.WideExact) (hstart : CanonWide start) :
    RevLiftOkWith
      (fun p => (HasTr.tr p.1, trTranscript h2 p.2))
      (fun p => HasCanon.canon p.1 ∧ p.2.hash = h1)
      (ProverAspis.verifier.candidate.one_tx.final_rounds d1 t certificate start)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds d2
        (trTranscript h2 t) certificate (trWideExact start)) := by
  unfold ProverAspis.verifier.candidate.one_tx.final_rounds
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds
  dsimp only
  unfold ProverAspis.verifier.candidate.one_tx.final_rounds_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds_loop
  have hrep : mapArray trQM31 (Array.repeat 6#usize ProverAspis.aspis_core.field.QM31.ZERO) =
      Array.repeat 6#usize AspisX1.aspis_core.field.QM31.ZERO := by
    rw [mapArray_repeat, trQM31_zero_l]
  have hrep_c : HasCanon.canon (Array.repeat 6#usize ProverAspis.aspis_core.field.QM31.ZERO) :=
    canon_array_repeat canon_qm31_zero
  rw [← hrep]
  refine RevLiftOkWith.loop
    (trS := fun s => (s.1, trTranscript h2 s.2.1, trWideExact s.2.2.1, mapArray trQM31 s.2.2.2))
    (trR := fun (p : core.result.Result (ProverAspis.aspis_core.field.wide_exact.WideExact × Array ProverAspis.aspis_core.field.QM31 6#usize) ProverAspis.verifier.Error × ProverAspis.transcript.Transcript H1) =>
      (HasTr.tr p.1, trTranscript h2 p.2))
    (PS := fun s => s.2.1.hash = h1 ∧ CanonWide s.2.2.1 ∧ HasCanon.canon s.2.2.2)
    (PR := fun (p : core.result.Result (ProverAspis.aspis_core.field.wide_exact.WideExact × Array ProverAspis.aspis_core.field.QM31 6#usize) ProverAspis.verifier.Error × ProverAspis.transcript.Transcript H1) =>
      HasCanon.canon p.1 ∧ p.2.hash = h1)
    ?_
    (({ start := 0#usize, «end» := 6#usize } : core.ops.range.Range Usize), t, start,
      Array.repeat 6#usize ProverAspis.aspis_core.field.QM31.ZERO)
    ⟨ht, hstart, hrep_c⟩
  intro ⟨iter, t1, cur, r⟩ ⟨ht1, hcur, hr⟩
  unfold ProverAspis.verifier.candidate.one_tx.final_rounds_loop.body
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds_loop.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
  cases o with
  | none =>
    exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok (cur, r), t1)) rfl ⟨⟨hcur, hr⟩, ht1⟩
  | some b =>
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.bind_eq; intro bytes
    apply RevLiftOkWith.bind_eq; intro s
    apply RevLiftOkWith.bind (wide_from_le_bytes_rev s); intro o1 ho1
    cases o1 with
    | none =>
      exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse, t1)) rfl ⟨trivial, ht1⟩
    | some v =>
      apply RevLiftOkWith.bind_eq; intro s1
      apply RevLiftOkWith.bind (wide_from_le_bytes_rev s1); intro o2 ho2
      cases o2 with
      | none =>
        exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse, t1)) rfl ⟨trivial, ht1⟩
      | some v1 =>
        simp only [Aeneas.Std.lift, bind_ok, ← pa_ROW_ROUND_eq_x1_rev]
        apply RevLiftOkWith.bind
          (transcript_scalar_k_rev d1 d2 h1 h2 hd t1 ht1
            (Std.U8.wrapping_add ProverAspis.verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 b)) bytes)
        intro ⟨q, t2⟩ ⟨hq, ht2⟩
        apply RevLiftOkWith.bind (RevLiftOk.array_update r b q hr hq); intro r1 hr1
        apply RevLiftOkWith.bind (wide_sub_rev cur v hcur ho1); intro we hwe
        apply RevLiftOkWith.bind (wide_sub_rev we v hwe ho1); intro we1 hwe1
        apply RevLiftOkWith.bind (wide_sub_rev we1 v1 hwe1 ho2); intro c1 hc1
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize r1 b hr1); intro q1 hq1
        apply RevLiftOkWith.bind (wide_mul_qm31_rev v1 q1 ho2 hq1); intro we2 hwe2
        apply RevLiftOkWith.bind (wide_add_rev c1 we2 hc1 hwe2); intro we3 hwe3
        apply RevLiftOkWith.bind (wide_mul_qm31_rev we3 q1 hwe3 hq1); intro we4 hwe4
        apply RevLiftOkWith.bind (wide_add_rev v we4 ho1 hwe4); intro cur1 hcur1
        exact RevLiftOkWith.ok (a := ControlFlow.cont (iter1, t2, cur1, r1)) rfl ⟨ht2, hcur1, hr1⟩

theorem pa_equality_tables_rev (r : Array ProverAspis.aspis_core.field.QM31 6#usize)
    (hr : HasCanon.canon r) :
    RevLiftOk
      (ProverAspis.verifier.candidate.one_tx.equality_tables r)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables (HasTr.tr r)) := by
  unfold ProverAspis.verifier.candidate.one_tx.equality_tables
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables
  dsimp only
  have hrep : mapArray trQM31 (Array.repeat 64#usize ProverAspis.aspis_core.field.QM31.ZERO) =
      Array.repeat 64#usize AspisX1.aspis_core.field.QM31.ZERO := by
    rw [mapArray_repeat, trQM31_zero_l]
  have hrep_c : HasCanon.canon (Array.repeat 64#usize ProverAspis.aspis_core.field.QM31.ZERO) :=
    canon_array_repeat canon_qm31_zero
  rw [← hrep, ← trQM31_one]
  apply RevLiftOkWith.bind (RevLiftOk.array_update _ 0#usize ProverAspis.aspis_core.field.QM31.ONE hrep_c canon_qm31_one)
  intro a ha
  have hloop0 :
      RevLiftOk
        (ProverAspis.verifier.candidate.one_tx.equality_tables_loop0 { start := 0#usize, «end» := 6#usize } r a 1#usize)
        (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0
          { start := 0#usize, «end» := 6#usize } (HasTr.tr r) (HasTr.tr a) 1#usize) := by
    unfold ProverAspis.verifier.candidate.one_tx.equality_tables_loop0
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0
    refine RevLiftOk.loop ?_ (({ start := 0#usize, «end» := 6#usize } : core.ops.range.Range Usize), a, 1#usize)
      ⟨trivial, ha, trivial⟩
    intro ⟨iter, eq, n⟩ ⟨_, heq, _⟩
    unfold ProverAspis.verifier.candidate.one_tx.equality_tables_loop0.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact RevLiftOkWith.ok (a := ControlFlow.done eq) rfl heq
    | some b =>
      have hinner :
          RevLiftOk
            (ProverAspis.verifier.candidate.one_tx.equality_tables_loop0_loop0 { start := 0#usize, «end» := n } r eq n b)
            (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0_loop0
              { start := 0#usize, «end» := n } (HasTr.tr r) (HasTr.tr eq) n b) := by
        unfold ProverAspis.verifier.candidate.one_tx.equality_tables_loop0_loop0
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0_loop0
        refine RevLiftOk.loop ?_ (({ start := 0#usize, «end» := n } : core.ops.range.Range Usize), eq) ⟨trivial, heq⟩
        intro ⟨iter2, eq2⟩ ⟨_, heq2⟩
        unfold ProverAspis.verifier.candidate.one_tx.equality_tables_loop0_loop0.body
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0_loop0.body
        apply RevLiftOkWith.bind_eq; intro ⟨o2, iter3⟩
        cases o2 with
        | none => exact RevLiftOkWith.ok (a := ControlFlow.done eq2) rfl heq2
        | some j =>
          apply RevLiftOkWith.bind (RevLiftOk.array_index_usize eq2 j heq2); intro q hq
          apply RevLiftOkWith.bind (RevLiftOk.array_index_usize r b hr); intro q1 hq1
          apply RevLiftOkWith.bind (qm31_mul_rev q q1 hq hq1); intro high hhigh
          simp only [Aeneas.Std.lift, bind_ok]
          apply RevLiftOkWith.bind (RevLiftOk.array_update eq2 (Std.Usize.wrapping_add j n) high heq2 hhigh); intro eq3 heq3
          apply RevLiftOkWith.bind (RevLiftOk.array_index_usize eq3 j heq3); intro q2 hq2
          apply RevLiftOkWith.bind (qm31_sub_rev q2 high hq2 hhigh); intro q3 hq3
          apply RevLiftOkWith.bind (RevLiftOk.array_update eq3 j q3 heq3 hq3); intro a' ha'
          exact RevLiftOkWith.ok (a := ControlFlow.cont (iter3, a')) rfl ⟨trivial, ha'⟩
      apply RevLiftOkWith.bind hinner; intro eq1 heq1
      simp only [Aeneas.Std.lift, bind_ok]
      exact RevLiftOkWith.ok (a := ControlFlow.cont (iter1, eq1, Std.Usize.wrapping_mul n 2#usize))
        rfl ⟨trivial, heq1, trivial⟩
  apply RevLiftOkWith.bind hloop0; intro eq1 heq1
  apply RevLiftOkWith.bind
    (RevLiftOk.array_from_fn 3#usize
      ProverAspis.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314
      (by
        intro c idx hc
        unfold ProverAspis.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314
          ProverAspis.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314.call_mut
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314.call_mut
        dsimp only
        simp only [Aeneas.Std.lift, bind_ok]
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize c (Std.Usize.wrapping_mul 2#usize idx) hc); intro a ha'
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize c (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize idx) 1#usize) hc); intro b hb'
        apply RevLiftOkWith.bind (qm31_mul_rev a b ha' hb'); intro ab hab
        rw [← trQM31_one]
        apply RevLiftOkWith.bind (qm31_sub_rev ProverAspis.aspis_core.field.QM31.ONE a canon_qm31_one ha'); intro q hq
        apply RevLiftOkWith.bind (qm31_sub_rev q b hq hb'); intro q1 hq1
        apply RevLiftOkWith.bind (qm31_add_rev q1 ab hq1 hab); intro q2 hq2
        apply RevLiftOkWith.bind (qm31_sub_rev a ab ha' hab); intro q3 hq3
        apply RevLiftOkWith.bind (qm31_sub_rev b ab hb' hab); intro q4 hq4
        have hmk : HasTr.tr (Array.make 4#usize [ q2, q3, q4, ab ]) =
            Array.make 4#usize [ HasTr.tr q2, HasTr.tr q3, HasTr.tr q4, HasTr.tr ab ] := by
          apply array_eq_of_val_eq_l
          change (mapArray trQM31 (Array.make 4#usize [ q2, q3, q4, ab ])).val =
            (Array.make 4#usize [ trQM31 q2, trQM31 q3, trQM31 q4, trQM31 ab ]).val
          rw [mapArray_val, Array.make_val, Array.make_val]; rfl
        rw [← hmk]
        exact RevLiftOkWith.ok (a := (Array.make 4#usize [ q2, q3, q4, ab ], c)) rfl ⟨canon_make4 hq2 hq3 hq4 hab, hc⟩)
      r hr)
  intro digits hdig
  exact RevLiftOkWith.ok (a := (eq1, digits)) rfl ⟨heq1, hdig⟩

private theorem pa_alpha_slice2_rev
    (arr : Array ProverAspis.aspis_core.field.wide_exact.WideExact 2#usize)
    (harr : HasCanon.canon arr) :
    RevLiftOk
      (core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice ProverAspis.aspis_core.field.wide_exact.WideExact))
        arr { «end» := 2#usize })
      (core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice AspisX1.aspis_core.field.wide_exact.WideExact))
        (HasTr.tr arr) { «end» := 2#usize }) := by
  intro s2 hs2
  unfold core.array.Array.index core.ops.index.IndexSlice core.slice.index.Slice.index
    core.slice.index.SliceIndexRangeToUsizeSlice core.slice.index.SliceIndexRangeToUsizeSlice.index at hs2 ⊢
  dsimp only [HasTr.tr] at hs2 ⊢
  have hlen1 : arr.val.length = 2 := by simpa using arr.property
  have hlen2 : (mapArray trWideExact arr).val.length = 2 := by simpa using (mapArray trWideExact arr).property
  have hc1 : (2#usize).val ≤ (Array.to_slice arr).length := by
    simp [Array.to_slice, Slice.length, hlen1]
  have hc2 : (2#usize).val ≤ (Array.to_slice (mapArray trWideExact arr)).length := by
    simp [Array.to_slice, Slice.length, hlen2]
  simp only [hc1, hc2, ↓reduceIte] at hs2 ⊢
  cases ok_inj_l hs2
  refine ⟨_, rfl, ?_, ?_⟩
  · apply Slice.ext
    simp [mapSlice, Slice.from_val, Array.to_slice, mapArray_val, List.slice, List.map_take]
  · intro x hx
    have hx' : x ∈ arr.val.take 2 := by simpa [Array.to_slice, List.slice] using hx
    exact harr x (List.mem_of_mem_take hx')

/-- **Stage 9 Reverse (`final_sumcheck_checks`)**:
If `AspisX1...final_sumcheck_checks` accepts (`ok (.Ok ())`) on canonical inputs, then
`ProverAspis...final_sumcheck_checks` accepts (`ok (.Ok ())`). -/
theorem x1_final_sumcheck_checks_ok_implies_pa
    {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (p : ProverAspis.verifier.Prepared) (hp : CanonPrepared p)
    (final_message : Slice U8)
    (claim : ProverAspis.aspis_core.field.wide_exact.WideExact) (hclaim : CanonWide claim)
    (rhs2 : ProverAspis.aspis_core.field.wide_exact.WideExact) (hrhs2 : CanonWide rhs2)
    (geometry : ProverAspis.verifier.QueryGeometry) (hgeom : CanonQueryGeometry geometry)
    (certificate : Slice U8)
    (hx1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks
      d2 (trPrepared p) final_message (trWideExact claim) (trWideExact rhs2)
      (trQueryGeometry geometry) certificate h2 () =
      ok (core.result.Result.Ok ())) :
    ProverAspis.verifier.candidate.one_tx.final_sumcheck_checks
      d1 p final_message claim rhs2 geometry certificate h1 () =
      ok (core.result.Result.Ok ()) := by
  have hrev :
      RevLiftOk
        (ProverAspis.verifier.candidate.one_tx.final_sumcheck_checks
          d1 p final_message claim rhs2 geometry certificate h1 ())
        (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks
          d2 (trPrepared p) final_message (trWideExact claim) (trWideExact rhs2)
          (trQueryGeometry geometry) certificate h2 ()) := by
    unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_checks
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks
    have hrow : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.ROW_CLAIMS =
        ProverAspis.verifier.candidate.one_tx.ROW_CLAIMS := by
      unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.ROW_CLAIMS
        ProverAspis.verifier.candidate.one_tx.ROW_CLAIMS; rfl
    rw [hrow]
    apply RevLiftOkWith.bind (transcript_resume_rev d1 d2 h1 h2 p.state); intro t ht
    apply RevLiftOkWith.bind (claims_bytes_rev claim rhs2); intro a _
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.bind (transcript_scalar_k_rev d1 d2 h1 h2 hd t ht
      ProverAspis.verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice a)); intro ⟨lambda, t1⟩ ⟨hlam, ht1⟩
    simp only [uncurry_apply_pair]
    apply RevLiftOkWith.bind (wide_mul_qm31_rev rhs2 lambda hrhs2 hlam); intro we hwe
    apply RevLiftOkWith.bind (wide_add_rev claim we hclaim hwe); intro we1 hwe1
    apply RevLiftOkWith.bind (pa_final_rounds_rev d1 d2 h1 h2 hd t1 ht1 certificate we1 hwe1); intro ⟨r, t2⟩ ⟨hr, _⟩
    simp only [uncurry_apply_pair]
    apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf hcf
    cases cf with
    | Break residual => exact RevLiftOk.from_residual residual
    | Continue val =>
      rcases val with ⟨current, r1⟩
      rcases hcf with ⟨hcur, hr1⟩
      simp only [ProverAspis.verifier.candidate.one_tx.Hook.note,
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok]
      apply RevLiftOkWith.bind (pa_equality_tables_rev r1 hr1); intro ⟨eq, digits⟩ ⟨heq, hdig⟩
      simp only [uncurry_apply_pair, ProverAspis.verifier.candidate.one_tx.Hook.note,
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok]
      apply RevLiftOkWith.bind (pa_final_message_at_rev final_message eq heq); intro r2 hr2
      apply RevLiftOkWith.bind (RevLiftOk.try_branch r2 hr2); intro cf1 hcf1
      cases cf1 with
      | Break residual => exact RevLiftOk.from_residual residual
      | Continue val1 =>
        simp only [ProverAspis.verifier.candidate.one_tx.Hook.note,
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok]
        apply RevLiftOkWith.bind (pa_weights_new_rev p.variant p.semantic_alpha hp.2.2.2.2.1 p.z hp.2.2.2.2.2.1)
        intro r3 hr3
        apply RevLiftOkWith.bind (RevLiftOk.try_branch r3 hr3); intro cf2 hcf2
        cases cf2 with
        | Break residual => exact RevLiftOk.from_residual residual
        | Continue val2 =>
          apply RevLiftOkWith.bind (pa_alpha_slice2_rev p.alpha hp.2.2.1); intro s1 hs1
          apply RevLiftOkWith.bind (pa_weights_mle_at_rev val2 hcf2 s1 hs1 p.kappa hp.2.1 eq heq digits hdig)
          intro r4 hr4
          apply RevLiftOkWith.bind (RevLiftOk.try_branch r4 hr4); intro cf3 hcf3
          cases cf3 with
          | Break residual => exact RevLiftOk.from_residual residual
          | Continue val3 =>
            simp only [ProverAspis.verifier.candidate.one_tx.Hook.note,
              AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok]
            -- Cluster 5 semantic bridge (already bidirectional in `pa_query_weight_mle_eq_x1`!)
            have hqw : RevLiftOk
                (ProverAspis.verifier.candidate.one_tx.query_weight_mle p geometry r1)
                (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.query_weight_mle_pairs
                  (trPrepared p) (trQueryGeometry geometry) (HasTr.tr r1)) := by
              intro r5x hr5x
              obtain ⟨q, hq_pa, hq_x1, hcq⟩ := pa_query_weight_mle_eq_x1 p geometry r1
                hgeom.1 hgeom.2.1
                (fun j => hgeom.2.2 _ (by
                  have hlt : j.val < geometry.line_z.val.length := lt_of_lt_of_le j.isLt hgeom.2.1
                  have hgetD : geometry.line_z.val.getD j.val ProverAspis.aspis_core.field.M31.ZERO =
                      geometry.line_z.val[j.val]'hlt := by
                    simp [List.getD, List.getElem?_eq_getElem hlt]
                  rw [hgetD]; exact List.getElem_mem hlt))
                hr1 hp.2.2.2.1
              have heq_r5 := ok_inj_l (hq_x1.symm.trans hr5x)
              exact ⟨.Ok q, hq_pa, heq_r5, hcq⟩
            apply RevLiftOkWith.bind hqw; intro r5 hr5
            apply RevLiftOkWith.bind (RevLiftOk.try_branch r5 hr5); intro cf4 hcf4
            cases cf4 with
            | Break residual => exact RevLiftOk.from_residual residual
            | Continue val4 =>
              simp only [ProverAspis.verifier.candidate.one_tx.Hook.note,
                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note]
              apply RevLiftOkWith.bind (qm31_mul_rev val4 lambda hcf4 hlam); intro q hq
              apply RevLiftOkWith.bind (wide_from_qm31_rev q hq); intro we2 hwe2
              apply RevLiftOkWith.bind (wide_add_rev val3 we2 hcf3 hwe2); intro combined hcomb
              apply RevLiftOkWith.bind (wide_mul_rev val1 combined hcf1 hcomb); intro we3 hwe3
              have hne :
                  core.cmp.PartialEq.ne.trait_default
                    AspisX1.aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
                    (HasTr.tr we3) (HasTr.tr current) =
                  core.cmp.PartialEq.ne.trait_default
                    ProverAspis.aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
                    we3 current := (eq_WideExact_ne we3 current).symm
              rw [hne]
              apply RevLiftOkWith.bind_eq; intro b
              cases b with
              | true => exact RevLiftOkWith.ok (a := core.result.Result.Err ProverAspis.verifier.Error.Relation) rfl trivial
              | false => exact RevLiftOkWith.ok (a := core.result.Result.Ok ()) rfl trivial
  obtain ⟨r_pa, hr_pa, hmap, _⟩ := hrev (core.result.Result.Ok ()) hx1
  cases r_pa with
  | Ok u => cases u; exact hr_pa
  | Err e => cases hmap

#print axioms x1_final_sumcheck_checks_ok_implies_pa

end CpVerif.Reverse
end
