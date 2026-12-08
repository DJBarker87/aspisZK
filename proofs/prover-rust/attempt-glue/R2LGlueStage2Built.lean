import R2LGlueStage3Canon
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_hiding
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Material

/-!
# Stage 2 Sub-Program Canonicality, Active-Zero, and Inactive-Sum-Zero Lemmas

Split from `R2LGlueStage2Material` to stay well under `-M7000`:
- `fillValues_rejectMask_eval_canon`, `maskQM31_eval_canon`, `fillValues_maskQM31_eval_canon`,
  `paddingValues_eval_canon`, `balanceTable_preserves_ne`,
- `sampleColumn_eval_built`, `sampleColumns_eval_built` (via compact inductive `colTail`),
  `sampleG_eval_built`, `samplePadding_eval_built`.
-/

theorem fillValues_rejectMask_eval_canon {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) :
    ∀ n (s : Cursor), CursorValid s →
      ∀ (values : alloc.vec.Vec aspis_core.field.M31),
        values.val.length + n < 100000 →
        (∀ x ∈ values.val, CanonM31 x) →
      ∀ (next : (core.result.Result Unit StateOnlyMaskBuildError) ×
          SeedExpander Hash × alloc.vec.Vec aspis_core.field.M31 → Program Bytes State (Result A)),
        let st := stream H false seed n s
        match st.value with
        | none =>
          ∃ v', eval H (fillValuesProgram (rejectMaskProgram 16) n (maskExpanderOf H seed s) values next) =
            let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor, v'))
            (reads H st.trace ++ p.1, p.2)
        | some _ =>
          ∃ v', v'.val.length = values.val.length + n ∧
            (∀ x ∈ v'.val, CanonM31 x) ∧
            eval H (fillValuesProgram (rejectMaskProgram 16) n (maskExpanderOf H seed s) values next) =
              let p := eval H (next (.Ok (), maskExpanderOf H seed st.cursor, v'))
              (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro s _ values _ hcan next
    exact ⟨values, by simp, hcan, by simp [fillValuesProgram, stream, reads]⟩
  | succ m ih =>
    intro s hv values hlen hcan next
    dsimp only [fillValuesProgram, stream]
    have hr := @rejectMask16_eval A platform H seed s hv (fun pair =>
      match pair.1 with
      | .Err e => next (.Err e, pair.2, values)
      | .Ok value =>
        resultProgram (alloc.vec.Vec.push values value) fun appended =>
          fillValuesProgram (rejectMaskProgram 16) m pair.2 appended next)
    dsimp only at hr
    cases hv1 : (sample H false seed 16 s).value with
    | none => rw [hv1] at hr; exact ⟨values, hr⟩
    | some v =>
      rw [hv1] at hr
      obtain ⟨v1, hpush, hv1_val⟩ := vec_push_ok_val platform values (m31Of v) (by omega)
      have hlen1 : v1.val.length = values.val.length + 1 := by rw [hv1_val]; simp
      have hcan1 : ∀ x ∈ v1.val, CanonM31 x := by
        intro x hx; rw [hv1_val, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hcan x hx
        · exact canonM31_m31Of (sample_value_lt_modulus H false seed 16 s v hv1)
      have hv_next := cursorValid_sample H false seed 16 s hv
      have hrec := ih (sample H false seed 16 s).cursor hv_next v1 (by omega) hcan1 next
      dsimp only at hrec
      cases hst : (stream H false seed m (sample H false seed 16 s).cursor).value with
      | none =>
        rw [hst] at hrec; obtain ⟨v', heq⟩ := hrec
        refine ⟨v', ?_⟩
        erw [hr]; simp only [hpush, result_program_ok]
        rw [heq]; simp [reads, List.append_assoc]
      | some xs =>
        rw [hst] at hrec; obtain ⟨v', hlv', hcv', heq⟩ := hrec
        refine ⟨v', by omega, hcv', ?_⟩
        erw [hr]; simp only [hpush, result_program_ok]
        rw [heq]; simp [reads, List.append_assoc]

theorem maskQM31_eval_canon {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (s : Cursor) (hv : CursorValid s)
    (next : (core.result.Result aspis_core.field.QM31 StateOnlyMaskBuildError) ×
      SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed 4 s
    match st.value with
    | none =>
      eval H (maskQM31Program (maskExpanderOf H seed s) next) =
        let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2)
    | some _ =>
      ∃ q : aspis_core.field.QM31,
        CanonQM31 q ∧
        eval H (maskQM31Program (maskExpanderOf H seed s) next) =
          let p := eval H (next (.Ok q, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  dsimp only [maskQM31Program, stream]
  have h1 := @rejectMask16_eval A platform H seed s hv (fun r1 =>
    match r1.1 with
    | .Err e => next (.Err e, r1.2)
    | .Ok v0 =>
      rejectMaskProgram 16 r1.2 fun r2 =>
        match r2.1 with
        | .Err e => next (.Err e, r2.2)
        | .Ok v1 =>
          rejectMaskProgram 16 r2.2 fun r3 =>
            match r3.1 with
            | .Err e => next (.Err e, r3.2)
            | .Ok v2 =>
              rejectMaskProgram 16 r3.2 fun r4 =>
                match r4.1 with
                | .Err e => next (.Err e, r4.2)
                | .Ok v3 =>
                  next (.Ok ⟨⟨v0, v1⟩, ⟨v2, v3⟩⟩, r4.2))
  dsimp only at h1
  cases hv1 : (sample H false seed 16 s).value with
  | none => rw [hv1] at h1; exact h1
  | some a =>
    rw [hv1] at h1; dsimp only at h1 ⊢
    have hv1c := cursorValid_sample H false seed 16 s hv
    have h2 := @rejectMask16_eval A platform H seed (sample H false seed 16 s).cursor hv1c (fun r2 =>
      match r2.1 with
      | .Err e => next (.Err e, r2.2)
      | .Ok v1 =>
        rejectMaskProgram 16 r2.2 fun r3 =>
          match r3.1 with
          | .Err e => next (.Err e, r3.2)
          | .Ok v2 =>
            rejectMaskProgram 16 r3.2 fun r4 =>
              match r4.1 with
              | .Err e => next (.Err e, r4.2)
              | .Ok v3 =>
                next (.Ok ⟨⟨m31Of a, v1⟩, ⟨v2, v3⟩⟩, r4.2))
    dsimp only at h2
    cases hv2 : (sample H false seed 16 (sample H false seed 16 s).cursor).value with
    | none => rw [hv2] at h2; erw [h1, h2]; simp [reads, List.append_assoc]
    | some b =>
      rw [hv2] at h2; dsimp only at h2 ⊢
      have hv2c := cursorValid_sample H false seed 16 _ hv1c
      have h3 := @rejectMask16_eval A platform H seed _ hv2c (fun r3 =>
        match r3.1 with
        | .Err e => next (.Err e, r3.2)
        | .Ok v2 =>
          rejectMaskProgram 16 r3.2 fun r4 =>
            match r4.1 with
            | .Err e => next (.Err e, r4.2)
            | .Ok v3 =>
              next (.Ok ⟨⟨m31Of a, m31Of b⟩, ⟨v2, v3⟩⟩, r4.2))
      dsimp only at h3
      cases hv3 : (sample H false seed 16 _).value with
      | none => rw [hv3] at h3; erw [h1, h2, h3]; simp [reads, List.append_assoc]
      | some c =>
        rw [hv3] at h3; dsimp only at h3 ⊢
        have hv3c := cursorValid_sample H false seed 16 _ hv2c
        have h4 := @rejectMask16_eval A platform H seed _ hv3c (fun r4 =>
          match r4.1 with
          | .Err e => next (.Err e, r4.2)
          | .Ok v3 =>
            next (.Ok ⟨⟨m31Of a, m31Of b⟩, ⟨m31Of c, v3⟩⟩, r4.2))
        dsimp only at h4
        cases hv4 : (sample H false seed 16 _).value with
        | none => rw [hv4] at h4; erw [h1, h2, h3, h4]; simp [reads, List.append_assoc]
        | some d =>
          rw [hv4] at h4; dsimp only at h4 ⊢
          have ha_c := canonM31_m31Of (sample_value_lt_modulus H false seed 16 _ a hv1)
          have hb_c := canonM31_m31Of (sample_value_lt_modulus H false seed 16 _ b hv2)
          have hc_c := canonM31_m31Of (sample_value_lt_modulus H false seed 16 _ c hv3)
          have hd_c := canonM31_m31Of (sample_value_lt_modulus H false seed 16 _ d hv4)
          refine ⟨⟨⟨m31Of a, m31Of b⟩, ⟨m31Of c, m31Of d⟩⟩, ⟨ha_c, hb_c, hc_c, hd_c⟩, ?_⟩
          erw [h1, h2, h3, h4]; simp [reads, List.append_assoc]

theorem fillValues_maskQM31_eval_canon {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) :
    ∀ n (s : Cursor), CursorValid s →
      ∀ (values : alloc.vec.Vec aspis_core.field.QM31),
        values.val.length + n < 100000 →
        (∀ q ∈ values.val, CanonQM31 q) →
      ∀ (next : (core.result.Result Unit StateOnlyMaskBuildError) ×
          SeedExpander Hash × alloc.vec.Vec aspis_core.field.QM31 → Program Bytes State (Result A)),
        let st := stream H false seed (4 * n) s
        match st.value with
        | none =>
          ∃ v', eval H (fillValuesProgram maskQM31Program n (maskExpanderOf H seed s) values next) =
            let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor, v'))
            (reads H st.trace ++ p.1, p.2)
        | some _ =>
          ∃ v', v'.val.length = values.val.length + n ∧
            (∀ q ∈ v'.val, CanonQM31 q) ∧
            eval H (fillValuesProgram maskQM31Program n (maskExpanderOf H seed s) values next) =
              let p := eval H (next (.Ok (), maskExpanderOf H seed st.cursor, v'))
              (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro s _ values _ hcan next
    exact ⟨values, by simp, hcan, by simp [fillValuesProgram, stream, reads]⟩
  | succ m ih =>
    intro s hv values hlen hcan next
    have h4 : 4 * (m + 1) = 4 + 4 * m := by omega
    have hadd := stream_add H false seed 4 (4 * m) s
    rw [← h4] at hadd; dsimp only at hadd
    have hm := @maskQM31_eval_canon A platform H seed s hv (fun pair =>
      match pair.1 with
      | .Err e => next (.Err e, pair.2, values)
      | .Ok value =>
        resultProgram (alloc.vec.Vec.push values value) fun appended =>
          fillValuesProgram maskQM31Program m pair.2 appended next)
    dsimp only at hm
    dsimp only [fillValuesProgram]
    cases hst4 : (stream H false seed 4 s).value with
    | none => rw [hst4] at hadd hm; rw [hadd, hst4]; exact ⟨values, hm⟩
    | some xs =>
      rw [hst4] at hadd hm
      rcases hadd with ⟨htr, hval, hcur⟩
      obtain ⟨q, hqc, hq⟩ := hm
      obtain ⟨v1, hpush, hv1_val⟩ := vec_push_ok_val platform values q (by omega)
      have hlen1 : v1.val.length = values.val.length + 1 := by rw [hv1_val]; simp
      have hcan1 : ∀ x ∈ v1.val, CanonQM31 x := by
        intro x hx; rw [hv1_val, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hcan x hx
        · exact hqc
      have hv1 := cursorValid_stream H false seed 4 s hv
      have hrec := ih (stream H false seed 4 s).cursor hv1 v1 (by omega) hcan1 next
      dsimp only at hrec
      cases hstR : (stream H false seed (4 * m) (stream H false seed 4 s).cursor).value with
      | none =>
        rw [hstR] at hrec hval; simp only [Option.map_none] at hval; rw [hval]
        obtain ⟨v', heq⟩ := hrec
        refine ⟨v', ?_⟩
        erw [hq]; simp only [hpush, result_program_ok]
        rw [heq, htr, hcur]; simp [reads, List.append_assoc]
      | some ys =>
        rw [hstR] at hrec hval; simp only [Option.map_some] at hval; rw [hval]
        obtain ⟨v', hlv', hcv', heq⟩ := hrec
        refine ⟨v', by omega, hcv', ?_⟩
        erw [hq]; simp only [hpush, result_program_ok]
        rw [heq, htr, hcur]; simp [reads, List.append_assoc]

private theorem usize_wrapping_add_val_m (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 100000) :
    (Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b (by omega)

theorem paddingValues_eval_canon {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize) (dep : Usize) :
    ∀ n (s : Cursor), CursorValid s →
    ∀ (values : alloc.vec.Vec aspis_core.field.QM31) (row : Usize),
      row.val + n = 1024 → values.val.length = row.val →
      (∀ q ∈ values.val, CanonQM31 q) →
      (∀ r < row.val, active.val[r]! = true → values.val[r]! = aspis_core.field.QM31.ZERO) →
    ∀ (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)),
      let st := stream H false seed (4 * countInactiveFrom active dep n row.val) s
      match st.value with
      | none =>
        eval H (paddingValuesProgram active dep n (maskExpanderOf H seed s) values row next) =
          let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2)
      | some _ =>
        ∃ v', v'.val.length = 1024 ∧
          (∀ q ∈ v'.val, CanonQM31 q) ∧
          (∀ r < 1024, active.val[r]! = true → v'.val[r]! = aspis_core.field.QM31.ZERO) ∧
          eval H (paddingValuesProgram active dep n (maskExpanderOf H seed s) values row next) =
            let p := eval H (next (.Ok v', maskExpanderOf H seed st.cursor))
            (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro s _ values row hrow hlen hcan hactz next
    have hr1024 : row.val = 1024 := by omega
    exact ⟨values, by omega, hcan, by simpa [hr1024] using hactz,
      by simp [paddingValuesProgram, countInactiveFrom, stream, reads]⟩
  | succ m ih =>
    intro s hv values row hrow hlen hcan hactz next
    have hlen_a : active.val.length = 1024 := by
      simp [show (1024#usize).val = 1024 from rfl]
    have hget_a : Aeneas.Std.Array.index_usize active row = ok (active.val[row.val]'(by omega)) := by
      unfold Aeneas.Std.Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have hget_bang : active.val[row.val]! = active.val[row.val]'(by omega) := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : row.val < active.val.length)]
    have hrow1 := usize_wrapping_add_val_m platform row 1#usize (by simp; omega)
    dsimp only [paddingValuesProgram]
    have hcif_succ : countInactiveFrom active dep (m + 1) row.val =
        (if !active.val[row.val]! && decide (row.val ≠ dep.val) then 1 else 0) +
          countInactiveFrom active dep m (row.val + 1) := by
      simp [countInactiveFrom, List.range'_succ, List.countP_cons]; omega
    rw [hcif_succ, hget_a, result_program_ok, hget_bang]
    cases hact : active.val[row.val]'(by omega)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      by_cases hne : row.val ≠ dep.val
      · have hne_u : (row != dep) = true := by
          unfold bne
          have hb : (row == dep) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hne (congrArg UScalar.val heq)
          simp [hb]
        simp only [decide_eq_true hne, ↓reduceIte, hne_u]
        have h4 : 4 * (1 + countInactiveFrom active dep m (row.val + 1)) =
            4 + 4 * countInactiveFrom active dep m (row.val + 1) := by omega
        have hadd := stream_add H false seed 4 (4 * countInactiveFrom active dep m (row.val + 1)) s
        rw [← h4] at hadd; dsimp only at hadd
        have hm := @maskQM31_eval_canon A platform H seed s hv (fun pair =>
          match pair.1 with
          | .Err e => next (.Err e, pair.2)
          | .Ok value =>
            resultProgram (alloc.vec.Vec.push values value) fun appended =>
              paddingValuesProgram active dep m pair.2 appended (Usize.wrapping_add row 1#usize) next)
        dsimp only at hm
        cases hst4 : (stream H false seed 4 s).value with
        | none => rw [hst4] at hadd hm; rw [hadd, hst4]; exact hm
        | some xs =>
          rw [hst4] at hadd hm
          rcases hadd with ⟨htr, hval, hcur⟩
          obtain ⟨q, hqc, hq⟩ := hm
          obtain ⟨v1, hpush, hv1_val⟩ := vec_push_ok_val platform values q (by omega)
          have hlen1 : v1.val.length = (Usize.wrapping_add row 1#usize).val := by
            rw [hv1_val, hrow1]; simp [hlen]
          have hcan1 : ∀ x ∈ v1.val, CanonQM31 x := by
            intro x hx; rw [hv1_val, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hcan x hx
            · exact hqc
          have hactz1 : ∀ r < (Usize.wrapping_add row 1#usize).val,
              active.val[r]! = true → v1.val[r]! = aspis_core.field.QM31.ZERO := by
            intro r hr hra
            rw [hrow1] at hr; simp only [show (1#usize).val = 1 from rfl] at hr
            by_cases hrr : r < row.val
            · rw [hv1_val, getElem!_pos _ r (by simp [hlen]; omega),
                List.getElem_append_left (by omega)]
              have := hactz r hrr hra
              rwa [getElem!_pos _ r (by omega)] at this
            · have heqr : r = row.val := by omega
              subst heqr; rw [hget_bang, hact] at hra; cases hra
          have hv1 := cursorValid_stream H false seed 4 s hv
          have hrec := ih (stream H false seed 4 s).cursor hv1 v1 (Usize.wrapping_add row 1#usize)
            (by rw [hrow1]; simp; omega) hlen1 hcan1 hactz1 next
          rw [hrow1] at hrec; simp only [show (1#usize).val = 1 from rfl] at hrec
          cases hstR : (stream H false seed (4 * countInactiveFrom active dep m (row.val + 1))
              (stream H false seed 4 s).cursor).value with
          | none =>
            rw [hstR] at hrec hval; simp only [Option.map_none] at hval; rw [hval]
            erw [hq]; simp only [hpush, result_program_ok]
            rw [hrec, htr, hcur]; simp [reads, List.append_assoc]
          | some ys =>
            rw [hstR] at hrec hval; simp only [Option.map_some] at hval; rw [hval]
            obtain ⟨v', hlv', hcv', haz', heq⟩ := hrec
            refine ⟨v', hlv', hcv', haz', ?_⟩
            erw [hq]; simp only [hpush, result_program_ok]
            rw [heq, htr, hcur]; simp [reads, List.append_assoc]
      · have hne_u : (row != dep) = false := by
          simp [bne_iff_ne]; exact UScalar.eq_of_val_eq (by omega)
        simp only [hne, decide_false, ↓reduceIte, hne_u, Bool.false_eq_true, Nat.zero_add]
        obtain ⟨v1, hpush, hv1_val⟩ := vec_push_ok_val platform values aspis_core.field.QM31.ZERO (by omega)
        simp only [hpush, result_program_ok]
        have hlen1 : v1.val.length = (Usize.wrapping_add row 1#usize).val := by
          rw [hv1_val, hrow1]; simp [hlen]
        have hcan1 : ∀ x ∈ v1.val, CanonQM31 x := by
          intro x hx; rw [hv1_val, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hcan x hx
          · exact qm31_zero_canon
        have hactz1 : ∀ r < (Usize.wrapping_add row 1#usize).val,
            active.val[r]! = true → v1.val[r]! = aspis_core.field.QM31.ZERO := by
          intro r hr hra
          rw [hrow1] at hr; simp only [show (1#usize).val = 1 from rfl] at hr
          by_cases hrr : r < row.val
          · rw [hv1_val, getElem!_pos _ r (by simp [hlen]; omega),
              List.getElem_append_left (by omega)]
            have := hactz r hrr hra
            rwa [getElem!_pos _ r (by omega)] at this
          · have heqr : r = row.val := by omega
            subst heqr; rw [hget_bang, hact] at hra; cases hra
        have hrec := ih s hv v1 (Usize.wrapping_add row 1#usize)
          (by rw [hrow1]; simp; omega) hlen1 hcan1 hactz1 next
        rw [hrow1] at hrec; simp only [show (1#usize).val = 1 from rfl] at hrec
        cases hstR : (stream H false seed (4 * countInactiveFrom active dep m (row.val + 1)) s).value with
        | none => rw [hstR] at hrec; exact hrec
        | some ys => rw [hstR] at hrec; exact hrec
    · simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true, Nat.zero_add]
      obtain ⟨v1, hpush, hv1_val⟩ := vec_push_ok_val platform values aspis_core.field.QM31.ZERO (by omega)
      simp only [hpush, result_program_ok]
      have hlen1 : v1.val.length = (Usize.wrapping_add row 1#usize).val := by
        rw [hv1_val, hrow1]; simp [hlen]
      have hcan1 : ∀ x ∈ v1.val, CanonQM31 x := by
        intro x hx; rw [hv1_val, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hcan x hx
        · exact qm31_zero_canon
      have hactz1 : ∀ r < (Usize.wrapping_add row 1#usize).val,
          active.val[r]! = true → v1.val[r]! = aspis_core.field.QM31.ZERO := by
        intro r hr hra
        rw [hrow1] at hr; simp only [show (1#usize).val = 1 from rfl] at hr
        by_cases hrr : r < row.val
        · rw [hv1_val, getElem!_pos _ r (by simp [hlen]; omega),
            List.getElem_append_left (by omega)]
          have := hactz r hrr hra
          rwa [getElem!_pos _ r (by omega)] at this
        · have heqr : r = row.val := by omega
          subst heqr
          rw [hv1_val, getElem!_pos _ row.val (by simp [hlen]),
            List.getElem_append_right (by omega)]
          simp [hlen]
      have hrec := ih s hv v1 (Usize.wrapping_add row 1#usize)
        (by rw [hrow1]; simp; omega) hlen1 hcan1 hactz1 next
      rw [hrow1] at hrec; simp only [show (1#usize).val = 1 from rfl] at hrec
      cases hstR : (stream H false seed (4 * countInactiveFrom active dep m (row.val + 1)) s).value with
      | none => rw [hstR] at hrec; exact hrec
      | some ys => rw [hstR] at hrec; exact hrec

theorem balanceTable_preserves_ne (_platform : I1.PlatformWord64)
    (values balanced : Slice aspis_core.field.QM31) (hvlen : values.val.length = 1024)
    (dep : Usize) (hdep : dep.val < 1024)
    (active : Array Bool 1024#usize) (hinact : active.val[dep.val]! = false)
    (hbal : balanceTable values dep active = ok (.Ok (), balanced)) :
    ∀ r < 1024, r ≠ dep.val → balanced.val[r]! = values.val[r]! := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hlen_eq : Slice.len values = 1024#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hvlen, h1024])
  have hlen_a : active.val.length = 1024 := by rw [active.property, h1024]
  have hget_a : Array.index_usize active dep = ok false := by
    unfold Array.index_usize
    rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have : active.val[dep.val]'(by omega) = false := by
      simpa [List.getElem!_eq_getElem?_getD, hlen_a, hdep] using hinact
    rw [this]
  unfold balanceTable at hbal
  simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hget_a, bind_ok] at hbal
  rcases ledger_result_cases (tableSum aspis_core.field.QM31.add values active dep 1024 aspis_core.field.QM31.ZERO 0#usize) with
    ⟨sum, hsum⟩ | ⟨e, hsum⟩ | hsum
  · rw [hsum] at hbal; simp only [bind_ok] at hbal
    obtain ⟨repl, hrepl⟩ := qm31_sub_ok aspis_core.field.QM31.ZERO sum
    rw [hrepl] at hbal; simp only [bind_ok] at hbal
    obtain ⟨u, hu, hu_val⟩ := I2.spec_to_ok29 (Slice.update_spec values dep repl (by
      change dep.val < values.val.length; rw [hvlen]; exact hdep))
    rw [hu] at hbal; simp only [bind_ok] at hbal
    have hbu := ok.injEq.mp hbal
    cases hbu
    intro r hr hne
    rw [hu_val, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne),
      ← List.getElem!_eq_getElem?_getD]
  · rw [hsum] at hbal; simp at hbal
  · rw [hsum] at hbal; simp at hbal

private theorem listN_heq_b {α : Type} :
    ∀ {n1 n2 : Nat} (v1 : Data.ListN.ListN α n1) (v2 : Data.ListN.ListN α n2),
      v1.toList = v2.toList → n1 = n2 ∧ HEq v1 v2
  | _, _, .nil, .nil, _ => ⟨rfl, HEq.rfl⟩
  | _, _, .cons a v1', .cons b v2', h => by
      simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      obtain ⟨hn, hv⟩ := listN_heq_b v1' v2' h'
      subst hn; cases eq_of_heq hv; exact ⟨rfl, HEq.rfl⟩

private theorem vec_giveBack_deref {α : Type} (v : alloc.vec.Vec α) (s : Slice α) :
    alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut v).2 s) = s := by
  have hval : (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut v).2 s)).val = s.val := by
    cases v; simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val]
  generalize h1 : alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut v).2 s) = s1 at hval ⊢
  cases s1 with
  | mk l1 v1 b1 =>
    cases s with
    | mk l2 v2 b2 =>
      obtain ⟨hl, hv⟩ := listN_heq_b v1 v2 hval
      subst hl; cases eq_of_heq hv; rfl

theorem sampleColumn_eval_built {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (s : Cursor) (hv : CursorValid s)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.M31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed 1024 s
    match st.value with
    | none =>
      eval H (sampleColumnProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2)
    | some _ =>
      ∃ col : alloc.vec.Vec aspis_core.field.M31,
        col.val.length = 1024 ∧
        (∀ x ∈ col.val, CanonM31 x) ∧
        prover.inactive_sum_m31 (alloc.vec.Vec.deref col)
          aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO ∧
        eval H (sampleColumnProgram (maskExpanderOf H seed s) active 0#usize next) =
          let p := eval H (next (.Ok col, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  dsimp only [sampleColumnProgram]
  have hfv := @fillValues_rejectMask_eval_canon A platform H seed 1024 s hv
    (alloc.vec.Vec.with_capacity aspis_core.field.M31 1024#usize)
    (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity])
    (fun triple =>
      match triple.1 with
      | .Err e => next (.Err e, triple.2.1)
      | .Ok _ =>
        let (slice, giveBack) := alloc.vec.Vec.deref_mut triple.2.2
        resultProgram (Material.balanceM31Table slice 0#usize active) fun bres =>
          match bres.1 with
          | .Ok _ => next (.Ok (giveBack bres.2), triple.2.1)
          | .Err e => next (.Err e, triple.2.1))
  dsimp only at hfv
  cases hst : (stream H false seed 1024 s).value with
  | none => rw [hst] at hfv; obtain ⟨v', heq⟩ := hfv; exact heq
  | some xs =>
    rw [hst] at hfv
    obtain ⟨v', hlv', hcv', heq⟩ := hfv
    simp only [alloc.vec.Vec.with_capacity, Nat.zero_add] at hlv'
    have hdm : (alloc.vec.Vec.deref_mut v').1.val.length = 1024 := by cases v'; exact hlv'
    have hdmc : ∀ x ∈ (alloc.vec.Vec.deref_mut v').1.val, CanonM31 x := by cases v'; exact hcv'
    obtain ⟨bal, hbal, hbal_len, hbal_can, hbal_zero⟩ :=
      balanceM31Table_inactive_sum_zero platform (alloc.vec.Vec.deref_mut v').1 hdm hdmc
        0#usize (by decide) active aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hmatch (by simpa using hact0)
    refine ⟨(alloc.vec.Vec.deref_mut v').2 bal, by cases v'; exact hbal_len,
      by cases v'; exact hbal_can, by rw [vec_giveBack_deref]; exact hbal_zero, ?_⟩
    erw [heq]; simp only [hbal, result_program_ok]

private def colBuiltOk (c : alloc.vec.Vec aspis_core.field.M31) : Prop :=
  c.val.length = 1024 ∧ (∀ x ∈ c.val, CanonM31 x) ∧
  prover.inactive_sum_m31 (alloc.vec.Vec.deref c)
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO

private def colTailProg {A : Type}
    (active : Aeneas.Std.Array Bool 1024#usize) :
    (m : Nat) → (acc : List (alloc.vec.Vec aspis_core.field.M31)) → acc.length + m = 10 →
    SeedExpander Hash →
    ((core.result.Result (Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
        StateOnlyMaskBuildError) × SeedExpander Hash → Program Bytes State (Result A)) →
    Program Bytes State (Result A)
  | 0, acc, hlen, exp, k =>
    k (.Ok (Aeneas.Std.Array.make 10#usize acc.reverse (by rw [List.length_reverse]; exact hlen)), exp)
  | m + 1, acc, hlen, exp, k =>
    sampleThenProgram (sampleColumnProgram exp active 0#usize)
      (fun col st => colTailProg active m (col :: acc) (by simp; omega) st) k

private theorem colTailProg_eval_built {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (next : (core.result.Result (Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
        StateOnlyMaskBuildError) × SeedExpander Hash → Program Bytes State (Result A)) :
    ∀ (m : Nat) (acc : List (alloc.vec.Vec aspis_core.field.M31))
      (hlen : acc.length + m = 10),
      (∀ c ∈ acc, colBuiltOk c) →
      ∀ (s : Cursor), CursorValid s →
        let st := stream H false seed (m * 1024) s
        match st.value with
        | none =>
          eval H (colTailProg active m acc hlen (maskExpanderOf H seed s) next) =
            let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
            (reads H st.trace ++ p.1, p.2)
        | some _ =>
          ∃ cols : Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize,
            (∀ i < 10, colBuiltOk (cols.val[i]!)) ∧
            eval H (colTailProg active m acc hlen (maskExpanderOf H seed s) next) =
              let p := eval H (next (.Ok cols, maskExpanderOf H seed st.cursor))
              (reads H st.trace ++ p.1, p.2) := by
  intro m
  induction m with
  | zero =>
    intro acc hlen hacc s _
    have hrev_len : acc.reverse.length = (10#usize).val := by rw [List.length_reverse]; exact hlen
    let cols := Aeneas.Std.Array.make 10#usize acc.reverse hrev_len
    refine ⟨cols, ?_, by simp [colTailProg, stream, reads, cols]⟩
    intro i hi
    have hcols_val : cols.val = acc.reverse := by simp [cols]
    rw [hcols_val, getElem!_pos _ i (by rw [List.length_reverse]; omega)]
    exact hacc _ (List.mem_reverse.mp (List.getElem_mem _))
  | succ k ih =>
    intro acc hlen hacc s hv
    have hmul : (k + 1) * 1024 = 1024 + k * 1024 := by omega
    have hadd := stream_add H false seed 1024 (k * 1024) s
    rw [← hmul] at hadd; dsimp only at hadd
    have hc := @sampleColumn_eval_built A platform H seed active hact0 hmatch s hv (fun r =>
      match r.1 with
      | .Ok col => colTailProg active k (col :: acc) (by simp; omega) r.2 next
      | .Err e => next (.Err e, r.2))
    dsimp only at hc ⊢
    dsimp only [colTailProg, sampleThenProgram]
    rcases Option.eq_none_or_eq_some (stream H false seed 1024 s).value with hst1 | ⟨xs, hst1⟩
    · rw [hst1] at hadd hc; rw [hadd, hst1]; exact hc
    · rw [hst1] at hadd hc
      rcases hadd with ⟨htr, hval, hcur⟩
      obtain ⟨col, hcl, hcc, hcz, heqc⟩ := hc
      have hacc' : ∀ c ∈ col :: acc, colBuiltOk c := by
        intro c hc'; rcases List.mem_cons.mp hc' with rfl | hc'
        · exact ⟨hcl, hcc, hcz⟩
        · exact hacc c hc'
      have hv1 := cursorValid_stream H false seed 1024 s hv
      have hrec := ih (col :: acc) (by simp; omega) hacc' (stream H false seed 1024 s).cursor hv1
      dsimp only at hrec
      rcases Option.eq_none_or_eq_some (stream H false seed (k * 1024) (stream H false seed 1024 s).cursor).value with
        hst2 | ⟨ys, hst2⟩
      · rw [hst2] at hrec hval; simp only [Option.map_none] at hval; rw [hval]
        erw [heqc]; rw [hrec, htr, hcur]; simp [reads, List.append_assoc]
      · rw [hst2] at hrec hval; simp only [Option.map_some] at hval; rw [hval]
        obtain ⟨cols, haok, heqt⟩ := hrec
        refine ⟨cols, haok, ?_⟩
        erw [heqc]; rw [heqt, htr, hcur]; simp [reads, List.append_assoc]

private theorem sampleThen_congr {A α β : Type}
    (p : ((core.result.Result α StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) → Program Bytes State (Result A))
    {f g : α → SeedExpander Hash →
      ((core.result.Result β StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A)) → Program Bytes State (Result A)}
    (h : ∀ a st k, f a st k = g a st k) (k) :
    sampleThenProgram p f k = sampleThenProgram p g k := by
  unfold sampleThenProgram
  congr 1; funext r; cases r.1 with
  | Ok a => exact h a r.2 k
  | Err _ => rfl

theorem sampleColumns_eval_built {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (s : Cursor) (hv : CursorValid s)
    (next : (core.result.Result (Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
        StateOnlyMaskBuildError) × SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed (10 * 1024) s
    match st.value with
    | none =>
      eval H (sampleColumnsProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2)
    | some _ =>
      ∃ cols : Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize,
        (∀ i < 10, (cols.val[i]!).val.length = 1024) ∧
        (∀ i < 10, ∀ x ∈ (cols.val[i]!).val, CanonM31 x) ∧
        (∀ i < 10, prover.inactive_sum_m31 (alloc.vec.Vec.deref (cols.val[i]!))
          aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO) ∧
        eval H (sampleColumnsProgram (maskExpanderOf H seed s) active 0#usize next) =
          let p := eval H (next (.Ok cols, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  have heq_prog : sampleColumnsProgram (maskExpanderOf H seed s) active 0#usize next =
      colTailProg active 10 [] (by simp) (maskExpanderOf H seed s) next := by
    unfold sampleColumnsProgram
    refine sampleThen_congr _ (fun v0 st1 k => ?_) next
    refine sampleThen_congr _ (fun v1 st2 k => ?_) k
    refine sampleThen_congr _ (fun v2 st3 k => ?_) k
    refine sampleThen_congr _ (fun v3 st4 k => ?_) k
    refine sampleThen_congr _ (fun v4 st5 k => ?_) k
    refine sampleThen_congr _ (fun v5 st6 k => ?_) k
    refine sampleThen_congr _ (fun v6 st7 k => ?_) k
    refine sampleThen_congr _ (fun v7 st8 k => ?_) k
    refine sampleThen_congr _ (fun v8 st9 k => ?_) k
    refine sampleThen_congr _ (fun v9 st10 k => ?_) k
    rfl
  rw [heq_prog]
  have hres := colTailProg_eval_built platform H seed active hact0 hmatch next 10 [] (by simp) (by simp) s hv
  dsimp only at hres ⊢
  rcases Option.eq_none_or_eq_some (stream H false seed (10 * 1024) s).value with hst | ⟨xs, hst⟩
  · rw [hst] at hres ⊢; exact hres
  · rw [hst] at hres ⊢
    obtain ⟨cols, haok, heq⟩ := hres
    exact ⟨cols, fun i hi => (haok i hi).1, fun i hi => (haok i hi).2.1,
      fun i hi => (haok i hi).2.2, heq⟩

theorem sampleG_eval_built {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (s : Cursor) (hv : CursorValid s)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed (4 * 1024) s
    match st.value with
    | none =>
      eval H (sampleGProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2)
    | some _ =>
      ∃ g : alloc.vec.Vec aspis_core.field.QM31,
        g.val.length = 1024 ∧
        (∀ q ∈ g.val, CanonQM31 q) ∧
        prover.inactive_sum_k (alloc.vec.Vec.deref g)
          aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO ∧
        eval H (sampleGProgram (maskExpanderOf H seed s) active 0#usize next) =
          let p := eval H (next (.Ok g, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  dsimp only [sampleGProgram]
  have hfv := @fillValues_maskQM31_eval_canon A platform H seed 1024 s hv
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize)
    (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity])
    (fun triple =>
      match triple.1 with
      | .Err e => next (.Err e, triple.2.1)
      | .Ok _ =>
        let (slice, giveBack) := alloc.vec.Vec.deref_mut triple.2.2
        resultProgram (Material.balanceTable slice 0#usize active) fun bres =>
          match bres.1 with
          | .Ok _ => next (.Ok (giveBack bres.2), triple.2.1)
          | .Err e => next (.Err e, triple.2.1))
  dsimp only at hfv
  cases hst : (stream H false seed (4 * 1024) s).value with
  | none => rw [hst] at hfv; obtain ⟨v', heq⟩ := hfv; exact heq
  | some xs =>
    rw [hst] at hfv
    obtain ⟨v', hlv', hcv', heq⟩ := hfv
    simp only [alloc.vec.Vec.with_capacity, Nat.zero_add] at hlv'
    have hdm : (alloc.vec.Vec.deref_mut v').1.val.length = 1024 := by cases v'; exact hlv'
    have hdmc : ∀ q ∈ (alloc.vec.Vec.deref_mut v').1.val, CanonQM31 q := by cases v'; exact hcv'
    obtain ⟨bal, hbal, hbal_len, hbal_can, hbal_zero⟩ :=
      balanceTable_inactive_sum_zero platform (alloc.vec.Vec.deref_mut v').1 hdm hdmc
        0#usize (by decide) active aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hmatch (by simpa using hact0)
    refine ⟨(alloc.vec.Vec.deref_mut v').2 bal, by cases v'; exact hbal_len,
      by cases v'; exact hbal_can, by rw [vec_giveBack_deref]; exact hbal_zero, ?_⟩
    erw [heq]; simp only [hbal, result_program_ok]

theorem samplePadding_eval_built {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (s : Cursor) (hv : CursorValid s)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed (4 * countInactiveFrom active 0#usize 1024 0) s
    match st.value with
    | none =>
      eval H (samplePaddingProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Err .MaskSampleExhausted, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2)
    | some _ =>
      ∃ pad : alloc.vec.Vec aspis_core.field.QM31,
        pad.val.length = 1024 ∧
        (∀ q ∈ pad.val, CanonQM31 q) ∧
        prover.inactive_sum_k (alloc.vec.Vec.deref pad)
          aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO ∧
        (∀ r < 1024, active.val[r]! = true → pad.val[r]! = aspis_core.field.QM31.ZERO) ∧
        eval H (samplePaddingProgram (maskExpanderOf H seed s) active 0#usize next) =
          let p := eval H (next (.Ok pad, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  have hpv := @paddingValues_eval_canon A platform H seed active 0#usize 1024 s hv
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) 0#usize
    (Nat.zero_add 1024)
    (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity])
    (by intro r hr; simp at hr)
    (fun pair =>
      match pair.1 with
      | .Err e => next (.Err e, pair.2)
      | .Ok values =>
        let (slice, giveBack) := alloc.vec.Vec.deref_mut values
        resultProgram (Material.balanceTable slice 0#usize active) fun bres =>
          match bres.1 with
          | .Ok _ => next (.Ok (giveBack bres.2), pair.2)
          | .Err e => next (.Err e, pair.2))
  dsimp only at hpv
  have h0v : (0#usize).val = 0 := rfl
  rw [h0v] at hpv
  dsimp only
  cases hst : (stream H false seed (4 * countInactiveFrom active 0#usize 1024 0) s).value with
  | none => rw [hst] at hpv; exact hpv
  | some xs =>
    rw [hst] at hpv
    obtain ⟨v', hlv', hcv', haz', heq⟩ := hpv
    have hdm : (alloc.vec.Vec.deref_mut v').1.val.length = 1024 := by cases v'; exact hlv'
    have hdmc : ∀ q ∈ (alloc.vec.Vec.deref_mut v').1.val, CanonQM31 q := by cases v'; exact hcv'
    obtain ⟨bal, hbal, hbal_len, hbal_can, hbal_zero⟩ :=
      balanceTable_inactive_sum_zero platform (alloc.vec.Vec.deref_mut v').1 hdm hdmc
        0#usize (by decide) active aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hmatch (by simpa using hact0)
    have hpres := balanceTable_preserves_ne platform (alloc.vec.Vec.deref_mut v').1 bal hdm
      0#usize (by decide) active (by simpa using hact0) hbal
    have hbal_actz : ∀ r < 1024, active.val[r]! = true →
        ((alloc.vec.Vec.deref_mut v').2 bal).val[r]! = aspis_core.field.QM31.ZERO := by
      intro r hr hra
      have hne0 : r ≠ (0#usize).val := by
        intro h0; rw [h0, h0v] at hra; rw [hact0] at hra; cases hra
      have h1 : ((alloc.vec.Vec.deref_mut v').2 bal).val[r]! = bal.val[r]! := by cases v'; rfl
      have h2 : (alloc.vec.Vec.deref_mut v').1.val[r]! = v'.val[r]! := by cases v'; rfl
      rw [h1, hpres r hr hne0, h2]
      exact haz' r hr hra
    refine ⟨(alloc.vec.Vec.deref_mut v').2 bal, by cases v'; exact hbal_len,
      by cases v'; exact hbal_can, by rw [vec_giveBack_deref]; exact hbal_zero, hbal_actz, ?_⟩
    unfold samplePaddingProgram
    erw [heq]; simp only [hbal, result_program_ok]

#print axioms sampleColumns_eval_built
#print axioms sampleG_eval_built
#print axioms samplePadding_eval_built

end PTOP.R2L.Glue
