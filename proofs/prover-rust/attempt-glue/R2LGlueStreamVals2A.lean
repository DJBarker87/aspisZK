import PlatformWord
import R2LGlueStage2Material

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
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
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Material PTOP.R2L.Stages

/-!
# Exact Stream Value Tracking for Stage 2 (`ms`, 21345 words) and Stage 3 (`ds`, 4096 words)

Extends `R2LGlueStage2Built`, `R2LGlueStage2Material`, and `R2LGlueStage3Canon` to track
the exact sampled `M31` / `QM31` values produced from the model's `ms` and `ds` lists:
- `mat.c1[j] = m31Of ms[j]` (`j < 3773`)
- `mat.mask_only_c1[c][r] = m31Of ms[3773 + 1024*c + r]` (`c < 10, 0 < r < 1024`)
- `mat.g[r] = qm31Of4 ms[14013 + 4*r .. 14013 + 4*r + 3]` (`0 < r < 1024`)
- `mat.h1_padding[r] = qm31Of4 ms[18109 + 4*k .. 18109 + 4*k + 3]` (`0 < r < 1024` inactive,
  `k = countInactiveFrom active 0#usize r 0`)
- `d_vec[r] = qm31Of4 ds[4*r .. 4*r + 3]` (`0 < r < 1024`)
-/

def qm31Of4 (a b c d : Nat) : aspis_core.field.QM31 :=
  ⟨⟨m31Of a, m31Of b⟩, ⟨m31Of c, m31Of d⟩⟩

theorem stream_value_length (H : Hash) (source : Bool) (seed : State) :
    ∀ n (s : Cursor) (xs : List Nat),
      (stream H source seed n s).value = some xs → xs.length = n := by
  intro n
  induction n with
  | zero =>
    intro s xs h
    simp only [stream, Option.some.injEq] at h
    subst h; rfl
  | succ m ih =>
    intro s xs h
    simp only [stream] at h
    cases hv : (sample H source seed 16 s).value with
    | none => rw [hv] at h; simp at h
    | some v =>
      rw [hv] at h
      cases hst : (stream H source seed m (sample H source seed 16 s).cursor).value with
      | none => rw [hst] at h; simp at h
      | some ys =>
        rw [hst] at h; simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simp [ih _ ys hst]

theorem stream_add_some (H : Hash) (source : Bool) (seed : State) (n1 n2 : Nat)
    (s : Cursor) (xs : List Nat)
    (h : (stream H source seed (n1 + n2) s).value = some xs) :
    ∃ xs1 xs2,
      (stream H source seed n1 s).value = some xs1 ∧
      (stream H source seed n2 (stream H source seed n1 s).cursor).value = some xs2 ∧
      xs = xs1 ++ xs2 ∧
      xs1.length = n1 ∧ xs2.length = n2 ∧
      (stream H source seed (n1 + n2) s).trace =
        (stream H source seed n1 s).trace ++
        (stream H source seed n2 (stream H source seed n1 s).cursor).trace ∧
      (stream H source seed (n1 + n2) s).cursor =
        (stream H source seed n2 (stream H source seed n1 s).cursor).cursor := by
  have hadd := stream_add H source seed n1 n2 s
  dsimp only at hadd
  cases h1 : (stream H source seed n1 s).value with
  | none =>
    rw [h1] at hadd; rw [hadd, h1] at h; cases h
  | some xs1 =>
    rw [h1] at hadd
    obtain ⟨htr, hval, hcur⟩ := hadd
    rw [hval] at h
    cases h2 : (stream H source seed n2 (stream H source seed n1 s).cursor).value with
    | none => rw [h2] at h; cases h
    | some xs2 =>
      rw [h2] at h; simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨xs1, xs2, rfl, rfl, h.symm,
        stream_value_length H source seed n1 s xs1 h1,
        stream_value_length H source seed n2 _ xs2 h2,
        htr, hcur⟩

/-! ## 1. `fillValues` (M31) exact values -/

theorem fillValues_rejectMask_eval_vals {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) :
    ∀ n (s : Cursor), CursorValid s →
      ∀ (values : alloc.vec.Vec aspis_core.field.M31),
        values.val.length + n < 100000 →
        (∀ x ∈ values.val, CanonM31 x) →
      ∀ (xs : List Nat),
        (stream H false seed n s).value = some xs →
      ∀ (next : (core.result.Result Unit StateOnlyMaskBuildError) ×
          SeedExpander Hash × alloc.vec.Vec aspis_core.field.M31 → Program Bytes State (Result A)),
        let st := stream H false seed n s
        ∃ v', v'.val = values.val ++ xs.map m31Of ∧
          (∀ x ∈ v'.val, CanonM31 x) ∧
          eval H (fillValuesProgram (rejectMaskProgram 16) n (maskExpanderOf H seed s) values next) =
            let p := eval H (next (.Ok (), maskExpanderOf H seed st.cursor, v'))
            (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro s _ values _ hcan xs hxs next
    simp only [stream, Option.some.injEq] at hxs
    subst hxs
    exact ⟨values, by simp, hcan, by simp [fillValuesProgram, stream, reads]⟩
  | succ m ih =>
    intro s hv values hlen hcan xs hxs next
    dsimp only [fillValuesProgram, stream]
    simp only [stream] at hxs
    cases hv1 : (sample H false seed 16 s).value with
    | none => rw [hv1] at hxs; simp at hxs
    | some v =>
      rw [hv1] at hxs
      cases hst : (stream H false seed m (sample H false seed 16 s).cursor).value with
      | none => rw [hst] at hxs; simp at hxs
      | some ys =>
        rw [hst] at hxs; simp only [Option.map_some, Option.some.injEq] at hxs
        subst hxs
        have hr := @rejectMask16_eval A platform H seed s hv (fun pair =>
          match pair.1 with
          | .Err e => next (.Err e, pair.2, values)
          | .Ok value =>
            resultProgram (alloc.vec.Vec.push values value) fun appended =>
              fillValuesProgram (rejectMaskProgram 16) m pair.2 appended next)
        dsimp only at hr; rw [hv1] at hr
        obtain ⟨v1, hpush, hv1_val⟩ := vec_push_ok_val platform values (m31Of v) (by omega)
        have hlen1 : v1.val.length = values.val.length + 1 := by rw [hv1_val]; simp
        have hcan1 : ∀ x ∈ v1.val, CanonM31 x := by
          intro x hx; rw [hv1_val, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hcan x hx
          · exact canonM31_m31Of (sample_value_lt_modulus H false seed 16 s v hv1)
        have hv_next := cursorValid_sample H false seed 16 s hv
        obtain ⟨v', hv'_val, hcv', heq⟩ := ih _ hv_next v1 (by omega) hcan1 ys hst next
        refine ⟨v', ?_, hcv', ?_⟩
        · rw [hv'_val, hv1_val]; simp [List.append_assoc]
        · erw [hr]; simp only [hpush, result_program_ok]
          rw [heq]; simp [reads, List.append_assoc]

/-! ## 2. `maskQM31` and `fillValues` (QM31) exact values -/

theorem maskQM31_eval_vals {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (s : Cursor) (hv : CursorValid s)
    (xs : List Nat) (hxs : (stream H false seed 4 s).value = some xs)
    (next : (core.result.Result aspis_core.field.QM31 StateOnlyMaskBuildError) ×
      SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed 4 s
    let q := qm31Of4 xs[0]! xs[1]! xs[2]! xs[3]!
    CanonQM31 q ∧
    eval H (maskQM31Program (maskExpanderOf H seed s) next) =
      let p := eval H (next (.Ok q, maskExpanderOf H seed st.cursor))
      (reads H st.trace ++ p.1, p.2) := by
  dsimp only [maskQM31Program, stream]
  simp only [stream] at hxs
  cases hv1 : (sample H false seed 16 s).value with
  | none => rw [hv1] at hxs; simp at hxs
  | some a =>
    rw [hv1] at hxs
    have hv1c := cursorValid_sample H false seed 16 s hv
    cases hv2 : (sample H false seed 16 (sample H false seed 16 s).cursor).value with
    | none => rw [hv2] at hxs; simp at hxs
    | some b =>
      rw [hv2] at hxs
      have hv2c := cursorValid_sample H false seed 16 _ hv1c
      cases hv3 : (sample H false seed 16 _).value with
      | none => rw [hv3] at hxs; simp at hxs
      | some c =>
        rw [hv3] at hxs
        have hv3c := cursorValid_sample H false seed 16 _ hv2c
        cases hv4 : (sample H false seed 16 _).value with
        | none => rw [hv4] at hxs; simp at hxs
        | some d =>
          rw [hv4] at hxs
          simp only [Option.map_some, Option.some.injEq] at hxs
          subst hxs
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
          dsimp only at h1; rw [hv1] at h1
          have h2 := @rejectMask16_eval A platform H seed _ hv1c (fun r2 =>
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
          dsimp only at h2; rw [hv2] at h2
          have h3 := @rejectMask16_eval A platform H seed _ hv2c (fun r3 =>
            match r3.1 with
            | .Err e => next (.Err e, r3.2)
            | .Ok v2 =>
              rejectMaskProgram 16 r3.2 fun r4 =>
                match r4.1 with
                | .Err e => next (.Err e, r4.2)
                | .Ok v3 =>
                  next (.Ok ⟨⟨m31Of a, m31Of b⟩, ⟨v2, v3⟩⟩, r4.2))
          dsimp only at h3; rw [hv3] at h3
          have h4 := @rejectMask16_eval A platform H seed _ hv3c (fun r4 =>
            match r4.1 with
            | .Err e => next (.Err e, r4.2)
            | .Ok v3 =>
              next (.Ok ⟨⟨m31Of a, m31Of b⟩, ⟨m31Of c, v3⟩⟩, r4.2))
          dsimp only at h4; rw [hv4] at h4
          have ha_c := canonM31_m31Of (sample_value_lt_modulus H false seed 16 _ a hv1)
          have hb_c := canonM31_m31Of (sample_value_lt_modulus H false seed 16 _ b hv2)
          have hc_c := canonM31_m31Of (sample_value_lt_modulus H false seed 16 _ c hv3)
          have hd_c := canonM31_m31Of (sample_value_lt_modulus H false seed 16 _ d hv4)
          refine ⟨⟨ha_c, hb_c, hc_c, hd_c⟩, ?_⟩
          erw [h1, h2, h3, h4]
          simp [qm31Of4, reads, List.append_assoc]

theorem fillValues_maskQM31_eval_vals {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) :
    ∀ n (s : Cursor), CursorValid s →
      ∀ (values : alloc.vec.Vec aspis_core.field.QM31),
        values.val.length + n < 100000 →
        (∀ q ∈ values.val, CanonQM31 q) →
      ∀ (xs : List Nat),
        (stream H false seed (4 * n) s).value = some xs →
      ∀ (next : (core.result.Result Unit StateOnlyMaskBuildError) ×
          SeedExpander Hash × alloc.vec.Vec aspis_core.field.QM31 → Program Bytes State (Result A)),
        let st := stream H false seed (4 * n) s
        ∃ v', v'.val.length = values.val.length + n ∧
          (∀ q ∈ v'.val, CanonQM31 q) ∧
          (∀ r < values.val.length, v'.val[r]! = values.val[r]!) ∧
          (∀ r < n, v'.val[values.val.length + r]! =
            qm31Of4 xs[4 * r]! xs[4 * r + 1]! xs[4 * r + 2]! xs[4 * r + 3]!) ∧
          eval H (fillValuesProgram maskQM31Program n (maskExpanderOf H seed s) values next) =
            let p := eval H (next (.Ok (), maskExpanderOf H seed st.cursor, v'))
            (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro s _ values _ hcan xs hxs next
    simp only [Nat.mul_zero, stream, Option.some.injEq] at hxs
    subst hxs
    exact ⟨values, by simp, hcan, fun _ _ => rfl, fun r hr => by omega,
      by simp [fillValuesProgram, stream, reads]⟩
  | succ m ih =>
    intro s hv values hlen hcan xs hxs next
    have hmul : 4 * (m + 1) = 4 + 4 * m := by omega
    rw [hmul] at hxs
    obtain ⟨xs1, xs2, h1, h2, hxs_eq, hlen1, _, htr, hcur⟩ :=
      stream_add_some H false seed 4 (4 * m) s xs hxs
    dsimp only [fillValuesProgram]
    have hm1 := @maskQM31_eval_vals A platform H seed s hv xs1 h1 (fun pair =>
      match pair.1 with
      | .Err e => next (.Err e, pair.2, values)
      | .Ok value =>
        resultProgram (alloc.vec.Vec.push values value) fun appended =>
          fillValuesProgram maskQM31Program m pair.2 appended next)
    obtain ⟨hq_can, hq_eval⟩ := hm1
    set q := qm31Of4 xs1[0]! xs1[1]! xs1[2]! xs1[3]!
    obtain ⟨v1, hpush, hv1_val⟩ := vec_push_ok_val platform values q (by omega)
    have hv1_len : v1.val.length = values.val.length + 1 := by rw [hv1_val]; simp
    have hcan1 : ∀ x ∈ v1.val, CanonQM31 x := by
      intro x hx; rw [hv1_val, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hcan x hx
      · exact hq_can
    have hv_next := cursorValid_stream H false seed 4 s hv
    obtain ⟨v', hv'_len, hcv', hpre, htail, heq⟩ :=
      ih _ hv_next v1 (by omega) hcan1 xs2 h2 next
    refine ⟨v', by omega, hcv', ?_, ?_, ?_⟩
    · intro r hr
      have h1r := hpre r (by omega)
      rw [h1r, hv1_val, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hr,
        ← List.getElem!_eq_getElem?_getD]
    · intro r hr
      cases r with
      | zero =>
        have h0 := hpre values.val.length (by omega)
        rw [Nat.add_zero, h0, hv1_val]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hxs_eq]
        have hg : ∀ k < 4, (xs1 ++ xs2)[k]?.getD default = xs1[k]! := fun k hk => by
          rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
        simp only [Nat.mul_zero, Nat.zero_add]
        rw [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega)]
      | succ r' =>
        have hr' : r' < m := by omega
        have ht := htail r' hr'
        have hidx : values.val.length + (r' + 1) = v1.val.length + r' := by omega
        rw [hidx, ht, hxs_eq]
        have hg : ∀ k, (xs1 ++ xs2)[4 + k]! = xs2[k]! := fun k => by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
            show 4 + k - xs1.length = k by omega, ← List.getElem!_eq_getElem?_getD]
        have h4 : 4 * (r' + 1) = 4 + 4 * r' := by omega
        simp only [h4, show 4 + 4 * r' + 1 = 4 + (4 * r' + 1) by omega,
          show 4 + 4 * r' + 2 = 4 + (4 * r' + 2) by omega,
          show 4 + 4 * r' + 3 = 4 + (4 * r' + 3) by omega, hg]
    · erw [hq_eval]; simp only [hpush, result_program_ok]
      rw [heq, show (stream H false seed (4 * (m + 1)) s).trace =
          (stream H false seed 4 s).trace ++ (stream H false seed (4 * m) (stream H false seed 4 s).cursor).trace by
          rw [hmul]; exact htr,
        show (stream H false seed (4 * (m + 1)) s).cursor =
          (stream H false seed (4 * m) (stream H false seed 4 s).cursor).cursor by
          rw [hmul]; exact hcur]
      simp [reads, List.append_assoc]

/-! ## 3. `paddingValues` exact values -/

private theorem usize_wrap_add_val_v (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 100000) :
    (Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b (by omega)

theorem paddingValues_eval_vals {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize) (dep : Usize) :
    ∀ n (s : Cursor), CursorValid s →
    ∀ (values : alloc.vec.Vec aspis_core.field.QM31) (row : Usize),
      row.val + n = 1024 → values.val.length = row.val →
      (∀ q ∈ values.val, CanonQM31 q) →
      (∀ r < row.val, active.val[r]! = true → values.val[r]! = aspis_core.field.QM31.ZERO) →
    ∀ (xs : List Nat),
      (stream H false seed (4 * countInactiveFrom active dep n row.val) s).value = some xs →
    ∀ (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)),
      let st := stream H false seed (4 * countInactiveFrom active dep n row.val) s
      ∃ v', v'.val.length = 1024 ∧
        (∀ q ∈ v'.val, CanonQM31 q) ∧
        (∀ r < 1024, active.val[r]! = true → v'.val[r]! = aspis_core.field.QM31.ZERO) ∧
        (∀ r < row.val, v'.val[r]! = values.val[r]!) ∧
        (∀ r, row.val ≤ r → r < 1024 → active.val[r]! = false → r ≠ dep.val →
          let k := countInactiveFrom active dep (r - row.val) row.val
          v'.val[r]! = qm31Of4 xs[4 * k]! xs[4 * k + 1]! xs[4 * k + 2]! xs[4 * k + 3]!) ∧
        eval H (paddingValuesProgram active dep n (maskExpanderOf H seed s) values row next) =
          let p := eval H (next (.Ok v', maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro s _ values row hrow hlen hcan hactz xs hxs next
    simp only [countInactiveFrom, List.range'_zero, List.countP_nil, Nat.mul_zero, stream, Option.some.injEq] at hxs
    subst hxs
    have hr1024 : row.val = 1024 := by omega
    exact ⟨values, by omega, hcan, by simpa [hr1024] using hactz, fun _ _ => rfl,
      fun r hr1 hr2 => by omega,
      by simp [paddingValuesProgram, countInactiveFrom, stream, reads]⟩
  | succ m ih =>
    intro s hv values row hrow hlen hcan hactz xs hxs next
    have h1024a : (1024#usize).val = 1024 := rfl
    have hlen_a : active.val.length = 1024 := by rw [active.property, h1024a]
    have hget_a : Aeneas.Std.Array.index_usize active row = ok (active.val[row.val]'(by omega)) := by
      unfold Aeneas.Std.Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have hget_bang : active.val[row.val]! = active.val[row.val]'(by omega) := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : row.val < active.val.length)]
    have hrow1 := usize_wrap_add_val_v platform row 1#usize (by simp; omega)
    have hcif_succ : countInactiveFrom active dep (m + 1) row.val =
        (if !active.val[row.val]! && decide (row.val ≠ dep.val) then 1 else 0) +
          countInactiveFrom active dep m (row.val + 1) := by
      simp [countInactiveFrom, List.range'_succ, List.countP_cons]; omega
    dsimp only [paddingValuesProgram]
    rw [hget_a, result_program_ok]
    by_cases hskip : (active.val[row.val]'(by omega)) = true ∨ row.val = dep.val
    · have hcnt : countInactiveFrom active dep (m + 1) row.val =
          countInactiveFrom active dep m (row.val + 1) := by
        rw [hcif_succ, hget_bang]
        rcases hskip with hact | heq
        · simp [hact]
        · simp [heq]
      rw [hcnt] at hxs ⊢
      have hstep_zero : eval H (if (active.val[row.val]'(by omega)) = true then
          resultProgram (alloc.vec.Vec.push values aspis_core.field.QM31.ZERO) fun appended =>
            paddingValuesProgram active dep m (maskExpanderOf H seed s) appended (Usize.wrapping_add row 1#usize) next
        else if (row != dep) = true then
          maskQM31Program (maskExpanderOf H seed s) fun r1 =>
            match r1.1 with
            | .Err e => next (.Err e, r1.2)
            | .Ok q =>
              resultProgram (alloc.vec.Vec.push values q) fun appended =>
                paddingValuesProgram active dep m r1.2 appended (Usize.wrapping_add row 1#usize) next
        else
          resultProgram (alloc.vec.Vec.push values aspis_core.field.QM31.ZERO) fun appended =>
            paddingValuesProgram active dep m (maskExpanderOf H seed s) appended (Usize.wrapping_add row 1#usize) next) =
        eval H (resultProgram (alloc.vec.Vec.push values aspis_core.field.QM31.ZERO) fun appended =>
          paddingValuesProgram active dep m (maskExpanderOf H seed s) appended (Usize.wrapping_add row 1#usize) next) := by
        rcases hskip with hact | heq
        · simp [hact]
        · have heq_u : row = dep := UScalar.eq_of_val_eq heq
          have hne_f : (row != dep) = false := by subst heq_u; simp
          by_cases ha : (active.val[row.val]'(by omega)) = true <;> simp [ha, hne_f]
      obtain ⟨v1, hpush, hv1_val⟩ := vec_push_ok_val platform values aspis_core.field.QM31.ZERO (by omega)
      have hlen1 : v1.val.length = (Usize.wrapping_add row 1#usize).val := by
        rw [hv1_val, hrow1]; simp [hlen]
      have hcan1 : ∀ q ∈ v1.val, CanonQM31 q := by
        intro q hq; rw [hv1_val, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact hcan q hq
        · exact qm31_zero_canon
      have hactz1 : ∀ r < (Usize.wrapping_add row 1#usize).val,
          active.val[r]! = true → v1.val[r]! = aspis_core.field.QM31.ZERO := by
        intro r hr hact; rw [hrow1] at hr; simp only [show (1#usize).val = 1 from rfl] at hr
        rw [hv1_val]
        by_cases hlt : r < row.val
        · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getElem!_eq_getElem?_getD]
          exact hactz r hlt hact
        · have heq : r = row.val := by omega
          subst heq
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega : values.val.length ≤ row.val),
            hlen]
      have hrec := ih s hv v1 (Usize.wrapping_add row 1#usize)
        (by rw [hrow1]; simp; omega) hlen1 hcan1 hactz1 xs (by rw [hrow1]; simpa using hxs) next
      rw [hrow1] at hrec; simp only [show (1#usize).val = 1 from rfl] at hrec
      obtain ⟨v', hv'_len, hcv', hactz', hpre', hvals', heq'⟩ := hrec
      refine ⟨v', hv'_len, hcv', hactz', ?_, ?_, ?_⟩
      · intro r hr
        rw [hpre' r (by omega), hv1_val, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      · intro r hr1 hr2 hactr hner
        have hne_row : r ≠ row.val := by
          intro heq; subst heq
          rcases hskip with ha | hd
          · rw [← hget_bang, hactr] at ha; cases ha
          · exact hner hd
        have hcnt_r : countInactiveFrom active dep (r - row.val) row.val =
            countInactiveFrom active dep (r - (row.val + 1)) (row.val + 1) := by
          have hsub : r - row.val = (r - (row.val + 1)) + 1 := by omega
          rw [hsub]
          have hc2 : countInactiveFrom active dep ((r - (row.val + 1)) + 1) row.val =
              (if !active.val[row.val]! && decide (row.val ≠ dep.val) then 1 else 0) +
                countInactiveFrom active dep (r - (row.val + 1)) (row.val + 1) := by
            simp [countInactiveFrom, List.range'_succ, List.countP_cons]; omega
          rw [hc2, hget_bang]
          rcases hskip with hact | heq
          · simp [hact]
          · simp [heq]
        rw [hcnt_r]
        exact hvals' r (by omega) hr2 hactr hner
      · erw [hstep_zero, hpush, result_program_ok]; exact heq'
    · push_neg at hskip
      obtain ⟨hact_f0, hne_dep⟩ := hskip
      have hact_f : (active.val[row.val]'(by omega)) = false := Bool.eq_false_iff.mpr hact_f0
      have hne_u : (row != dep) = true := by
        unfold bne
        have hb : (row == dep) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; exact hne_dep (congrArg UScalar.val heq)
        simp [hb]
      simp only [hact_f, Bool.false_eq_true, ↓reduceIte, hne_u]
      have hcnt : countInactiveFrom active dep (m + 1) row.val =
          1 + countInactiveFrom active dep m (row.val + 1) := by
        rw [hcif_succ, hget_bang, hact_f]; simp [hne_dep]
      have hmul : 4 * countInactiveFrom active dep (m + 1) row.val =
          4 + 4 * countInactiveFrom active dep m (row.val + 1) := by omega
      rw [hmul] at hxs
      obtain ⟨xs1, xs2, h1, h2, hxs_eq, hlen1, _, htr, hcur⟩ :=
        stream_add_some H false seed 4 (4 * countInactiveFrom active dep m (row.val + 1)) s xs hxs
      have hmq := @maskQM31_eval_vals A platform H seed s hv xs1 h1 (fun r1 =>
        match r1.1 with
        | .Err e => next (.Err e, r1.2)
        | .Ok q =>
          resultProgram (alloc.vec.Vec.push values q) fun appended =>
            paddingValuesProgram active dep m r1.2 appended (Usize.wrapping_add row 1#usize) next)
      obtain ⟨hq_can, hq_eval⟩ := hmq
      set q := qm31Of4 xs1[0]! xs1[1]! xs1[2]! xs1[3]!
      obtain ⟨v1, hpush, hv1_val⟩ := vec_push_ok_val platform values q (by omega)
      have hlen1v : v1.val.length = (Usize.wrapping_add row 1#usize).val := by
        rw [hv1_val, hrow1]; simp [hlen]
      have hcan1 : ∀ x ∈ v1.val, CanonQM31 x := by
        intro x hx; rw [hv1_val, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hcan x hx
        · exact hq_can
      have hact_row_f : active.val[row.val]! = false := by rw [hget_bang]; exact hact_f
      have hactz1 : ∀ r < (Usize.wrapping_add row 1#usize).val,
          active.val[r]! = true → v1.val[r]! = aspis_core.field.QM31.ZERO := by
        intro r hr hact; rw [hrow1] at hr; simp only [show (1#usize).val = 1 from rfl] at hr
        by_cases hlt : r < row.val
        · rw [hv1_val, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getElem!_eq_getElem?_getD]
          exact hactz r hlt hact
        · have heq : r = row.val := by omega
          subst heq; rw [hact_row_f] at hact; cases hact
      have hv_next := cursorValid_stream H false seed 4 s hv
      have hrec := ih _ hv_next v1 (Usize.wrapping_add row 1#usize)
        (by rw [hrow1]; simp; omega) hlen1v hcan1 hactz1 xs2 (by rw [hrow1]; simpa using h2) next
      rw [hrow1] at hrec; simp only [show (1#usize).val = 1 from rfl] at hrec
      obtain ⟨v', hv'_len, hcv', hactz', hpre', hvals', heq'⟩ := hrec
      refine ⟨v', hv'_len, hcv', hactz', ?_, ?_, ?_⟩
      · intro r hr
        rw [hpre' r (by omega), hv1_val, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      · intro r hr1 hr2 hactr hner
        by_cases hreq : r = row.val
        · subst hreq
          have hcnt0 : countInactiveFrom active dep (row.val - row.val) row.val = 0 := by
            simp [countInactiveFrom]
          rw [hcnt0, hpre' row.val (by omega), hv1_val]
          simp only [Nat.mul_zero, Nat.zero_add, List.getElem!_eq_getElem?_getD,
            List.getElem?_append_right (by omega : values.val.length ≤ row.val),
            hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hxs_eq]
          have hg : ∀ k < 4, (xs1 ++ xs2)[k]?.getD default = xs1[k]! := fun k hk => by
            rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
          rw [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega)]
        · have hcnt_r : countInactiveFrom active dep (r - row.val) row.val =
              1 + countInactiveFrom active dep (r - (row.val + 1)) (row.val + 1) := by
            have hsub : r - row.val = (r - (row.val + 1)) + 1 := by omega
            rw [hsub]
            have hc2 : countInactiveFrom active dep ((r - (row.val + 1)) + 1) row.val =
                (if !active.val[row.val]! && decide (row.val ≠ dep.val) then 1 else 0) +
                  countInactiveFrom active dep (r - (row.val + 1)) (row.val + 1) := by
              simp [countInactiveFrom, List.range'_succ, List.countP_cons]; omega
            rw [hc2, hget_bang, hact_f]; simp [hne_dep]
          rw [hcnt_r, hvals' r (by omega) hr2 hactr hner, hxs_eq]
          set k := countInactiveFrom active dep (r - (row.val + 1)) (row.val + 1)
          have hg : ∀ j, (xs1 ++ xs2)[4 + j]! = xs2[j]! := fun j => by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show 4 + j - xs1.length = j by omega, ← List.getElem!_eq_getElem?_getD]
          simp only [show 4 * (1 + k) = 4 + 4 * k by omega,
            show 4 + 4 * k + 1 = 4 + (4 * k + 1) by omega,
            show 4 + 4 * k + 2 = 4 + (4 * k + 2) by omega,
            show 4 + 4 * k + 3 = 4 + (4 * k + 3) by omega, hg]
      · erw [hq_eval]; simp only [hpush, result_program_ok]
        rw [heq',
          show (stream H false seed (4 * countInactiveFrom active dep (m + 1) row.val) s).trace =
            (stream H false seed 4 s).trace ++
            (stream H false seed (4 * countInactiveFrom active dep m (row.val + 1))
              (stream H false seed 4 s).cursor).trace by rw [hmul]; exact htr,
          show (stream H false seed (4 * countInactiveFrom active dep (m + 1) row.val) s).cursor =
            (stream H false seed (4 * countInactiveFrom active dep m (row.val + 1))
              (stream H false seed 4 s).cursor).cursor by rw [hmul]; exact hcur]
        simp [reads, List.append_assoc]

/-! ## 4. `balanceM31Table_preserves_ne` and Stage 2 component value lemmas -/

theorem balanceM31Table_preserves_ne (_platform : I1.PlatformWord64)
    (values balanced : Slice aspis_core.field.M31) (hvlen : values.val.length = 1024)
    (dep : Usize) (hdep : dep.val < 1024)
    (active : Array Bool 1024#usize) (hinact : active.val[dep.val]! = false)
    (hbal : balanceM31Table values dep active = ok (.Ok (), balanced)) :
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
  unfold balanceM31Table at hbal
  simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hget_a, bind_ok] at hbal
  rcases ledger_result_cases (tableSum aspis_core.field.M31.add values active dep 1024 aspis_core.field.M31.ZERO 0#usize) with
    ⟨sum, hsum⟩ | ⟨e, hsum⟩ | hsum
  · rw [hsum] at hbal; simp only [bind_ok] at hbal
    rcases ledger_result_cases (aspis_core.field.M31.sub aspis_core.field.M31.ZERO sum) with
      ⟨repl, hrepl⟩ | ⟨e, hrepl⟩ | hrepl
    · rw [hrepl] at hbal; simp only [bind_ok] at hbal
      obtain ⟨u, hu, hu_val⟩ := I2.spec_to_ok29 (Slice.update_spec values dep repl (by
        change dep.val < values.val.length; rw [hvlen]; exact hdep))
      rw [hu] at hbal; simp only [bind_ok] at hbal
      have hbu := ok.injEq.mp hbal; cases hbu
      intro r hr hne
      rw [hu_val, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne),
        ← List.getElem!_eq_getElem?_getD]
    · rw [hrepl] at hbal; simp at hbal
    · rw [hrepl] at hbal; simp at hbal
  · rw [hsum] at hbal; simp at hbal
  · rw [hsum] at hbal; simp at hbal

private theorem listN_heq_v2 {α : Type} :
    ∀ {n1 n2 : Nat} (v1 : Data.ListN.ListN α n1) (v2 : Data.ListN.ListN α n2),
      v1.toList = v2.toList → n1 = n2 ∧ HEq v1 v2
  | _, _, .nil, .nil, _ => ⟨rfl, HEq.rfl⟩
  | _, _, .cons a v1', .cons b v2', h => by
      simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      obtain ⟨hn, hv⟩ := listN_heq_v2 v1' v2' h'
      subst hn; cases eq_of_heq hv; exact ⟨rfl, HEq.rfl⟩

private theorem vec_giveBack_deref_v {α : Type} (v : alloc.vec.Vec α) (s : Slice α) :
    alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut v).2 s) = s := by
  have hval : (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut v).2 s)).val = s.val := by
    cases v; simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val]
  generalize h1 : alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut v).2 s) = s1 at hval ⊢
  cases s1 with
  | mk _ l1 _ =>
    cases s with
    | mk _ l2 _ =>
      obtain ⟨hl, hv⟩ := listN_heq_v2 l1 l2 hval
      subst hl; cases eq_of_heq hv; rfl

theorem sampleColumn_eval_vals {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (s : Cursor) (hv : CursorValid s)
    (xs : List Nat) (hxs : (stream H false seed 1024 s).value = some xs)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.M31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed 1024 s
    ∃ col : alloc.vec.Vec aspis_core.field.M31,
      col.val.length = 1024 ∧
      (∀ x ∈ col.val, CanonM31 x) ∧
      prover.inactive_sum_m31 (alloc.vec.Vec.deref col)
        aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO ∧
      (∀ r < 1024, r ≠ 0 → col.val[r]! = m31Of xs[r]!) ∧
      eval H (sampleColumnProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Ok col, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2) := by
  dsimp only [sampleColumnProgram]
  obtain ⟨v', hv'_val, hcv', heq⟩ := @fillValues_rejectMask_eval_vals A platform H seed 1024 s hv
    (alloc.vec.Vec.with_capacity aspis_core.field.M31 1024#usize)
    (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity])
    xs hxs
    (fun triple =>
      match triple.1 with
      | .Err e => next (.Err e, triple.2.1)
      | .Ok _ =>
        let (slice, giveBack) := alloc.vec.Vec.deref_mut triple.2.2
        resultProgram (Material.balanceM31Table slice 0#usize active) fun bres =>
          match bres.1 with
          | .Ok _ => next (.Ok (giveBack bres.2), triple.2.1)
          | .Err e => next (.Err e, triple.2.1))
  have hxs_len := stream_value_length H false seed 1024 s xs hxs
  have hv'_list : v'.val = xs.map m31Of := by simpa [alloc.vec.Vec.with_capacity] using hv'_val
  have hdm : (alloc.vec.Vec.deref_mut v').1.val.length = 1024 := by
    have : (alloc.vec.Vec.deref_mut v').1.val = v'.val := by cases v'; rfl
    rw [this, hv'_list, List.length_map, hxs_len]
  have hdmc : ∀ x ∈ (alloc.vec.Vec.deref_mut v').1.val, CanonM31 x := by cases v'; exact hcv'
  obtain ⟨bal, hbal, hbal_len, hbal_can, hbal_zero⟩ :=
    balanceM31Table_inactive_sum_zero platform (alloc.vec.Vec.deref_mut v').1 hdm hdmc
      0#usize (by decide) active aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hmatch (by simpa using hact0)
  have hpres := balanceM31Table_preserves_ne platform (alloc.vec.Vec.deref_mut v').1 bal hdm
    0#usize (by decide) active (by simpa using hact0) hbal
  refine ⟨(alloc.vec.Vec.deref_mut v').2 bal, by cases v'; exact hbal_len,
    by cases v'; exact hbal_can, by rw [vec_giveBack_deref_v]; exact hbal_zero, ?_, ?_⟩
  · intro r hr hne
    have h1 : ((alloc.vec.Vec.deref_mut v').2 bal).val[r]! = bal.val[r]! := by
      cases v'; rfl
    have h2 : (alloc.vec.Vec.deref_mut v').1.val[r]! = v'.val[r]! := by
      cases v'; rfl
    rw [h1, hpres r hr (by simpa using hne), h2, hv'_list]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : r < xs.length)]
  · simp only [show (0#usize).val = 0 from rfl] at heq
    erw [heq]; simp only [hbal, result_program_ok]

theorem sampleG_eval_vals {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (s : Cursor) (hv : CursorValid s)
    (xs : List Nat) (hxs : (stream H false seed (4 * 1024) s).value = some xs)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed (4 * 1024) s
    ∃ g : alloc.vec.Vec aspis_core.field.QM31,
      g.val.length = 1024 ∧
      (∀ q ∈ g.val, CanonQM31 q) ∧
      prover.inactive_sum_k (alloc.vec.Vec.deref g)
        aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO ∧
      (∀ r < 1024, r ≠ 0 → g.val[r]! = qm31Of4 xs[4 * r]! xs[4 * r + 1]! xs[4 * r + 2]! xs[4 * r + 3]!) ∧
      eval H (sampleGProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Ok g, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2) := by
  dsimp only [sampleGProgram]
  obtain ⟨v', hlv', hcv', _, hvals', heq⟩ := @fillValues_maskQM31_eval_vals A platform H seed 1024 s hv
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize)
    (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity])
    xs hxs
    (fun triple =>
      match triple.1 with
      | .Err e => next (.Err e, triple.2.1)
      | .Ok _ =>
        let (slice, giveBack) := alloc.vec.Vec.deref_mut triple.2.2
        resultProgram (Material.balanceTable slice 0#usize active) fun bres =>
          match bres.1 with
          | .Ok _ => next (.Ok (giveBack bres.2), triple.2.1)
          | .Err e => next (.Err e, triple.2.1))
  have hwc0 : (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize).val.length = 0 := by
    simp [alloc.vec.Vec.with_capacity]
  simp only [hwc0, Nat.zero_add] at hlv' hvals'
  have hdm : (alloc.vec.Vec.deref_mut v').1.val.length = 1024 := by cases v'; exact hlv'
  have hdmc : ∀ q ∈ (alloc.vec.Vec.deref_mut v').1.val, CanonQM31 q := by cases v'; exact hcv'
  obtain ⟨bal, hbal, hbal_len, hbal_can, hbal_zero⟩ :=
    balanceTable_inactive_sum_zero platform (alloc.vec.Vec.deref_mut v').1 hdm hdmc
      0#usize (by decide) active aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hmatch (by simpa using hact0)
  have hpres := balanceTable_preserves_ne platform (alloc.vec.Vec.deref_mut v').1 bal hdm
    0#usize (by decide) active (by simpa using hact0) hbal
  refine ⟨(alloc.vec.Vec.deref_mut v').2 bal, by cases v'; exact hbal_len,
    by cases v'; exact hbal_can, by rw [vec_giveBack_deref_v]; exact hbal_zero, ?_, ?_⟩
  · intro r hr hne
    have h1 : ((alloc.vec.Vec.deref_mut v').2 bal).val[r]! = bal.val[r]! := by cases v'; rfl
    have h2 : (alloc.vec.Vec.deref_mut v').1.val[r]! = v'.val[r]! := by cases v'; rfl
    rw [h1, hpres r hr (by simpa using hne), h2]
    exact hvals' r hr
  · simp only [show (0#usize).val = 0 from rfl] at heq
    erw [heq]; simp only [hbal, result_program_ok]

theorem samplePadding_eval_vals {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (s : Cursor) (hv : CursorValid s)
    (xs : List Nat) (hxs : (stream H false seed (4 * countInactiveFrom active 0#usize 1024 0) s).value = some xs)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed (4 * countInactiveFrom active 0#usize 1024 0) s
    ∃ pad : alloc.vec.Vec aspis_core.field.QM31,
      pad.val.length = 1024 ∧
      (∀ q ∈ pad.val, CanonQM31 q) ∧
      prover.inactive_sum_k (alloc.vec.Vec.deref pad)
        aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO ∧
      (∀ r < 1024, active.val[r]! = true → pad.val[r]! = aspis_core.field.QM31.ZERO) ∧
      (∀ r < 1024, r ≠ 0 → active.val[r]! = false →
        let k := countInactiveFrom active 0#usize r 0
        pad.val[r]! = qm31Of4 xs[4 * k]! xs[4 * k + 1]! xs[4 * k + 2]! xs[4 * k + 3]!) ∧
      eval H (samplePaddingProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Ok pad, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2) := by
  dsimp only [samplePaddingProgram]
  obtain ⟨v', hlv', hcv', hactz', _, hvals', heq⟩ := @paddingValues_eval_vals A platform H seed active 0#usize 1024 s hv
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) 0#usize
    (Nat.zero_add 1024)
    (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity])
    (by intro r hr; simp at hr)
    xs (by simpa using hxs)
    (fun pair =>
      match pair.1 with
      | .Err e => next (.Err e, pair.2)
      | .Ok vec =>
        let (slice, giveBack) := alloc.vec.Vec.deref_mut vec
        resultProgram (Material.balanceTable slice 0#usize active) fun bres =>
          match bres.1 with
          | .Ok _ => next (.Ok (giveBack bres.2), pair.2)
          | .Err e => next (.Err e, pair.2))
  have hdm : (alloc.vec.Vec.deref_mut v').1.val.length = 1024 := by cases v'; exact hlv'
  have hdmc : ∀ q ∈ (alloc.vec.Vec.deref_mut v').1.val, CanonQM31 q := by cases v'; exact hcv'
  obtain ⟨bal, hbal, hbal_len, hbal_can, hbal_zero⟩ :=
    balanceTable_inactive_sum_zero platform (alloc.vec.Vec.deref_mut v').1 hdm hdmc
      0#usize (by decide) active aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hmatch (by simpa using hact0)
  have hpres := balanceTable_preserves_ne platform (alloc.vec.Vec.deref_mut v').1 bal hdm
    0#usize (by decide) active (by simpa using hact0) hbal
  refine ⟨(alloc.vec.Vec.deref_mut v').2 bal, by cases v'; exact hbal_len,
    by cases v'; exact hbal_can, by rw [vec_giveBack_deref_v]; exact hbal_zero, ?_, ?_, ?_⟩
  · intro r hr hact
    have hne : r ≠ 0 := by intro h; subst h; rw [hact0] at hact; cases hact
    have h1 : ((alloc.vec.Vec.deref_mut v').2 bal).val[r]! = bal.val[r]! := by cases v'; rfl
    have h2 : (alloc.vec.Vec.deref_mut v').1.val[r]! = v'.val[r]! := by cases v'; rfl
    rw [h1, hpres r hr (by simpa using hne), h2]
    exact hactz' r hr hact
  · intro r hr hne hact
    have h1 : ((alloc.vec.Vec.deref_mut v').2 bal).val[r]! = bal.val[r]! := by cases v'; rfl
    have h2 : (alloc.vec.Vec.deref_mut v').1.val[r]! = v'.val[r]! := by cases v'; rfl
    rw [h1, hpres r hr (by simpa using hne), h2]
    have hv := hvals' r (by simp) hr hact (by simpa using hne)
    simpa [show (0#usize).val = 0 from rfl] using hv
  · simp only [show (0#usize).val = 0 from rfl] at heq
    erw [heq]; simp only [hbal, result_program_ok]

/-! ## 5. `sampleColumns` (10 mask-only columns) exact values -/

private def colTailProgV {A : Type}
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
      (fun col exp' k' => colTailProgV active m (col :: acc) (by simp; omega) exp' k') k

private theorem sampleThen_congr_v {A α β : Type}
    (step : ((core.result.Result α StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) → Program Bytes State (Result A))
    {f g : α → SeedExpander Hash →
      ((core.result.Result β StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A)) → Program Bytes State (Result A)}
    (h : ∀ a e k, f a e k = g a e k) (k : _) :
    sampleThenProgram step f k = sampleThenProgram step g k := by
  unfold sampleThenProgram
  congr 1; funext pair; cases pair.1 <;> [exact h _ _ _; rfl]

private theorem colTailProgV_eval_vals {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (next : (core.result.Result (Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
        StateOnlyMaskBuildError) × SeedExpander Hash → Program Bytes State (Result A)) :
    ∀ m (acc : List (alloc.vec.Vec aspis_core.field.M31)) (hlen : acc.length + m = 10)
      (hacc : ∀ c ∈ acc, c.val.length = 1024 ∧ (∀ x ∈ c.val, CanonM31 x) ∧
        prover.inactive_sum_m31 (alloc.vec.Vec.deref c)
          aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO)
      (s : Cursor) (hv : CursorValid s)
      (xs : List Nat) (hxs : (stream H false seed (m * 1024) s).value = some xs),
      let st := stream H false seed (m * 1024) s
      ∃ cols : Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize,
        (∀ i < 10, (cols.val[i]!).val.length = 1024 ∧ (∀ x ∈ (cols.val[i]!).val, CanonM31 x) ∧
          prover.inactive_sum_m31 (alloc.vec.Vec.deref (cols.val[i]!))
            aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO) ∧
        (∀ i < acc.length, cols.val[i]! = acc.reverse[i]!) ∧
        (∀ j < m, ∀ r < 1024, r ≠ 0 →
          (cols.val[acc.length + j]!).val[r]! = m31Of xs[1024 * j + r]!) ∧
        eval H (colTailProgV active m acc hlen (maskExpanderOf H seed s) next) =
          let p := eval H (next (.Ok cols, maskExpanderOf H seed st.cursor))
          (reads H st.trace ++ p.1, p.2) := by
  intro m
  induction m with
  | zero =>
    intro acc hlen hacc s _ xs hxs
    simp only [Nat.zero_mul, stream, Option.some.injEq] at hxs
    subst hxs
    refine ⟨Aeneas.Std.Array.make 10#usize acc.reverse (by rw [List.length_reverse]; exact hlen),
      ?_, fun i hi => by simp [Aeneas.Std.Array.make], fun j hj => by omega,
      by simp [colTailProgV, stream, reads]⟩
    intro i hi
    have hval_mk : (Aeneas.Std.Array.make 10#usize acc.reverse (by rw [List.length_reverse]; exact hlen)).val = acc.reverse := by
      simp [Aeneas.Std.Array.make]
    rw [hval_mk]
    have hlt : i < acc.reverse.length := by rw [List.length_reverse]; omega
    rw [getElem!_pos acc.reverse i hlt]
    exact hacc _ (List.mem_reverse.mp (List.getElem_mem hlt))
  | succ k ih =>
    intro acc hlen hacc s hv xs hxs
    have hmul : (k + 1) * 1024 = 1024 + k * 1024 := by omega
    rw [hmul] at hxs
    obtain ⟨xs1, xs2, h1, h2, hxs_eq, hlen1, _, htr, hcur⟩ :=
      stream_add_some H false seed 1024 (k * 1024) s xs hxs
    dsimp only [colTailProgV, sampleThenProgram]
    obtain ⟨col, hcol_len, hcol_can, hcol_zero, hcol_vals, hcol_eval⟩ :=
      @sampleColumn_eval_vals A platform H seed active hact0 hmatch s hv xs1 h1 _
    have hacc' : ∀ c ∈ col :: acc, c.val.length = 1024 ∧ (∀ x ∈ c.val, CanonM31 x) ∧
        prover.inactive_sum_m31 (alloc.vec.Vec.deref c)
          aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hm
      · exact ⟨hcol_len, hcol_can, hcol_zero⟩
      · exact hacc c hm
    have hv_next := cursorValid_stream H false seed 1024 s hv
    obtain ⟨cols, hcols_ok, hcols_pre, hcols_tail, hrec_eval⟩ :=
      ih (col :: acc) (by simp; omega) hacc' _ hv_next xs2 h2
    refine ⟨cols, hcols_ok, ?_, ?_, ?_⟩
    · intro i hi
      have hp := hcols_pre i (by simp; omega)
      rw [hp, List.reverse_cons, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by simp; omega), ← List.getElem!_eq_getElem?_getD]
    · intro j hj r hr hne
      cases j with
      | zero =>
        have hp := hcols_pre acc.length (by simp)
        rw [Nat.add_zero, hp, List.reverse_cons]
        have hcol_eq : (acc.reverse ++ [col])[acc.length]! = col := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp),
            List.length_reverse, Nat.sub_self]
          rfl
        rw [hcol_eq, hcol_vals r hr hne, hxs_eq]
        simp only [Nat.mul_zero, Nat.zero_add, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left (by omega : r < xs1.length)]
      | succ j' =>
        have ht := hcols_tail j' (by omega) r hr hne
        have hidx : acc.length + (j' + 1) = (col :: acc).length + j' := by simp; omega
        rw [hidx, ht, hxs_eq]
        have hg : (xs1 ++ xs2)[1024 * (j' + 1) + r]! = xs2[1024 * j' + r]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
            show 1024 * (j' + 1) + r - xs1.length = 1024 * j' + r by omega,
            ← List.getElem!_eq_getElem?_getD]
        rw [hg]
    · rw [hcol_eval, hrec_eval,
        show (stream H false seed ((k + 1) * 1024) s).trace =
          (stream H false seed 1024 s).trace ++
          (stream H false seed (k * 1024) (stream H false seed 1024 s).cursor).trace by
          rw [hmul]; exact htr,
        show (stream H false seed ((k + 1) * 1024) s).cursor =
          (stream H false seed (k * 1024) (stream H false seed 1024 s).cursor).cursor by
          rw [hmul]; exact hcur]
      simp [reads, List.append_assoc]

theorem sampleColumns_eval_vals {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (active : Aeneas.Std.Array Bool 1024#usize)
    (hact0 : active.val[0]! = false)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (s : Cursor) (hv : CursorValid s)
    (xs : List Nat) (hxs : (stream H false seed (10 * 1024) s).value = some xs)
    (next : (core.result.Result (Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
        StateOnlyMaskBuildError) × SeedExpander Hash → Program Bytes State (Result A)) :
    let st := stream H false seed (10 * 1024) s
    ∃ cols : Aeneas.Std.Array (alloc.vec.Vec aspis_core.field.M31) 10#usize,
      (∀ i < 10, (cols.val[i]!).val.length = 1024) ∧
      (∀ i < 10, ∀ x ∈ (cols.val[i]!).val, CanonM31 x) ∧
      (∀ i < 10, prover.inactive_sum_m31 (alloc.vec.Vec.deref (cols.val[i]!))
        aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO) ∧
      (∀ i < 10, ∀ r < 1024, r ≠ 0 → (cols.val[i]!).val[r]! = m31Of xs[1024 * i + r]!) ∧
      eval H (sampleColumnsProgram (maskExpanderOf H seed s) active 0#usize next) =
        let p := eval H (next (.Ok cols, maskExpanderOf H seed st.cursor))
        (reads H st.trace ++ p.1, p.2) := by
  have heq_prog : sampleColumnsProgram (maskExpanderOf H seed s) active 0#usize next =
      colTailProgV active 10 [] (by simp) (maskExpanderOf H seed s) next := by
    unfold sampleColumnsProgram
    refine sampleThen_congr_v _ (fun v0 st1 k => ?_) next
    refine sampleThen_congr_v _ (fun v1 st2 k => ?_) k
    refine sampleThen_congr_v _ (fun v2 st3 k => ?_) k
    refine sampleThen_congr_v _ (fun v3 st4 k => ?_) k
    refine sampleThen_congr_v _ (fun v4 st5 k => ?_) k
    refine sampleThen_congr_v _ (fun v5 st6 k => ?_) k
    refine sampleThen_congr_v _ (fun v6 st7 k => ?_) k
    refine sampleThen_congr_v _ (fun v7 st8 k => ?_) k
    refine sampleThen_congr_v _ (fun v8 st9 k => ?_) k
    refine sampleThen_congr_v _ (fun v9 st10 k => ?_) k
    rfl
  rw [heq_prog]
  obtain ⟨cols, hok, _, hvals, heq⟩ :=
    colTailProgV_eval_vals platform H seed active hact0 hmatch next 10 [] (by simp) (by simp) s hv xs hxs
  exact ⟨cols, fun i hi => (hok i hi).1, fun i hi => (hok i hi).2.1, fun i hi => (hok i hi).2.2,
    fun i hi r hr hne => by simpa using hvals i hi r hr hne, heq⟩

/-! ## 6. Stage 2 full `ms` value theorem (`buildMaskMaterial_eval_stream_vals`) -/

/-- Exact value specification for `StateOnlyMaskMaterial` built from `ms` (length 21345). -/
structure MaskMaterialVals
    (active : Aeneas.Std.Array Bool 1024#usize)
    (mat : StateOnlyMaskMaterial) (ms : List Nat) : Prop where
  c1_val : ∀ j < 3773, mat.c1.val[j]! = m31Of ms[j]!
  mask_only_val : ∀ c < 10, ∀ r < 1024, r ≠ 0 →
    (mat.mask_only_c1.val[c]!).val[r]! = m31Of ms[3773 + 1024 * c + r]!
  g_val : ∀ r < 1024, r ≠ 0 →
    mat.g.val[r]! = qm31Of4 ms[14013 + 4 * r]! ms[14013 + 4 * r + 1]!
      ms[14013 + 4 * r + 2]! ms[14013 + 4 * r + 3]!
  h1_pad_val : ∀ r < 1024, r ≠ 0 → active.val[r]! = false →
    let k := countInactiveFrom active 0#usize r 0
    mat.h1_padding.val[r]! = qm31Of4 ms[18109 + 4 * k]! ms[18109 + 4 * k + 1]!
      ms[18109 + 4 * k + 2]! ms[18109 + 4 * k + 3]!

end PTOP.R2L.Glue
end
