import Apply37i
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem add_cell_masks_inv37 (cells : Slice aspis_statement.trace_v4.TraceCell) (masks : alloc.vec.Vec aspis_core.field.M31)
    (hm : ∀ x ∈ masks.val, CanonM31 x) (trace out : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (hinv : Inv37 trace) (h : add_cell_masks trace cells masks = ok out) : Inv37 out := by
  unfold add_cell_masks add_cell_masks_loop at h
  exact I1.loop_return_invariant (fun s => add_cell_masks_loop.body cells masks s.1 s.2)
    (fun s => Inv37 s.1) (fun t => Inv37 t)
    (by
      rintro ⟨t, i⟩ hs r hr
      dsimp only at hs hr
      unfold add_cell_masks_loop.body at hr
      by_cases hlt : i < Slice.len cells
      · simp only [hlt, ite_true] at hr
        obtain ⟨tc, htc, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨mk, hmk, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨t1, ht1, hr⟩ := I1.bind_returns _ _ _ hr
        have hmr := I2.vec_index_read _ _ _ hmk
        have hmc : CanonM31 mk := by
          rw [hmr.2, getElem!_pos masks.val _ hmr.1]; exact hm _ (List.getElem_mem _)
        have hs1 := add_cell_mask_inv37 t t1 tc mk hmc hs ht1
        simp only [lift, bind_ok] at hr
        cases Result.ok_injective hr
        exact hs1
      · simp only [hlt, ite_false] at hr
        cases Result.ok_injective hr
        exact hs)
    (trace, 0#usize) hinv out h

/-- The balance loop: on `Ok`, every column is balanced over the rows inactive in `active`. -/
theorem balance_cols_37 (platform : I1.PlatformWord64) (deps : Array (Option Usize) 16#usize) (active : Array Bool 1024#usize)
    (trace t' : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (r : core.result.Result Unit StateOnlyMaskBuildError)
    (hinv : Inv37 trace)
    (h : balance_trace_columns_loop trace deps active 0#usize = ok (r, t')) :
    r = core.result.Result.Ok () → ∀ c, c < 16 → BalM37 active (t'.c1[c]!).val := by
  unfold balance_trace_columns_loop at h
  have key := I1.loop_return_invariant
    (fun s => balance_trace_columns_loop.body deps active s.1 s.2)
    (fun s => Inv37 s.1 ∧ s.2.val ≤ 16 ∧ ∀ c, c < s.2.val → BalM37 active (s.1.c1[c]!).val)
    (fun p => p.1 = core.result.Result.Ok () → ∀ c, c < 16 → BalM37 active (p.2.c1[c]!).val)
    (by
      rintro ⟨t, col⟩ ⟨hi, hle, hbal⟩ q hq
      dsimp only at hi hle hbal hq
      unfold balance_trace_columns_loop.body at hq
      by_cases hlt : col < aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS
      · simp only [hlt, ite_true] at hq
        have hcol : col.val < 16 := by
          have := (UScalar.lt_equiv col aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS).mp hlt
          simpa [aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS] using this
        obtain ⟨⟨v, back⟩, hb, hq⟩ := I1.bind_returns _ _ _ hq
        obtain ⟨⟨s, dback⟩, hdm, hq⟩ := I1.bind_returns _ _ _ hq
        obtain ⟨o, ho, hq⟩ := I1.bind_returns _ _ _ hq
        obtain ⟨i, hii, hq⟩ := I1.bind_returns _ _ _ hq
        obtain ⟨⟨r1, s1⟩, hbl, hq⟩ := I1.bind_returns _ _ _ hq
        obtain ⟨cf, hcf, hq⟩ := I1.bind_returns _ _ _ hq
        obtain ⟨hv, hback, hbound⟩ := I2.array_index_mut24 _ _ _ _ hb
        have hdm' : (alloc.vec.Vec.deref_mut v) = (s, dback) := by simpa [lift] using hdm
        simp only [alloc.vec.Vec.deref_mut, Prod.mk.injEq] at hdm'
        obtain ⟨hs, hdback⟩ := hdm'
        have hvc := hi col.val hcol
        have hvv : v = t.c1[col.val]! := hv
        have hlen : s.val.length = 1024 := by rw [← hs, hvv]; exact hvc.1
        have hcan : ∀ x ∈ s.val, CanonM31 x := by rw [← hs, hvv]; exact hvc.2
        cases r1 with
        | Err e =>
          cases cf with
          | Continue u => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          | Break res =>
            obtain ⟨r2, hr2, hq⟩ := I1.bind_returns _ _ _ hq
            cases Result.ok_injective hq
            intro he
            cases res with
            | Ok x => exact nomatch x
            | Err er =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hr2
              subst hr2
              simp at he
        | Ok u =>
          have hbk := balance_m31_ok37 platform s s1 i active hlen hcan hbl
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          have e2 := Result.ok_injective hcf
          subst e2
          dsimp only at hq
          simp only [lift, bind_ok] at hq
          cases Result.ok_injective hq
          have hnew : (({ c1 := back (dback s1) } : aspis_statement.state_only_trace.StateOnlyTraceFoundation).c1[col.val]!).val = s1.val := by
            rw [hback]
            show ((t.c1.set col (dback s1))[col.val]!).val = _
            rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hbound⟩]
            rw [← hdback]; rfl
          have hw := I2.wrap_add_small platform col 1#usize (by simp; omega)
          have h1 : (1#usize).val = 1 := by simp
          refine ⟨?_, by rw [hw, h1]; omega, ?_⟩
          · intro j hj
            by_cases hjc : col.val = j
            · rw [← hjc, hnew]
              refine ⟨hbk.2.2.1, ?_⟩
              exact hbk.2.2.2.1
            · have : (({ c1 := back (dback s1) } : aspis_statement.state_only_trace.StateOnlyTraceFoundation).c1[j]!) = t.c1[j]! := by
                rw [hback]
                show ((t.c1.set col (dback s1))[j]!) = _
                rw [Array.getElem!_Nat_set_ne _ _ _ _ hjc]
              rw [this]; exact hi j hj
          · intro c hc
            rw [hw, h1] at hc
            by_cases hcc : col.val = c
            · rw [← hcc, hnew]; exact hbk.2.2
            · have : (({ c1 := back (dback s1) } : aspis_statement.state_only_trace.StateOnlyTraceFoundation).c1[c]!) = t.c1[c]! := by
                rw [hback]
                show ((t.c1.set col (dback s1))[c]!) = _
                rw [Array.getElem!_Nat_set_ne _ _ _ _ hcc]
              rw [this]; exact hbal c (by omega)
      · simp only [hlt, ite_false] at hq
        cases Result.ok_injective hq
        intro _ c hc
        have hge : 16 ≤ col.val := by
          have := (UScalar.le_equiv aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS col).mp (not_lt.mp hlt)
          simpa [aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS] using this
        exact hbal c (by omega))
    (trace, 0#usize) ⟨hinv, by simp, by simp⟩ (r, t') h
  exact key

end I3
