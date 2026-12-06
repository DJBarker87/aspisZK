import I3CopyLinkStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev CopyLoopState := TwoQ × TwoQ × TwoQ × TwoQ × Usize
def copyLoopData (s : CopyLoopState) : CopyNativeState := (s.1,s.2.1,s.2.2.1,s.2.2.2.1)

theorem copy_fold_polynomial (platform : I1.PlatformWord64)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) (append : U64) (variant : CopyVariant)
    (patterns : Array aspis_core.field.QM31 14#usize) (out : CopyNativeState)
    (cp : ∀ q ∈ patterns.val, CanonQM31 q)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (high low pattern : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, (pattern i).eval x=absQM31 patterns[i]!)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!) (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop selectors append variant patterns
      (Array.repeat 2#usize aspis_core.field.QM31.ZERO) (Array.repeat 2#usize aspis_core.field.QM31.ZERO)
      (Array.repeat 2#usize aspis_core.field.QM31.ZERO) (Array.repeat 2#usize aspis_core.field.QM31.ZERO) 0#usize=ok out) :
    CopyNativeCanonical out ∧ CopyNativeReads out (copyFoldPolynomial high low pattern append variant 136) x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop at success
  apply I1.loop_return_invariant
    (fun s : CopyLoopState => aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body selectors append variant patterns
      s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun s => s.2.2.2.2.val≤136 ∧ CopyNativeCanonical (copyLoopData s) ∧
      CopyNativeReads (copyLoopData s) (copyFoldPolynomial high low pattern append variant s.2.2.2.2.val) x)
    (fun data => CopyNativeCanonical data ∧ CopyNativeReads data (copyFoldPolynomial high low pattern append variant 136) x) ?_
    (Array.repeat 2#usize aspis_core.field.QM31.ZERO,Array.repeat 2#usize aspis_core.field.QM31.ZERO,
      Array.repeat 2#usize aspis_core.field.QM31.ZERO,Array.repeat 2#usize aspis_core.field.QM31.ZERO,0#usize) ?_ out success
  · rintro ⟨pv,pw,cv,cw,index⟩ ⟨hi,can,read⟩ flow hh
    dsimp only [copyLoopData] at hi can read
    by_cases hlt : index.val<136
    · cases flow with
      | done data =>
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body at hh
        have cond : index<aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1 := by
          change index.val<_
          simpa only [aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1,
            show (136#usize).val=136 from rfl] using hlt
        simp only [cond,↓reduceIte,lift,bind_ok] at hh
        obtain ⟨link,hlink,hh⟩ := I1.bind_returns _ _ _ hh
        obtain ⟨weight,hweight,hh⟩ := I1.bind_returns _ _ _ hh
        obtain ⟨pair,hpair,hh⟩ := I1.bind_returns _ _ _ hh
        cases pair
        obtain ⟨pair,hpair,hh⟩ := I1.bind_returns _ _ _ hh
        cases pair
        cases Result.ok_injective hh
      | cont state =>
        rcases state with ⟨pv1,pw1,cv1,cw1,next⟩
        obtain ⟨hn,ca,ea⟩ := copy_link_step platform selectors append variant patterns (pv,pw,cv,cw) (pv1,pw1,cv1,cw1)
          (copyFoldPolynomial high low pattern append variant index.val) index next hlt can cp ch cl high low pattern x read ep eh el hh
        dsimp only [copyLoopData]
        refine ⟨by omega,ca,?_⟩
        rw [hn,copyFoldPolynomial_succ]
        exact ea
    · unfold aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body at hh
      have cond : ¬index<aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1 := by
        change ¬index.val<_
        simpa only [aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1,
          show (136#usize).val=136 from rfl] using hlt
      simp only [cond,↓reduceIte] at hh
      cases Result.ok_injective hh
      exact ⟨can,by simpa only [show index.val=136 by omega] using read⟩
  · dsimp only [copyLoopData]
    have c0 := I1.array_repeat_preserves CanonQM31 2#usize _ qm31_zero_canon
    refine ⟨by simp,⟨c0,c0,c0,c0⟩,?_⟩
    rw [show (0#usize).val=0 from rfl,copyFoldPolynomial_zero]
    dsimp only [CopyNativeReads,zeroCopyPolyState]
    refine ⟨?_,?_,?_,?_⟩ <;> intro j <;> rw [Polynomial.eval_zero,zero_two_array_decode]

#print axioms copy_fold_polynomial
end I3
