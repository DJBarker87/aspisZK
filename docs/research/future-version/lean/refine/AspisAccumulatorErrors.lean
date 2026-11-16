import AspisKDotRefine
import AspisEDotBoundaryRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe.fast_pairing

/-- Exhaustive representation of every emitted four-coordinate dot state. -/
theorem pairing_dot_state_cases (s : canonical.Dot) :
    ∃ a b c d : U64, s = dotState a b c d := by
  have hh : s.sums.val.length = 4 := s.sums.property
  obtain ⟨a,b,c,d,he⟩ := List.length_eq_four.mp hh
  refine ⟨a,b,c,d,?_⟩
  have hs : s.sums = Array.make 4#usize [a,b,c,d] := by
    apply Aeneas.Std.Array.ext
    simpa using he
  cases s
  simp_all [dotState]

/-- Pure wrapping arithmetic is total even outside the Rust-private canonical
domain. This is only a success claim; the field product theorem needs Canon. -/
theorem pairing_raw_total (x y : aspis_core.field.QM31) :
    ∃ a b c d : U64, canonical.Q.raw (qLimbs x) (qLimbs y) =
      Result.ok (Array.make 4#usize [a,b,c,d]) := by
  simp only [canonical.Q.raw,qLimbs,array_four_0,array_four_1,array_four_2,array_four_3,
    bind_ok,bind_lift,pairing_raw_PP_value,
    canonical.Q.raw.closure.Insts.CoreOpsFunctionFnTupleU64U64.call]
  exact ⟨_,_,_,_,rfl⟩

/-- Private push cannot return a program error on any emitted state or limbs.
Its arithmetic correctness separately requires canonicality and lazy bounds. -/
theorem pairing_dot_push_total (s : canonical.Dot) (x y : aspis_core.field.QM31) :
    ∃ t, canonical.Dot.push s (qLimbs x) (qLimbs y) = Result.ok t := by
  obtain ⟨a,b,c,d,rfl⟩ := pairing_dot_state_cases s
  obtain ⟨r,u,v,w,hr⟩ := pairing_raw_total x y
  refine ⟨dotState (U64.wrapping_add a (foldRaw r)) (U64.wrapping_add b (foldRaw u))
    (U64.wrapping_add c (foldRaw v)) (U64.wrapping_add d (foldRaw w)), ?_⟩
  simp only [canonical.Dot.push,hr,bind_ok,pairing_dot_loop_four]

/-- Canonical inputs alone do not bypass the public capacity check. Below
capacity they succeed on every emitted state (even a state with wrapped sums). -/
theorem pairing_kdot_push_success (s : KbyKDot) (x y : aspis_core.field.QM31)
    (hn : s.count.val < 4096) (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ t, KbyKDot.push s x y = Result.ok (core.result.Result.Ok (),t) := by
  obtain ⟨t,ht⟩ := pairing_dot_push_total s.dot x y
  refine ⟨⟨t,Usize.wrapping_add s.count 1#usize⟩,?_⟩
  cases s
  simp only [pairing_kdot_push_eq _ _ hn _ _ hx hy,ht,bind_ok]

/-- E has no additional rejection check: even malformed internal WideExact
coordinates cannot produce Err. Such coordinates are outside field refinement. -/
theorem pairing_edot_push_success (s : EbyKDot) (x : aspis_core.field.wide_exact.WideExact)
    (y : aspis_core.field.QM31) (hn : s.count.val < 4096) (hy : CanonQM31 y) :
    ∃ t, EbyKDot.push s x y = Result.ok (core.result.Result.Ok (),t) := by
  obtain ⟨t,ht⟩ := pairing_dot_push_total s.c0 x.c0 y
  obtain ⟨u,hu⟩ := pairing_dot_push_total s.c1 x.c1 y
  refine ⟨⟨t,u,Usize.wrapping_add s.count 1#usize⟩,?_⟩
  cases s
  simp only [pairing_edot_push_eq _ _ _ hn _ _ hy,ht,hu,bind_ok]

theorem pairing_kdot_rejects (s : KbyKDot) (x y : aspis_core.field.QM31)
    (h : 4096 ≤ s.count.val ∨ ¬ CanonQM31 x ∨ ¬ CanonQM31 y) :
    KbyKDot.push s x y = Result.ok (core.result.Result.Err (),s) := by
  classical
  by_cases hn : 4096 ≤ s.count.val
  · exact pairing_kdot_full s x y hn
  · rcases h with h | hx | hy
    · contradiction
    · simp [KbyKDot.push,MAX_TERMS,UScalar.le_equiv,hn,pairing_checked_q,hx,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
    · by_cases hx : CanonQM31 x
      · simp [KbyKDot.push,MAX_TERMS,UScalar.le_equiv,hn,pairing_checked_q,hx,hy,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame]
      · simp [KbyKDot.push,MAX_TERMS,UScalar.le_equiv,hn,pairing_checked_q,hx,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame]

theorem pairing_kdot_err_iff (s : KbyKDot) (x y : aspis_core.field.QM31) :
    KbyKDot.push s x y = Result.ok (core.result.Result.Err (),s) ↔
      4096 ≤ s.count.val ∨ ¬ CanonQM31 x ∨ ¬ CanonQM31 y := by
  classical
  constructor
  · intro he
    by_contra hn
    push Not at hn
    obtain ⟨t,ht⟩ := pairing_kdot_push_success s x y (by omega) hn.2.1 hn.2.2
    rw [he] at ht
    cases (congrArg Prod.fst (Result.ok_injective ht))
  · exact pairing_kdot_rejects s x y

theorem pairing_edot_rejects (s : EbyKDot) (x : aspis_core.field.wide_exact.WideExact)
    (y : aspis_core.field.QM31) (h : 4096 ≤ s.count.val ∨ ¬ CanonQM31 y) :
    EbyKDot.push s x y = Result.ok (core.result.Result.Err (),s) := by
  classical
  by_cases hn : 4096 ≤ s.count.val
  · exact pairing_edot_full s x y hn
  · have hy : ¬ CanonQM31 y := h.resolve_left hn
    simp [EbyKDot.push,MAX_TERMS,UScalar.le_equiv,hn,pairing_from_wide,pairing_checked_q,hy,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]

theorem pairing_edot_err_iff (s : EbyKDot) (x : aspis_core.field.wide_exact.WideExact)
    (y : aspis_core.field.QM31) :
    EbyKDot.push s x y = Result.ok (core.result.Result.Err (),s) ↔
      4096 ≤ s.count.val ∨ ¬ CanonQM31 y := by
  classical
  constructor
  · intro he
    by_contra hn
    push Not at hn
    obtain ⟨t,ht⟩ := pairing_edot_push_success s x y (by omega) hn.2
    rw [he] at ht
    cases (congrArg Prod.fst (Result.ok_injective ht))
  · exact pairing_edot_rejects s x y

#print axioms pairing_dot_state_cases
#print axioms pairing_raw_total
#print axioms pairing_dot_push_total
#print axioms pairing_kdot_push_success
#print axioms pairing_edot_push_success
#print axioms pairing_kdot_rejects
#print axioms pairing_kdot_err_iff
#print axioms pairing_edot_rejects
#print axioms pairing_edot_err_iff
end AspisRefine
