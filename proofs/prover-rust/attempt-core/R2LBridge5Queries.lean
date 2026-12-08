import R2LBridge5Endpoints
import R2LBridge5Domain
import R2LAttemptCGuard4Padding
import R2LAttemptCWeightRowsReadback

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- All 22 query fibre indices lie below `2^18 = 262144` (`WORD_LEN / 4`). -/
def QueriesInRange (queries : Array U32 22#usize) : Prop :=
  ∀ q : Nat, q < 22 → (queries.val[q]!).val < 262144

/-- The canonical fibre point returned by `fibre_point` for query `q`. -/
def fibrePointOf (hRev : ReverseBitsTotal) (queries : Array U32 22#usize) (q : Fin 22) :
    aspis_core.r0.domain.Point aspis_core.field.QM31 :=
  Classical.choose (fibre_point_total hRev (UScalar.cast .Usize queries.val[q.val]!))

theorem fibrePointOf_spec (hRev : ReverseBitsTotal) (queries : Array U32 22#usize) (q : Fin 22) :
    aspis_core.r0.domain.fibre_point aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
      (UScalar.cast .Usize queries.val[q.val]!) = ok (fibrePointOf hRev queries q) ∧
    CanonQM31 (fibrePointOf hRev queries q).x ∧
    CanonQM31 (fibrePointOf hRev queries q).y :=
  Classical.choose_spec (fibre_point_total hRev (UScalar.cast .Usize queries.val[q.val]!))

/-- One step of `guardQueryColumnAction`: writes `q.c0.a` into `raw[row][at_]`
where `row = S2.row j`, preserving canonicality and all other cells. -/
theorem guard_query_column_action_readback (platform : I1.PlatformWord64)
    (at_ j : Usize) (w : weights.Weights) (val : K)
    (hat : at_.val < 112) (hj : j.val < 1024)
    (hraw : weights.Weights.raw w 5#usize j = ok val) (cval : CanonQM31 val)
    (raw : GuardRaw) (canonical : ∀ r, r < 1024 → ∀ k, k < 112 → CanonM31 (raw[r]!)[k]!) :
    ∃ out, guardQueryColumnAction at_ w raw j = ok out ∧
      (∀ r, r < 1024 → ∀ k, k < 112 → CanonM31 (out[r]!)[k]!) ∧
      (∀ r, r < 1024 → ∀ k, k < 112 → (out[r]!)[k]! =
        if PVSim.Guard.inverseRow r = j.val ∧ k = at_.val then val.c0.a else (raw[r]!)[k]!) := by
  obtain ⟨row, hrow, rowEq⟩ := source_row platform j
  have rowBound : row.val < 1024 := by rw [rowEq]; exact rowPerm_bound _
  let col1 := (raw[row.val]!).set at_ val.c0.a
  have hcol_upd : Array.update raw[row.val]! at_ val.c0.a = ok col1 :=
    array_update raw[row.val]! at_ val.c0.a (by simp; exact hat)
  have hcol_read : ∀ k, k < 112 → col1[k]! = if k = at_.val then val.c0.a else (raw[row.val]!)[k]! := by
    intro k hk
    simp only [col1, Array.getElem!_Nat_eq, Array.set_val_eq]
    rw [getElem!_pos _ k (by simp; exact hk), List.getElem_set]
    by_cases heq : at_.val = k
    · subst heq; simp only [ite_true]
    · have hne : k ≠ at_.val := Ne.symm heq
      simp only [heq, hne, ite_false]
      exact (getElem!_pos _ k (by simp; omega)).symm
  refine ⟨raw.set row col1, ?_, ?_, ?_⟩
  · simp only [guardQueryColumnAction, hrow, bind_ok, I2.idx_ok29 raw row rowBound,
      hraw, hcol_upd, guard_update_ok raw row col1 rowBound]
  · intro r hr k hk
    rw [weight_raw_set_readback raw row col1 r hr]
    split
    · rw [hcol_read k hk]
      split
      · exact cval.1.1
      · exact canonical row.val rowBound k hk
    · exact canonical r hr k hk
  · intro r hr k hk
    rw [weight_raw_set_readback raw row col1 r hr]
    have inverse : r = row.val ↔ PVSim.Guard.inverseRow r = j.val := by
      rw [rowEq]
      exact weight_row_inverse_iff j.val r hj hr
    by_cases same : r = row.val
    · rw [if_pos same, hcol_read k hk]
      have hinv : PVSim.Guard.inverseRow r = j.val := inverse.mp same
      by_cases hk_at : k = at_.val
      · rw [if_pos hk_at, if_pos ⟨hinv, hk_at⟩]
      · rw [if_neg hk_at, if_neg (fun h => hk_at h.2), same]
    · have hninv : PVSim.Guard.inverseRow r ≠ j.val := fun h => same (inverse.mpr h)
      rw [if_neg same, if_neg (fun h => hninv h.1)]

/-- Loop invariant for `guard_query_column_loop`: writes column `at_` on all rows
with `j ≤ inverseRow r`, preserving canonicality and all other cells. -/
theorem guard_query_column_model_readback (platform : I1.PlatformWord64)
    (at_ : Usize) (w : weights.Weights) (values : Nat → K)
    (hat : at_.val < 112)
    (rawValues : ∀ j : Usize, j.val < 1024 →
      weights.Weights.raw w 5#usize j = ok (values j.val) ∧ CanonQM31 (values j.val))
    (fuel : Nat) (j : Usize) (raw : GuardRaw)
    (bound : j.val ≤ 1024) (budget : 1024 ≤ j.val + fuel)
    (canonical : ∀ r, r < 1024 → ∀ k, k < 112 → CanonM31 (raw[r]!)[k]!) :
    ∃ out, indexedModel 1024 (fun k : Usize => k.val)
      (fun k => Usize.wrapping_add k 1#usize) (guardQueryColumnAction at_ w) fuel raw j = ok out ∧
      (∀ r, r < 1024 → ∀ k, k < 112 → CanonM31 (out[r]!)[k]!) ∧
      (∀ r, r < 1024 → ∀ k, k < 112 → (out[r]!)[k]! =
        if j.val ≤ PVSim.Guard.inverseRow r ∧ k = at_.val
        then (values (PVSim.Guard.inverseRow r)).c0.a else (raw[r]!)[k]!) := by
  induction fuel generalizing j raw with
  | zero =>
    refine ⟨raw, rfl, canonical, ?_⟩
    intro r hr k hk
    have ib := inverseRow_bound r
    have outside : ¬ (j.val ≤ PVSim.Guard.inverseRow r ∧ k = at_.val) := by omega
    rw [if_neg outside]
  | succ fuel ih =>
    by_cases entered : j.val < 1024
    · obtain ⟨raw1, step, co1, frame⟩ := guard_query_column_action_readback platform at_ j w
        (values j.val) hat entered (rawValues j entered).1 (rawValues j entered).2 raw canonical
      have next := indexed_usize_progress platform 1024 (by decide) j entered
      obtain ⟨out, tail, co, post⟩ := ih (Usize.wrapping_add j 1#usize) raw1
        (by rw [next]; omega) (by rw [next]; omega) co1
      refine ⟨out, ?_, co, ?_⟩
      · simp only [indexedModel, entered, ite_true, step, bind_ok, tail]
      · intro r hr k hk
        rw [post r hr k hk, next]
        by_cases later : j.val + 1 ≤ PVSim.Guard.inverseRow r ∧ k = at_.val
        · have all : j.val ≤ PVSim.Guard.inverseRow r ∧ k = at_.val := by omega
          rw [if_pos later, if_pos all]
        · rw [if_neg later, frame r hr k hk]
          by_cases current : PVSim.Guard.inverseRow r = j.val ∧ k = at_.val
          · have all : j.val ≤ PVSim.Guard.inverseRow r ∧ k = at_.val := by omega
            rw [if_pos current, if_pos all, current.1]
          · have outside : ¬ (j.val ≤ PVSim.Guard.inverseRow r ∧ k = at_.val) := by omega
            rw [if_neg current, if_neg outside]
    · refine ⟨raw, ?_, canonical, ?_⟩
      · simp only [indexedModel, entered, ite_false]
      · intro r hr k hk
        have ib := inverseRow_bound r
        have outside : ¬ (j.val ≤ PVSim.Guard.inverseRow r ∧ k = at_.val) := by omega
        rw [if_neg outside]

/-- Full single-column query bridge: for an in-range query and slot `s < 4`,
`guard_query_column` succeeds, preserves canonicality and all columns `k ≠ at_`,
and writes the 0-th limb of `circleFibre` at the canonical `fibre_point` into column `at_`. -/
theorem guard_query_column_readback (platform : PlatformWord64) (hRev : ReverseBitsTotal)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha)
    (query : U32) (hq : query.val < 262144)
    (at_ s : Usize) (hat : at_.val < 112) (hs : s.val < 4)
    (p : aspis_core.r0.domain.Point aspis_core.field.QM31)
    (hp : aspis_core.r0.domain.fibre_point aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
      (UScalar.cast .Usize query) = ok p)
    (cpx : CanonQM31 p.x) (cpy : CanonQM31 p.y)
    (raw : GuardRaw) (canonical : ∀ r, r < 1024 → ∀ k, k < 112 → CanonM31 (raw[r]!)[k]!) :
    ∃ out, prover.guard_query_column raw alpha query at_ s = ok (.Ok (), out) ∧
      (∀ r, r < 1024 → ∀ k, k < 112 → CanonM31 (out[r]!)[k]!) ∧
      (∀ r, r < 1024 → ∀ k, k < 112 → k ≠ at_.val → (out[r]!)[k]! = (raw[r]!)[k]!) ∧
      (∀ r, r < 1024 →
        absM31 (out[r]!)[at_.val]! =
          PTOP.GuardModel.limb
            (PTOP.ProtocolRecords.circleFibre (n := 256)
              (Pi.single (M := fun _ : Fin (4 * 256) => FieldInstance54.QM31)
                ⟨PVSim.Guard.inverseRow r, inverseRow_bound r⟩ 1)
              (iota (absQM31 p.x)) (iota (absQM31 p.y)) ⟨s.val, hs⟩) 0) := by
  obtain ⟨hinit, hstored_all⟩ := stored_point_fibre_spec platform hRev query hq s hs
  obtain ⟨ps, hps, cpsx, cpsy, hfibre⟩ := hstored_all p hp cpx cpy
  let zq : Array aspis_core.circle.SecureCirclePoint 2#usize :=
    Array.make 2#usize [ { x := ps.x, y := ps.y }, { x := ps.x, y := ps.y } ]
  have czq : EndpointCanonical zq := by
    intro i hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl <;> exact ⟨cpsx, cpsy⟩
  obtain ⟨wq, hwq⟩ := weight_constructor_total_concrete platform .S2 alpha zq ca czq
  have hraw_ex : ∀ (j : Nat) (hj : j < 1024),
      ∃ out, weights.Weights.raw wq 5#usize (Usize.ofNatCore j (by scalar_tac)) = ok out ∧
        CanonQM31 out ∧
        iota (absQM31 out) =
          PTOP.ProtocolRecords.circleEval (n := 256)
            (Pi.single (M := fun _ : Fin (4 * 256) => FieldInstance54.QM31) ⟨j, by omega⟩ 1)
            (iota (absQM31 ps.x)) (iota (absQM31 ps.y)) := by
    intro j hj
    have h := endpoint_weights_raw_eval platform .S2 alpha zq wq ca czq hwq
      ⟨0, by decide⟩ (Usize.ofNatCore j (by scalar_tac)) (by simpa using hj)
    have hk5 : Usize.ofNatCore (5 + (⟨0, by decide⟩ : Fin 2).val) (by scalar_tac) = 5#usize :=
      UScalar.eq_of_val_eq rfl
    rw [hk5] at h
    have hzx : (zq.val[0]'(by simp [zq])).x = ps.x := rfl
    have hzy : (zq.val[0]'(by simp [zq])).y = ps.y := rfl
    simpa only [Usize.ofNatCore_val_eq, hzx, hzy] using h
  let values : Nat → K := fun j =>
    if h : j < 1024 then Classical.choose (hraw_ex j h) else aspis_core.field.QM31.ZERO
  have hvalues : ∀ (j : Usize) (hj : j.val < 1024),
      weights.Weights.raw wq 5#usize j = ok (values j.val) ∧ CanonQM31 (values j.val) ∧
      iota (absQM31 (values j.val)) =
        PTOP.ProtocolRecords.circleEval (n := 256)
          (Pi.single (M := fun _ : Fin (4 * 256) => FieldInstance54.QM31) ⟨j.val, by omega⟩ 1)
          (iota (absQM31 ps.x)) (iota (absQM31 ps.y)) := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hraw_ex j.val hj)
    have hjeq : Usize.ofNatCore j.val j.hBounds = j :=
      UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq _)
    have h1' : weights.Weights.raw wq 5#usize j = ok (Classical.choose (hraw_ex j.val hj)) :=
      (congrArg (weights.Weights.raw wq 5#usize) hjeq.symm).trans h1
    dsimp only [values]
    rw [dif_pos hj]
    exact ⟨h1', h2, h3⟩
  obtain ⟨out, hloop, cout, hpost⟩ := guard_query_column_model_readback platform at_ wq values hat
    (fun j hj => ⟨(hvalues j hj).1, (hvalues j hj).2.1⟩) 1024 0#usize raw (by decide) (by decide) canonical
  refine ⟨out, ?_, cout, ?_, ?_⟩
  · rw [guard_query_column_spec platform]
    dsimp only [zq] at hwq
    simp only [hinit, bind_ok, hps, hwq, core.result.Result.Insts.CoreOpsTry.branch, hloop]
  · intro r hr k hk hne
    rw [hpost r hr k hk, if_neg (fun h => hne h.2)]
  · intro r hr
    rw [hpost r hr at_.val hat, if_pos ⟨Nat.zero_le _, rfl⟩]
    have hval_r := (hvalues (Usize.ofNatCore (PVSim.Guard.inverseRow r)
      (by have := inverseRow_bound r; scalar_tac)) (by simpa using inverseRow_bound r)).2.2
    simp only [Usize.ofNatCore_val_eq] at hval_r
    change PTOP.GuardModel.limb (iota (absQM31 (values (PVSim.Guard.inverseRow r)))) 0 = _
    rw [hval_r, hfibre]

/-- Loop invariant for `guardQueryColumnsModel`: fills columns `24 + i .. 111`
with the query fibre limbs while preserving columns `0 .. 23` and earlier query columns. -/
theorem guard_query_columns_model_readback (platform : PlatformWord64) (hRev : ReverseBitsTotal)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha)
    (queries : Array U32 22#usize) (hqr : QueriesInRange queries)
    (fuel : Nat) (i : Usize) (raw : GuardRaw)
    (hi_bound : i.val ≤ 88) (budget : 88 ≤ i.val + fuel)
    (canonical : ∀ r, r < 1024 → ∀ k, k < 112 → CanonM31 (raw[r]!)[k]!) :
    ∃ out, guardQueryColumnsModel alpha queries fuel raw i (.Ok ()) = ok (.Ok (), out) ∧
      (∀ r, r < 1024 → ∀ k, k < 112 → CanonM31 (out[r]!)[k]!) ∧
      (∀ r, r < 1024 → ∀ k, k < 24 + i.val → (out[r]!)[k]! = (raw[r]!)[k]!) ∧
      (∀ r, r < 1024 → ∀ (k : Nat), (hk1 : 24 + i.val ≤ k) → (hk2 : k < 112) →
        let q : Fin 22 := ⟨(k - 24) / 4, by omega⟩
        let s : Fin 4 := ⟨(k - 24) % 4, by omega⟩
        absM31 (out[r]!)[k]! =
          PTOP.GuardModel.limb
            (PTOP.ProtocolRecords.circleFibre (n := 256)
              (Pi.single (M := fun _ : Fin (4 * 256) => FieldInstance54.QM31)
                ⟨PVSim.Guard.inverseRow r, inverseRow_bound r⟩ 1)
              (iota (absQM31 (fibrePointOf hRev queries q).x))
              (iota (absQM31 (fibrePointOf hRev queries q).y)) s) 0) := by
  induction fuel generalizing i raw with
  | zero =>
    have hi88 : i.val = 88 := by omega
    refine ⟨raw, rfl, canonical, fun _ _ _ _ => rfl, fun _ _ _ h1 h2 => by omega⟩
  | succ fuel ih =>
    by_cases entered : i.val < 88
    · have h4bv : ((4#usize).bv != 0) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        change 4 = 0 at this
        omega
      have h4val : ((4#usize).val != 0) = true := by decide
      let qIdx : Usize := Usize.ofNatCore (i.val / 4) (by scalar_tac)
      let sIdx : Usize := Usize.ofNatCore (i.val % 4) (by scalar_tac)
      let atIdx : Usize := Usize.wrapping_add 24#usize i
      have hdiv : (i / 4#usize) = ok qIdx := by
        simp only [HDiv.hDiv, UScalar.div, h4bv, ite_true, Result.ok.injEq]
        apply UScalar.eq_of_val_eq
        change (i.bv.udiv (4#usize).bv).toNat = i.val / 4
        exact BitVec.toNat_udiv
      have hrem : (i % 4#usize) = ok sIdx := by
        simp only [HMod.hMod, UScalar.rem, h4val, ite_true, Result.ok.injEq]
        apply UScalar.eq_of_val_eq
        change (i.bv.umod (4#usize).bv).toNat = i.val % 4
        exact BitVec.toNat_umod
      have hq_lt : qIdx.val < 22 := by simp only [qIdx, Usize.ofNatCore_val_eq]; omega
      have hs_lt : sIdx.val < 4 := by simp only [sIdx, Usize.ofNatCore_val_eq]; omega
      have hat_val : atIdx.val = 24 + i.val := by
        simpa only [atIdx, show (24#usize).val = 24 from rfl] using
          add_val platform 24#usize i (by scalar_tac)
      have hq_get : Array.index_usize queries qIdx = ok queries.val[qIdx.val]! :=
        index_bang queries qIdx (by simp; exact hq_lt)
      have hq_range : (queries.val[qIdx.val]!).val < 262144 := hqr qIdx.val hq_lt
      let qFin : Fin 22 := ⟨qIdx.val, hq_lt⟩
      obtain ⟨hp, cpx, cpy⟩ := fibrePointOf_spec hRev queries qFin
      obtain ⟨raw1, hcol, co1, hframe, hcell⟩ := guard_query_column_readback platform hRev alpha ca
        queries.val[qIdx.val]! hq_range atIdx sIdx (by omega) hs_lt
        (fibrePointOf hRev queries qFin) hp cpx cpy raw canonical
      have hact : guardQueryColumnsAction alpha queries raw i (.Ok ()) = ok (raw1, .Ok ()) := by
        simp only [guardQueryColumnsAction, hdiv, hrem, hq_get, bind_ok]
        change (do let (result2, raw2) ← prover.guard_query_column raw alpha queries.val[qIdx.val]! atIdx sIdx; ok (raw2, result2)) = _
        simp only [hcol, bind_tc_ok]
      have next := indexed_usize_progress platform 88 (by decide) i entered
      obtain ⟨out, htail, cout, hpres, hfilled⟩ := ih (Usize.wrapping_add i 1#usize) raw1
        (by rw [next]; omega) (by rw [next]; omega) co1
      refine ⟨out, ?_, cout, ?_, ?_⟩
      · simp only [guardQueryColumnsModel, entered, ite_true, hact, bind_ok, bind_tc_ok]
        exact htail
      · intro r hr k hk
        rw [hpres r hr k (by rw [next]; omega), hframe r hr k (by omega) (by rw [hat_val]; omega)]
      · intro r hr k hk_lo hk_hi
        by_cases heq : k = 24 + i.val
        · subst heq
          rw [hpres r hr (24 + i.val) (by rw [next]; omega)]
          have hcell' := hcell r hr
          rw [hat_val] at hcell'
          have hq_eq : (⟨(24 + i.val - 24) / 4, by omega⟩ : Fin 22) = qFin := by
            apply Fin.ext; simp [qFin, qIdx]
          have hs_eq : (⟨(24 + i.val - 24) % 4, by omega⟩ : Fin 4) = ⟨sIdx.val, hs_lt⟩ := by
            apply Fin.ext; simp [sIdx]
          simpa only [hq_eq, hs_eq] using hcell'
        · exact hfilled r hr k (by rw [next]; omega) hk_hi
    · refine ⟨raw, ?_, canonical, fun _ _ _ _ => rfl, fun _ _ _ h1 h2 => by omega⟩
      simp only [guardQueryColumnsModel, entered, ite_false]

/-- Complete `prover.guard_query_columns` bridge for in-range queries. -/
theorem guard_query_columns_readback (platform : PlatformWord64) (hRev : ReverseBitsTotal)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha)
    (queries : Array U32 22#usize) (hqr : QueriesInRange queries)
    (raw : GuardRaw) (canonical : ∀ r, r < 1024 → ∀ k, k < 112 → CanonM31 (raw[r]!)[k]!) :
    ∃ out, prover.guard_query_columns raw alpha queries = ok (.Ok (), out) ∧
      (∀ r, r < 1024 → ∀ k, k < 112 → CanonM31 (out[r]!)[k]!) ∧
      (∀ r, r < 1024 → ∀ k, k < 24 → (out[r]!)[k]! = (raw[r]!)[k]!) ∧
      (∀ r, r < 1024 → ∀ (k : Nat), (hk1 : 24 ≤ k) → (hk2 : k < 112) →
        let q : Fin 22 := ⟨(k - 24) / 4, by omega⟩
        let s : Fin 4 := ⟨(k - 24) % 4, by omega⟩
        absM31 (out[r]!)[k]! =
          PTOP.GuardModel.limb
            (PTOP.ProtocolRecords.circleFibre (n := 256)
              (Pi.single (M := fun _ : Fin (4 * 256) => FieldInstance54.QM31)
                ⟨PVSim.Guard.inverseRow r, inverseRow_bound r⟩ 1)
              (iota (absQM31 (fibrePointOf hRev queries q).x))
              (iota (absQM31 (fibrePointOf hRev queries q).y)) s) 0) := by
  obtain ⟨out, hmod, cout, hpres, hfilled⟩ :=
    guard_query_columns_model_readback platform hRev alpha ca queries hqr 88 0#usize raw
      (by decide) (by decide) canonical
  refine ⟨out, ?_, cout, ?_, ?_⟩
  · rw [guard_query_columns_spec platform]; exact hmod
  · intro r hr k hk
    exact hpres r hr k (by simpa only [show (0#usize).val = 0 from rfl, Nat.add_zero] using hk)
  · intro r hr k hk1 hk2
    exact hfilled r hr k (by simpa only [show (0#usize).val = 0 from rfl, Nat.add_zero] using hk1) hk2

#print axioms guard_query_column_action_readback
#print axioms guard_query_column_model_readback
#print axioms guard_query_column_readback
#print axioms guard_query_columns_model_readback
#print axioms guard_query_columns_readback
end PTOP.R2L.C
end
