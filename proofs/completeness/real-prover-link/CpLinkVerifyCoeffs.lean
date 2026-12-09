import PlatformWord
import CpLinkVerifyFinalChecks
import AspisGeometryJoin
import AspisFirstHeap

/-! # Cross-Emission Verifier Bridge: Stage 5 (`fold_sums`) Part 1 — `QueryGeometry` Full Canonicality, `coefficients`, and 0-Diff Fold Helpers

Proves:
1. `pa_query_geometry_for_range_canon_full`: unconditional canonicality + length 22 of all 5
   inverse coordinates `for_query g i` whenever `QueryGeometry.for_range queries 0 22 = ok (.Ok g)`.
2. `pa_coefficients_ok_implies_x1`: bridges `ProverAspis.verifier.candidate.one_tx.coefficients`
   to `AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients`, establishing
   `CoeffsRel` (exact match on `circle`, `rho`, `line[i][0]`, `line[i][3]`, canonicality of all
   entries, and exact PA line-precomputation formulas for `line[i][1,2,4,5]`).
3. 0-diff `LiftOk` bridges for `EbyKDot.value`, `KbyKDot.value`, `push_e`, `push_e4`, `push_k4`,
   `finish_e4`, `cubic`, `first_fold_base`, `first_fold_extension`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpLink.VerifyBridge

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8

private theorem loop_step_c {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a =
      Aeneas.Std.bind (f a) (fun cf => match cf with
        | .cont a' => loop f a'
        | .done r => ok r) := by
  rw [loop]
  cases f a with
  | ret cf => simp only [bind_ok]; cases cf <;> rfl
  | vis _ _ => rfl
  | div => rfl

/-! ## Section 1: Allocator Contents Preservation & Small `heap.filled` Helpers -/

/-- Contents preservation for `ProverAspis`'s `alloc.vec.Vec.try_reserve_exact` (mirroring
`AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact` on the PA emission). -/
def PATryReserveExactContents : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (n : Usize)
    (r : core.result.Result Unit alloc.collections.TryReserveError)
    (v' : alloc.vec.Vec T),
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (r, v') → v' = v

/-- Small heap allocations (`n ≤ 416`, matching `coefficients` 22 and `base_lanes_tight` 416/26)
succeed without OOM in the `AspisX1` emission. -/
def SmallTryReserveOkX1 : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (n : Usize), n.val ≤ 416 →
    ∃ v', AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (.Ok (), v')

theorem x1_try_reserve_exact_small
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    {T : Type} (v : alloc.vec.Vec T) (n : Usize) (hn : n.val ≤ 416) :
    AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (.Ok (), v) := by
  obtain ⟨v', hv'⟩ := hSmallX1 v n hn
  have heq := hResX1 alloc.alloc.Global v n (.Ok ()) v' hv'
  subst heq
  exact hv'

theorem pa_heap_filled_val
    (hResPA : PATryReserveExactContents)
    {T : Type} (inst : core.marker.Copy T) (n : Usize) (value : T)
    (out : alloc.vec.Vec T)
    (hclone : inst.cloneInst.clone value = ok value)
    (h : ProverAspis.aspis_core.r0.heap.filled inst n value = ok (.Ok out)) :
    out.val = List.replicate n.val value := by
  unfold ProverAspis.aspis_core.r0.heap.filled at h
  obtain ⟨⟨r, v⟩, hr, h⟩ := res_bind_eq_ok h
  have hv := hResPA (alloc.vec.Vec.new T) n r v hr
  subst hv
  cases r with
  | Err e =>
      simp! [core.result.Result.map_err,
        ProverAspis.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h
  | Ok u =>
      simp! [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        alloc.vec.Vec.resize, alloc.vec.Vec.new, hclone, List.resize] at h
      subst h
      simp

theorem x1_heap_filled_ok
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    {T : Type} (inst : core.marker.Copy T) (n : Usize) (value : T)
    (hn : n.val ≤ 416) (hclone : inst.cloneInst.clone value = ok value) :
    ∃ out : alloc.vec.Vec T,
      AspisX1.aspis_core.r0.heap.filled inst n value = ok (.Ok out) ∧
      out.val = List.replicate n.val value := by
  unfold AspisX1.aspis_core.r0.heap.filled
  rw [x1_try_reserve_exact_small hResX1 hSmallX1 _ n hn, bind_ok]
  simp! [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.resize, alloc.vec.Vec.new, hclone, List.resize]

/-! ## Section 2: Full `QueryGeometry` Canonicality (`for_query` all 5 entries) -/

/-- Full canonicality and size invariant of `QueryGeometry` on `[0, 22)`, covering all 5
inverse entries returned by `for_query g i` as well as `line_z`. -/
def CanonQueryGeometryFull (g : ProverAspis.verifier.QueryGeometry) : Prop :=
  g.start = 0#usize ∧
  g.inverses.val.length = 22 ∧
  g.line_z.val.length = 22 ∧
  (∀ x ∈ g.line_z.val, PVQM31.CanonM31 x) ∧
  (∀ (i : Usize), i.val < 22 →
    ∃ a : Array U32 5#usize,
      ProverAspis.verifier.QueryGeometry.for_query g i = ok a ∧
      AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_query (trQueryGeometry g) i = ok a ∧
      ∀ k : Fin 5, PVQM31.CanonM31 (a.val[k.val]'(by simp)))

private theorem pa_for_range_loop_queries_lt
    (start : Usize) :
    ∀ (st : core.slice.iter.Iter U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32)
      (r : core.result.Result ProverAspis.verifier.QueryGeometry ProverAspis.verifier.Error),
      ProverAspis.verifier.QueryGeometry.for_range_loop st.1 start st.2.1 st.2.2 = ok r →
      ∀ g, r = .Ok g →
      ∀ (j : ℕ) (hj : j < st.1.slice.val.length), st.1.i ≤ j → (st.1.slice.val[j]'hj).val < 262144 := by
  let Q : (core.slice.iter.Iter U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32) →
      core.result.Result ProverAspis.verifier.QueryGeometry ProverAspis.verifier.Error → Prop :=
    fun st r => ∀ g, r = .Ok g →
      ∀ (j : ℕ) (hj : j < st.1.slice.val.length), st.1.i ≤ j → (st.1.slice.val[j]'hj).val < 262144
  have hinv : ∀ st r,
      loop (fun (iter1, lz1, fl1) =>
        ProverAspis.verifier.QueryGeometry.for_range_loop.body start iter1 lz1 fl1) st = ok r → Q st r := by
    apply Aeneas.Std.loop.fixpoint_induct (motive := fun f => ∀ st r, f st = ok r → Q st r)
    · exact itree_admissible_ok Q
    · intro k ih ⟨iter, lz, fl⟩ r hstep g hres j hj hle
      dsimp only at hj hle
      obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hstep
      dsimp only at hbody
      unfold ProverAspis.verifier.QueryGeometry.for_range_loop.body at hbody
      obtain ⟨⟨o, iter1⟩, hnext, hbody⟩ := res_bind_eq_ok hbody
      unfold core.slice.iter.IteratorSliceIter.next at hnext
      split at hnext
      · rename_i hlt
        have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
        cases ok_inj_l hnext
        dsimp only at hbody
        simp only [Aeneas.Std.lift, bind_ok] at hbody
        obtain ⟨r0, hr0, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨r1, hr1, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨cf0, hcf0, hbody⟩ := res_bind_eq_ok hbody
        cases cf0 with
        | Break residual =>
          obtain ⟨r2, hr2, hdone⟩ := res_bind_eq_ok hbody
          cases ok_inj_l hdone; cases ok_inj_l hcont
          cases residual with
          | Ok x => cases x
          | Err e =>
            simp! [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hr2
            subst hr2; cases hres
        | Continue val =>
          have hcur : (iter.slice.val[iter.i]'hlt').val < 262144 := by
            cases r0 with
            | Err e =>
              simp! [core.result.Result.map_err,
                ProverAspis.verifier.QueryGeometry.for_range.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once] at hr1
              subst hr1; simp! [core.result.Result.Insts.CoreOpsTry.branch] at hcf0
            | Ok fi =>
              unfold ProverAspis.aspis_core.r0.domain.FibreIndex.new at hr0
              have hfib : ProverAspis.aspis_core.r0.FIBRE_COUNT = ok 262144#usize := by
                unfold ProverAspis.aspis_core.r0.FIBRE_COUNT
                change UScalar.shiftLeft_IScalar 1#usize 18#i32 = _
                unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
                have hw : 18 < UScalarTy.Usize.numBits := by
                  have := PlatformWord.usize_numBits_ge_32; omega
                simp only [IScalar.ofInt_val_eq, IScalar.toNat]
                change (if 18 < UScalarTy.Usize.numBits then _ else _) = _
                simp only [hw, ite_true]
                congr 1
                apply UScalar.eq_of_val_eq
                change ((1#usize : Usize).bv <<< 18).toNat = 262144
                have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := PlatformWord.two_pow_32_le_two_pow_usize_numBits
                have h1 : (1#usize : Usize).bv.toNat * 2 ^ 18 = 262144 := by decide
                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h1, Nat.mod_eq_of_lt (by omega)]
              rw [hfib, bind_ok] at hr0
              split at hr0
              · rename_i hlt_u
                have hu : (UScalar.cast UScalarTy.Usize (iter.slice.val[iter.i]'hlt')).val =
                    (iter.slice.val[iter.i]'hlt').val := U32.cast_Usize_val_eq _
                have hlt'' : (UScalar.cast UScalarTy.Usize (iter.slice.val[iter.i]'hlt')).val < 262144 := hlt_u
                omega
              · simp at hr0
          by_cases hjeq : j = iter.i
          · subst hjeq; exact hcur
          · obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨cf1, _, hbody⟩ := res_bind_eq_ok hbody
            cases cf1 with
            | Break residual =>
              obtain ⟨r4, hr4, hdone⟩ := res_bind_eq_ok hbody
              cases ok_inj_l hdone; cases ok_inj_l hcont
              cases residual with
              | Ok x => cases x
              | Err e =>
                simp! [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at hr4
                subst hr4; cases hres
            | Continue val1 =>
              obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
              obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
              obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
              obtain ⟨cf2, _, hbody⟩ := res_bind_eq_ok hbody
              cases cf2 with
              | Break residual =>
                obtain ⟨r6, hr6, hdone⟩ := res_bind_eq_ok hbody
                cases ok_inj_l hdone; cases ok_inj_l hcont
                cases residual with
                | Ok x => cases x
                | Err e =>
                  simp! [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from] at hr6
                  subst hr6; cases hres
              | Continue val2 =>
                obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
                obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
                obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
                obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
                obtain ⟨b0, _, hbody⟩ := res_bind_eq_ok hbody
                cases b0 with
                | true => cases ok_inj_l hbody; cases ok_inj_l hcont; cases hres
                | false =>
                  obtain ⟨b1, _, hbody⟩ := res_bind_eq_ok hbody
                  cases b1 with
                  | true => cases ok_inj_l hbody; cases ok_inj_l hcont; cases hres
                  | false =>
                    obtain ⟨b2, _, hbody⟩ := res_bind_eq_ok hbody
                    cases b2 with
                    | true => cases ok_inj_l hbody; cases ok_inj_l hcont; cases hres
                    | false =>
                      obtain ⟨b3, _, hbody⟩ := res_bind_eq_ok hbody
                      cases b3 with
                      | true => cases ok_inj_l hbody; cases ok_inj_l hcont; cases hres
                      | false =>
                        obtain ⟨b4, _, hbody⟩ := res_bind_eq_ok hbody
                        cases b4 with
                        | true => cases ok_inj_l hbody; cases ok_inj_l hcont; cases hres
                        | false =>
                          obtain ⟨lz1, _, hbody⟩ := res_bind_eq_ok hbody
                          obtain ⟨fl1, _, hbody⟩ := res_bind_eq_ok hbody
                          cases ok_inj_l hbody
                          exact ih ({ iter with i := iter.i + 1 }, fl1, lz1) r hcont g hres j hj (by dsimp; omega)
      · rename_i hge
        have hge' : iter.slice.val.length ≤ iter.i := by
          have : ¬ (iter.i < iter.slice.val.length) := by simpa [Slice.len] using hge
          omega
        omega
  intro st r hloop
  exact hinv st r hloop

theorem pa_query_geometry_for_range_canon_full
    (queries : Array U32 22#usize)
    (g : ProverAspis.verifier.QueryGeometry)
    (h : ProverAspis.verifier.QueryGeometry.for_range queries 0#usize ProverAspis.compact.QUERIES =
      ok (core.result.Result.Ok g)) :
    CanonQueryGeometryFull g := by
  have hbasic := pa_query_geometry_for_range_canon queries g h
  have hQ : ProverAspis.compact.QUERIES = 22#usize := by
    unfold ProverAspis.compact.QUERIES; rfl
  have hx1_g : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range queries 0#usize 22#usize =
      ok (.Ok (trQueryGeometry g)) := by
    rw [hQ] at h
    exact queryGeometry_for_range_ok_eq queries 0#usize 22#usize g h
  have hq_lt : ∀ v ∈ queries.val.slice 0 22, v.val < 262144 := by
    have h' := h
    rw [hQ] at h'
    unfold ProverAspis.verifier.QueryGeometry.for_range at h'
    have h0lt22 : ¬ ((0#usize : Usize) > 22#usize) := by decide
    simp only [h0lt22, ↓reduceIte, Aeneas.Std.lift, bind_ok] at h'
    have hlen : Slice.len (Array.to_slice queries) = 22#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice]
    rw [hlen] at h'
    have h22gt22 : ¬ ((22#usize : Usize) > 22#usize) := by decide
    simp only [h22gt22, ↓reduceIte] at h'
    obtain ⟨s1, hs1, h'⟩ := res_bind_eq_ok h'
    have hs1_eq : s1.val = queries.val.slice 0 22 := by
      unfold core.array.Array.index core.ops.index.IndexSlice core.slice.index.Slice.index
        core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.index at hs1
      dsimp only at hs1
      split at hs1
      · cases ok_inj_l hs1; simp [Array.to_slice]
      · simp at hs1
    have hs1_len : s1.val.length = 22 := by
      rw [hs1_eq, List.slice_length, queries.property]; decide
    obtain ⟨iter0, hiter0, hloop⟩ := res_bind_eq_ok h'
    have hiter0_eq : iter0 = ⟨s1, 0⟩ := by
      unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter0
      exact (ok_inj_l hiter0).symm
    subst hiter0_eq
    have hall := pa_for_range_loop_queries_lt 0#usize (⟨s1, 0⟩, _, _) (.Ok g) hloop g rfl
    intro v hv
    rw [← hs1_eq] at hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hall j hj (Nat.zero_le _)
  obtain ⟨gx, hgx, _, hgx_inv, hgx_lz, hgx_q⟩ :=
    AspisRefine.geometry_for_range_model queries 0#usize 22#usize (by decide) (by decide) hq_lt
  have hge : trQueryGeometry g = gx := by
    have := ok_inj_l (hx1_g.symm.trans hgx)
    injection this
  subst hge
  refine ⟨hbasic.1, ?_, ?_, hbasic.2.2, ?_⟩
  · simpa [trQueryGeometry] using hgx_inv
  · simpa [trQueryGeometry] using hgx_lz
  · intro i hi
    obtain ⟨a, _, _, hfq_x1, hca, _, _⟩ := hgx_q i ⟨Nat.zero_le _, hi⟩
    have hfq_pa : ProverAspis.verifier.QueryGeometry.for_query g i = ok a := by
      unfold ProverAspis.verifier.QueryGeometry.for_query
      unfold AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_query trQueryGeometry at hfq_x1
      exact hfq_x1
    refine ⟨a, hfq_pa, hfq_x1, fun k => (hca k).1⟩

/-! ## Section 3: `QM31.neg` Canonicality & `coefficients` Bridge (`CoeffsRel`) -/

theorem pa_m31_neg_canon (a m : U32) (ha : PVQM31.CanonM31 a)
    (h : ProverAspis.aspis_core.field.M31.neg a = ok m) :
    PVQM31.CanonM31 m := by
  unfold ProverAspis.aspis_core.field.M31.neg at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  have hP : ProverAspis.aspis_core.field.P.val = 2147483647 := by
    unfold ProverAspis.aspis_core.field.P; decide
  have hZ : ProverAspis.aspis_core.field.M31.ZERO.val = 0 := by
    unfold ProverAspis.aspis_core.field.M31.ZERO; decide
  split at h
  · cases ok_inj_l h
    unfold PVQM31.CanonM31; decide
  · rename_i hne
    cases ok_inj_l h
    have ha_pos : 0 < a.val := by
      by_contra h0
      have h0v : (0#u32 : U32).val = 0 := rfl
      have : a = 0#u32 := UScalar.eq_of_val_eq (by omega)
      exact hne this
    have ha_lt : a.val < 2147483647 := ha
    have hsub : (Std.U32.wrapping_sub ProverAspis.aspis_core.field.P a).val =
        ProverAspis.aspis_core.field.P.val - a.val := by
      change (ProverAspis.aspis_core.field.P.bv - a.bv).toNat =
        ProverAspis.aspis_core.field.P.bv.toNat - a.bv.toNat
      rw [BitVec.toNat_sub_of_le (by change a.val ≤ ProverAspis.aspis_core.field.P.val; omega)]
    change (Std.U32.wrapping_sub ProverAspis.aspis_core.field.P a).val < 2147483647
    omega

theorem pa_cm31_neg_canon (x y : ProverAspis.aspis_core.field.CM31)
    (hx : PVQM31.CanonCM31 x) (h : ProverAspis.aspis_core.field.CM31.neg x = ok y) :
    PVQM31.CanonCM31 y := by
  unfold ProverAspis.aspis_core.field.CM31.neg at h
  obtain ⟨a, ha, h⟩ := res_bind_eq_ok h
  obtain ⟨b, hb, h⟩ := res_bind_eq_ok h
  cases ok_inj_l h
  exact ⟨pa_m31_neg_canon _ _ hx.1 ha, pa_m31_neg_canon _ _ hx.2 hb⟩

theorem pa_qm31_neg_canon (x y : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) (h : ProverAspis.aspis_core.field.QM31.neg x = ok y) :
    PVQM31.CanonQM31 y := by
  unfold ProverAspis.aspis_core.field.QM31.neg at h
  obtain ⟨c0, hc0, h⟩ := res_bind_eq_ok h
  obtain ⟨c1, hc1, h⟩ := res_bind_eq_ok h
  cases ok_inj_l h
  exact ⟨pa_cm31_neg_canon _ _ hx.1 hc0, pa_cm31_neg_canon _ _ hx.2 hc1⟩

/-- Cross-emission relation between PA's `Coefficients` (precomputing all 6 line entries) and
X1's `Coefficients` (storing `[r, 0, 0, rz, 0, 0]` and multiplying by `lx, ly` in `second_fold`). -/
def CoeffsRel (geometry : ProverAspis.verifier.QueryGeometry)
    (c_pa : ProverAspis.verifier.candidate.one_tx.Coefficients)
    (c_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients) : Prop :=
  c_pa.circle.val.length = 22 ∧
  c_pa.line.val.length = 22 ∧
  c_pa.rho.val.length = 22 ∧
  c_x1.circle.val = c_pa.circle.val.map (mapArray trQM31) ∧
  c_x1.rho.val = c_pa.rho.val.map trQM31 ∧
  c_x1.line.val.length = 22 ∧
  (∀ (i : Fin 22) (hc : i.val < c_pa.circle.val.length)
      (hl : i.val < c_pa.line.val.length) (hp : i.val < c_pa.rho.val.length)
      (hlx : i.val < c_x1.line.val.length),
    let ci := c_pa.circle.val[i.val]'hc
    let li := c_pa.line.val[i.val]'hl
    let lx1 := c_x1.line.val[i.val]'hlx
    (∀ k : Fin 4, PVQM31.CanonQM31 (ci.val[k.val]'(by simp))) ∧
    PVQM31.CanonQM31 (c_pa.rho.val[i.val]'hp) ∧
    (∀ k : Fin 6, PVQM31.CanonQM31 (li.val[k.val]'(by simp))) ∧
    lx1.val[0]'(by simp) = trQM31 (li.val[0]'(by simp)) ∧
    lx1.val[3]'(by simp) = trQM31 (li.val[3]'(by simp)) ∧
    ∃ a : Array U32 5#usize,
      ProverAspis.verifier.QueryGeometry.for_query geometry (UScalar.ofNatCore i.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; have := i.isLt; omega)) = ok a ∧
      ProverAspis.aspis_core.field.QM31.mul_m31 (li.val[0]'(by simp)) (a.val[2]'(by simp)) = ok (li.val[1]'(by simp)) ∧
      ProverAspis.aspis_core.field.QM31.mul_m31 (li.val[0]'(by simp)) (a.val[3]'(by simp)) = ok (li.val[2]'(by simp)) ∧
      ProverAspis.aspis_core.field.QM31.mul_m31 (li.val[3]'(by simp)) (a.val[2]'(by simp)) = ok (li.val[4]'(by simp)) ∧
      (do let q ← ProverAspis.aspis_core.field.QM31.mul_m31 (li.val[3]'(by simp)) (a.val[3]'(by simp))
          ProverAspis.aspis_core.field.QM31.neg q) = ok (li.val[5]'(by simp)))

private theorem pa_quarter_eq_x1 :
    ProverAspis.weights.QUARTER = AspisX1.aspis_r1_cost_probe.weights.QUARTER := by
  unfold ProverAspis.weights.QUARTER AspisX1.aspis_r1_cost_probe.weights.QUARTER; rfl

private theorem canon_quarter : PVQM31.CanonM31 ProverAspis.weights.QUARTER := by
  unfold PVQM31.CanonM31 ProverAspis.weights.QUARTER; decide

private theorem vec_index_mut_usize_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    ∃ (x : T) (back : T → alloc.vec.Vec T),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (x, back) ∧
      ∀ y : T, (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice
  dsimp only
  have hi' : i.val < v.slice.val.length := hi
  have hspec := @Slice.index_mut_usize_spec T v.slice i hi'
  obtain ⟨⟨x, back⟩, hmut, _, hback⟩ := wp_to_ok_l hspec
  refine ⟨x, fun y => { slice := back y }, ?_, ?_⟩
  · unfold core.slice.index.Usize.index_mut
    rw [hmut]; simp [bind_ok, pure]
  · intro y
    rw [hback]
    exact Slice.set_val_eq v.slice i y

private theorem coeffs_loop_rel
    (rho : ProverAspis.aspis_core.field.QM31) (hrho : PVQM31.CanonQM31 rho)
    (geometry : ProverAspis.verifier.QueryGeometry) (hgeom : CanonQueryGeometryFull geometry) :
    ∀ (rem : ℕ) (start : Usize)
      (l_pa : alloc.vec.Vec (Array ProverAspis.aspis_core.field.QM31 6#usize))
      (c_pa : alloc.vec.Vec (Array ProverAspis.aspis_core.field.QM31 4#usize))
      (p_pa : alloc.vec.Vec ProverAspis.aspis_core.field.QM31)
      (l_x1 : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 6#usize))
      (c_x1 : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 4#usize))
      (p_x1 : alloc.vec.Vec AspisX1.aspis_core.field.QM31)
      (pow : ProverAspis.aspis_core.field.QM31)
      (l_out : alloc.vec.Vec (Array ProverAspis.aspis_core.field.QM31 6#usize))
      (c_out : alloc.vec.Vec (Array ProverAspis.aspis_core.field.QM31 4#usize))
      (p_out : alloc.vec.Vec ProverAspis.aspis_core.field.QM31),
      22 - start.val = rem → start.val ≤ 22 →
      PVQM31.CanonQM31 pow →
      l_pa.val.length = 22 → c_pa.val.length = 22 → p_pa.val.length = 22 →
      l_x1.val.length = 22 →
      c_x1.val = c_pa.val.map (mapArray trQM31) →
      p_x1.val = p_pa.val.map trQM31 →
      (∀ (i : Fin 22), i.val < start.val →
        ∀ (hc' : i.val < c_pa.val.length) (hl' : i.val < l_pa.val.length)
          (hp' : i.val < p_pa.val.length) (hlx' : i.val < l_x1.val.length),
        let ci := c_pa.val[i.val]'hc'
        let li := l_pa.val[i.val]'hl'
        let lx1 := l_x1.val[i.val]'hlx'
        (∀ k : Fin 4, PVQM31.CanonQM31 (ci.val[k.val]'(by simp))) ∧
        PVQM31.CanonQM31 (p_pa.val[i.val]'hp') ∧
        (∀ k : Fin 6, PVQM31.CanonQM31 (li.val[k.val]'(by simp))) ∧
        lx1.val[0]'(by simp) = trQM31 (li.val[0]'(by simp)) ∧
        lx1.val[3]'(by simp) = trQM31 (li.val[3]'(by simp)) ∧
        ∃ a : Array U32 5#usize,
          ProverAspis.verifier.QueryGeometry.for_query geometry (UScalar.ofNatCore i.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; have := i.isLt; omega)) = ok a ∧
          ProverAspis.aspis_core.field.QM31.mul_m31 (li.val[0]'(by simp)) (a.val[2]'(by simp)) = ok (li.val[1]'(by simp)) ∧
          ProverAspis.aspis_core.field.QM31.mul_m31 (li.val[0]'(by simp)) (a.val[3]'(by simp)) = ok (li.val[2]'(by simp)) ∧
          ProverAspis.aspis_core.field.QM31.mul_m31 (li.val[3]'(by simp)) (a.val[2]'(by simp)) = ok (li.val[4]'(by simp)) ∧
          (do let q ← ProverAspis.aspis_core.field.QM31.mul_m31 (li.val[3]'(by simp)) (a.val[3]'(by simp))
              ProverAspis.aspis_core.field.QM31.neg q) = ok (li.val[5]'(by simp))) →
      ProverAspis.verifier.candidate.one_tx.coefficients_loop
        { start := start, «end» := 22#usize } rho geometry l_pa c_pa p_pa pow =
        ok (l_out, c_out, p_out) →
      ∃ l_out_x1 c_out_x1 p_out_x1,
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop
          { start := start, «end» := 22#usize } (trQM31 rho) (trQueryGeometry geometry)
          l_x1 c_x1 p_x1 (trQM31 pow) = ok (l_out_x1, c_out_x1, p_out_x1) ∧
        CoeffsRel geometry ⟨c_out, l_out, p_out⟩ ⟨c_out_x1, l_out_x1, p_out_x1⟩ := by
  intro rem
  induction rem with
  | zero =>
      intro start l_pa c_pa p_pa l_x1 c_x1 p_x1 pow l_out c_out p_out hrem hle _ hl hc hp hlx hcx hpx hinv hpa
      have hs22 : start.val = 22 := by omega
      have hnone := AspisRefine.Parser.range_next_none { start := start, «end» := 22#usize } (by simp [hs22])
      unfold ProverAspis.verifier.candidate.one_tx.coefficients_loop at hpa
      rw [loop_step_c] at hpa
      simp! [ProverAspis.verifier.candidate.one_tx.coefficients_loop.body, hnone] at hpa
      rcases hpa with ⟨rfl, rfl, rfl⟩
      refine ⟨l_x1, c_x1, p_x1, ?_, hc, hl, hp, hcx, hpx, hlx, fun i hc' hl' hp' hlx' =>
        hinv i (by omega) hc' hl' hp' hlx'⟩
      unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop
      rw [loop_step_c]
      simp! [AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop.body, hnone]
  | succ rem ih =>
      intro start l_pa c_pa p_pa l_x1 c_x1 p_x1 pow l_out c_out p_out hrem hle hpow hl hc hp hlx hcx hpx hinv hpa
      have hlt : start.val < 22 := by omega
      obtain ⟨iter1, hnext, hit1_s, hit1_e⟩ :=
        AspisRefine.Parser.range_next_some { start := start, «end» := 22#usize } (by simpa using hlt)
      have hit1_eq : iter1 = { start := iter1.start, «end» := 22#usize } := by
        rcases iter1 with ⟨s1, e1⟩; dsimp only at hit1_e; subst hit1_e; rfl
      unfold ProverAspis.verifier.candidate.one_tx.coefficients_loop at hpa
      rw [loop_step_c] at hpa
      obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hpa
      change ProverAspis.verifier.candidate.one_tx.coefficients_loop.body rho geometry
        { start := start, «end» := 22#usize } l_pa c_pa p_pa pow = ok cf at hbody
      unfold ProverAspis.verifier.candidate.one_tx.coefficients_loop.body at hbody
      simp! only [hnext, bind_ok] at hbody
      obtain ⟨a, hfq_pa, hfq_x1, hca⟩ := hgeom.2.2.2.2 start hlt
      rw [hfq_pa, bind_ok] at hbody
      have ha0 : Array.index_usize a 0#usize = ok (a.val[0]'(by simp)) := by unfold Array.index_usize; simp
      have ha1 : Array.index_usize a 1#usize = ok (a.val[1]'(by simp)) := by unfold Array.index_usize; simp
      have ha2 : Array.index_usize a 2#usize = ok (a.val[2]'(by simp)) := by unfold Array.index_usize; simp
      have ha3 : Array.index_usize a 3#usize = ok (a.val[3]'(by simp)) := by unfold Array.index_usize; simp
      have ha4 : Array.index_usize a 4#usize = ok (a.val[4]'(by simp)) := by unfold Array.index_usize; simp
      rw [ha0, bind_ok, ha1, bind_ok, ha2, bind_ok, ha3, bind_ok, ha4, bind_ok] at hbody
      obtain ⟨r, hr, hbody⟩ := res_bind_eq_ok hbody
      have ⟨hr_x1, hcr⟩ := qm31_mul_m31_lift pow ProverAspis.weights.QUARTER hpow canon_quarter r hr
      obtain ⟨q, hq, hbody⟩ := res_bind_eq_ok hbody
      have ⟨hq_x1, hcq⟩ := qm31_mul_m31_lift r (a.val[1]'(by simp)) hcr (hca ⟨1, by decide⟩) q hq
      obtain ⟨q1, hq1, hbody⟩ := res_bind_eq_ok hbody
      have ⟨hq1_x1, hcq1⟩ := qm31_mul_m31_lift r (a.val[0]'(by simp)) hcr (hca ⟨0, by decide⟩) q1 hq1
      obtain ⟨m, hm, hbody⟩ := res_bind_eq_ok hbody
      have ⟨hm_x1, hcm⟩ := m31_mul_lift (a.val[0]'(by simp)) (a.val[1]'(by simp))
        (hca ⟨0, by decide⟩) (hca ⟨1, by decide⟩) m hm
      obtain ⟨q2, hq2, hbody⟩ := res_bind_eq_ok hbody
      have ⟨hq2_x1, hcq2⟩ := qm31_mul_m31_lift r m hcr hcm q2 hq2
      obtain ⟨_, c_back_pa, hc_mut, hc_back_pa⟩ := vec_index_mut_usize_ok c_pa start (by omega)
      rw [hc_mut, bind_ok] at hbody
      obtain ⟨rz, hrz, hbody⟩ := res_bind_eq_ok hbody
      have ⟨hrz_x1, hcrz⟩ := qm31_mul_m31_lift r (a.val[4]'(by simp)) hcr (hca ⟨4, by decide⟩) rz hrz
      obtain ⟨q3, hq3, hbody⟩ := res_bind_eq_ok hbody
      have ⟨_, hcq3⟩ := qm31_mul_m31_lift r (a.val[2]'(by simp)) hcr (hca ⟨2, by decide⟩) q3 hq3
      obtain ⟨q4, hq4, hbody⟩ := res_bind_eq_ok hbody
      have ⟨_, hcq4⟩ := qm31_mul_m31_lift r (a.val[3]'(by simp)) hcr (hca ⟨3, by decide⟩) q4 hq4
      obtain ⟨q5, hq5, hbody⟩ := res_bind_eq_ok hbody
      have ⟨_, hcq5⟩ := qm31_mul_m31_lift rz (a.val[2]'(by simp)) hcrz (hca ⟨2, by decide⟩) q5 hq5
      obtain ⟨q6, hq6, hbody⟩ := res_bind_eq_ok hbody
      have ⟨_, hcq6⟩ := qm31_mul_m31_lift rz (a.val[3]'(by simp)) hcrz (hca ⟨3, by decide⟩) q6 hq6
      obtain ⟨q7, hq7, hbody⟩ := res_bind_eq_ok hbody
      have hcq7 := pa_qm31_neg_canon q6 q7 hcq6 hq7
      obtain ⟨_, l_back_pa, hl_mut, hl_back_pa⟩ := vec_index_mut_usize_ok l_pa start (by omega)
      obtain ⟨_, p_back_pa, hp_mut, hp_back_pa⟩ := vec_index_mut_usize_ok p_pa start (by omega)
      simp! only [hl_mut, hp_mut, bind_ok] at hbody
      obtain ⟨pow1, hpow1, hbody⟩ := res_bind_eq_ok hbody
      have ⟨hpow1_x1, hcpow1⟩ := qm31_mul_lift pow rho hpow hrho pow1 hpow1
      cases ok_inj_l hbody
      obtain ⟨_, c_back_x1, hc_mut_x1, hc_back_x1⟩ :=
        vec_index_mut_usize_ok c_x1 start (by rw [hcx, List.length_map]; omega)
      obtain ⟨_, l_back_x1, hl_mut_x1, hl_back_x1⟩ :=
        vec_index_mut_usize_ok l_x1 start (by omega)
      obtain ⟨_, p_back_x1, hp_mut_x1, hp_back_x1⟩ :=
        vec_index_mut_usize_ok p_x1 start (by rw [hpx, List.length_map]; omega)
      unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop
      rw [loop_step_c]
      have hbody_x1 :
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop.body
            (trQM31 rho) (trQueryGeometry geometry) { start := start, «end» := 22#usize }
            l_x1 c_x1 p_x1 (trQM31 pow) =
          ok (.cont (iter1,
            l_back_x1 (Array.make 6#usize [
              trQM31 r, AspisX1.aspis_core.field.QM31.ZERO, AspisX1.aspis_core.field.QM31.ZERO,
              trQM31 rz, AspisX1.aspis_core.field.QM31.ZERO, AspisX1.aspis_core.field.QM31.ZERO]),
            c_back_x1 (Array.make 4#usize [trQM31 r, trQM31 q, trQM31 q1, trQM31 q2]),
            p_back_x1 (trQM31 pow),
            trQM31 pow1)) := by
        unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop.body
        simp! only [hnext, bind_ok]
        rw [hfq_x1, bind_ok, ha0, bind_ok, ha1, bind_ok, ha2, bind_ok, ha3, bind_ok, ha4, bind_ok]
        rw [← pa_quarter_eq_x1]
        dsimp only [HasTr.tr] at hr_x1 hq_x1 hq1_x1 hm_x1 hq2_x1 hrz_x1 hpow1_x1
        change (do
          let r_ ← AspisX1.aspis_core.field.QM31.mul_m31 (trQM31 pow) ProverAspis.weights.QUARTER
          let q_ ← AspisX1.aspis_core.field.QM31.mul_m31 r_ (a.val[1]'(by simp))
          let q1_ ← AspisX1.aspis_core.field.QM31.mul_m31 r_ (a.val[0]'(by simp))
          let m_ ← AspisX1.aspis_core.field.M31.mul (a.val[0]'(by simp)) (a.val[1]'(by simp))
          let q2_ ← AspisX1.aspis_core.field.QM31.mul_m31 r_ m_
          let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array AspisX1.aspis_core.field.QM31 4#usize)) c_x1 start
          let rz_ ← AspisX1.aspis_core.field.QM31.mul_m31 r_ (a.val[4]'(by simp))
          let (_, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array AspisX1.aspis_core.field.QM31 6#usize)) l_x1 start
          let (_, index_mut_back2) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice AspisX1.aspis_core.field.QM31) p_x1 start
          let power1 ← AspisX1.aspis_core.field.QM31.mul (trQM31 pow) (trQM31 rho)
          let powers1 := index_mut_back2 (trQM31 pow)
          let line1 := index_mut_back1 (Array.make 6#usize [r_, AspisX1.aspis_core.field.QM31.ZERO, AspisX1.aspis_core.field.QM31.ZERO, rz_, AspisX1.aspis_core.field.QM31.ZERO, AspisX1.aspis_core.field.QM31.ZERO])
          let circle1 := index_mut_back (Array.make 4#usize [r_, q_, q1_, q2_])
          ok (ControlFlow.cont (iter1, line1, circle1, powers1, power1))) = _
        simp [hr_x1, hq_x1, hq1_x1, hm_x1, hq2_x1, hc_mut_x1, hrz_x1, hl_mut_x1, hp_mut_x1, hpow1_x1]
      simp [hbody_x1]
      rw [hit1_eq] at hcont ⊢
      dsimp only at hit1_s
      let l_pa1 := l_back_pa (Array.make 6#usize [r, q3, q4, rz, q5, q7])
      let c_pa1 := c_back_pa (Array.make 4#usize [r, q, q1, q2])
      let p_pa1 := p_back_pa pow
      let l_x11 := l_back_x1 (Array.make 6#usize [
        trQM31 r, AspisX1.aspis_core.field.QM31.ZERO, AspisX1.aspis_core.field.QM31.ZERO,
        trQM31 rz, AspisX1.aspis_core.field.QM31.ZERO, AspisX1.aspis_core.field.QM31.ZERO])
      let c_x11 := c_back_x1 (Array.make 4#usize [trQM31 r, trQM31 q, trQM31 q1, trQM31 q2])
      let p_x11 := p_back_x1 (trQM31 pow)
      have hl1 : l_pa1.val = l_pa.val.set start.val (Array.make 6#usize [r, q3, q4, rz, q5, q7]) := hl_back_pa _
      have hc1 : c_pa1.val = c_pa.val.set start.val (Array.make 4#usize [r, q, q1, q2]) := hc_back_pa _
      have hp1 : p_pa1.val = p_pa.val.set start.val pow := hp_back_pa _
      have hlx1 : l_x11.val = l_x1.val.set start.val (Array.make 6#usize [
        trQM31 r, AspisX1.aspis_core.field.QM31.ZERO, AspisX1.aspis_core.field.QM31.ZERO,
        trQM31 rz, AspisX1.aspis_core.field.QM31.ZERO, AspisX1.aspis_core.field.QM31.ZERO]) := hl_back_x1 _
      have hcx1 : c_x11.val = c_x1.val.set start.val (Array.make 4#usize [trQM31 r, trQM31 q, trQM31 q1, trQM31 q2]) := hc_back_x1 _
      have hpx1 : p_x11.val = p_x1.val.set start.val (trQM31 pow) := hp_back_x1 _
      apply ih iter1.start l_pa1 c_pa1 p_pa1 l_x11 c_x11 p_x11 pow1 l_out c_out p_out
        (by omega) (by omega) hcpow1
        (by rw [hl1, List.length_set, hl])
        (by rw [hc1, List.length_set, hc])
        (by rw [hp1, List.length_set, hp])
        (by rw [hlx1, List.length_set, hlx])
        (by rw [hcx1, hc1, hcx, List.map_set]; rfl)
        (by rw [hpx1, hp1, hpx, List.map_set])
        ?_ hcont
      intro i hi hc' hl' hp' hlx'
      have hget_c : c_pa1.val[i.val]'hc' = (c_pa.val.set start.val (Array.make 4#usize [r, q, q1, q2]))[i.val]'(by simpa [hc1] using hc') := by
        simp [hc1]
      have hget_l : l_pa1.val[i.val]'hl' = (l_pa.val.set start.val (Array.make 6#usize [r, q3, q4, rz, q5, q7]))[i.val]'(by simpa [hl1] using hl') := by
        simp [hl1]
      have hget_p : p_pa1.val[i.val]'hp' = (p_pa.val.set start.val pow)[i.val]'(by simpa [hp1] using hp') := by
        simp [hp1]
      have hget_lx : l_x11.val[i.val]'hlx' = (l_x1.val.set start.val (Array.make 6#usize [
          trQM31 r, AspisX1.aspis_core.field.QM31.ZERO, AspisX1.aspis_core.field.QM31.ZERO,
          trQM31 rz, AspisX1.aspis_core.field.QM31.ZERO, AspisX1.aspis_core.field.QM31.ZERO]))[i.val]'(by simpa [hlx1] using hlx') := by
        simp [hlx1]
      dsimp only
      rw [hget_c, hget_l, hget_p, hget_lx]
      by_cases hieq : i.val = start.val
      · simp only [hieq, List.getElem_set_self]
        refine ⟨?_, hpow, ?_, rfl, rfl, a, ?_, ?_, ?_, ?_, ?_⟩
        · intro k; rcases k with ⟨k, hk⟩
          interval_cases k
          · exact hcr
          · exact hcq
          · exact hcq1
          · exact hcq2
        · intro k; rcases k with ⟨k, hk⟩
          interval_cases k
          · exact hcr
          · exact hcq3
          · exact hcq4
          · exact hcrz
          · exact hcq5
          · exact hcq7
        · have hstart_eq : UScalar.ofNatCore start.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega) = start :=
            UScalar.eq_of_val_eq rfl
          rw [hstart_eq]; exact hfq_pa
        · exact hq3
        · exact hq4
        · exact hq5
        · change (do let q_ ← ProverAspis.aspis_core.field.QM31.mul_m31 rz (a.val[3]'(by simp)); ProverAspis.aspis_core.field.QM31.neg q_) = ok q7
          rw [hq6, bind_ok]; exact hq7
      · have hilt : i.val < start.val := by omega
        have hne : start.val ≠ i.val := fun h => hieq h.symm
        simp only [List.getElem_set_ne hne]
        exact hinv i hilt (by omega) (by omega) (by omega) (by omega)

private theorem clone_array_qm31_pa {N : Usize}
    (a : Array ProverAspis.aspis_core.field.QM31 N) :
    (Array.Insts.CoreMarkerCopy N ProverAspis.aspis_core.field.QM31.Insts.CoreMarkerCopy).cloneInst.clone a = ok a := by
  obtain ⟨a', ha', heq⟩ := wp_to_ok_l
    (core.array.CloneArray.clone_spec ProverAspis.aspis_core.field.QM31.Insts.CoreCloneClone a
      (fun _ _ => rfl))
  exact heq ▸ ha'

private theorem clone_array_qm31_x1 {N : Usize}
    (a : Array AspisX1.aspis_core.field.QM31 N) :
    (Array.Insts.CoreMarkerCopy N AspisX1.aspis_core.field.QM31.Insts.CoreMarkerCopy).cloneInst.clone a = ok a := by
  obtain ⟨a', ha', heq⟩ := wp_to_ok_l
    (core.array.CloneArray.clone_spec AspisX1.aspis_core.field.QM31.Insts.CoreCloneClone a
      (fun _ _ => rfl))
  exact heq ▸ ha'

theorem pa_coefficients_ok_implies_x1
    (hResPA : PATryReserveExactContents)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (rho : ProverAspis.aspis_core.field.QM31) (hrho : PVQM31.CanonQM31 rho)
    (geometry : ProverAspis.verifier.QueryGeometry) (hgeom : CanonQueryGeometryFull geometry)
    (c_pa : ProverAspis.verifier.candidate.one_tx.Coefficients)
    (hok : ProverAspis.verifier.candidate.one_tx.coefficients rho geometry = ok (.Ok c_pa)) :
    ∃ c_x1,
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients
        (trQM31 rho) (trQueryGeometry geometry) = ok (.Ok c_x1) ∧
      CoeffsRel geometry c_pa c_x1 := by
  have hQ_pa : ProverAspis.compact.QUERIES = 22#usize := by unfold ProverAspis.compact.QUERIES; rfl
  have hQ_x1 : AspisX1.aspis_r1_cost_probe.compact.QUERIES = 22#usize := by
    unfold AspisX1.aspis_r1_cost_probe.compact.QUERIES; rfl
  have hcl6_pa := clone_array_qm31_pa (Array.repeat 6#usize ProverAspis.aspis_core.field.QM31.ZERO)
  have hcl4_pa := clone_array_qm31_pa (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO)
  have hcl1_pa : ProverAspis.aspis_core.field.QM31.Insts.CoreMarkerCopy.cloneInst.clone
      ProverAspis.aspis_core.field.QM31.ZERO = ok ProverAspis.aspis_core.field.QM31.ZERO := rfl
  have hcl6_x1 := clone_array_qm31_x1 (Array.repeat 6#usize AspisX1.aspis_core.field.QM31.ZERO)
  have hcl4_x1 := clone_array_qm31_x1 (Array.repeat 4#usize AspisX1.aspis_core.field.QM31.ZERO)
  have hcl1_x1 : AspisX1.aspis_core.field.QM31.Insts.CoreMarkerCopy.cloneInst.clone
      AspisX1.aspis_core.field.QM31.ZERO = ok AspisX1.aspis_core.field.QM31.ZERO := rfl
  obtain ⟨v6_x1, hv6_x1, hv6_x1_val⟩ := x1_heap_filled_ok hResX1 hSmallX1 _ 22#usize _ (by decide) hcl6_x1
  obtain ⟨v4_x1, hv4_x1, hv4_x1_val⟩ := x1_heap_filled_ok hResX1 hSmallX1 _ 22#usize _ (by decide) hcl4_x1
  obtain ⟨v1_x1, hv1_x1, hv1_x1_val⟩ := x1_heap_filled_ok hResX1 hSmallX1 _ 22#usize _ (by decide) hcl1_x1
  unfold ProverAspis.verifier.candidate.one_tx.coefficients at hok
  rw [hQ_pa] at hok
  obtain ⟨r6, hr6, hok⟩ := res_bind_eq_ok hok
  cases r6 with
  | Err e =>
      simp! [core.result.Result.map_err,
        ProverAspis.verifier.candidate.one_tx.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hok
  | Ok v6_pa =>
      have hv6_pa_val := pa_heap_filled_val hResPA _ 22#usize _ v6_pa hcl6_pa hr6
      simp! [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch] at hok
      obtain ⟨r4, hr4, hok⟩ := res_bind_eq_ok hok
      cases r4 with
      | Err e =>
          simp! [core.result.Result.map_err,
            ProverAspis.verifier.candidate.one_tx.coefficients.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hok
      | Ok v4_pa =>
          have hv4_pa_val := pa_heap_filled_val hResPA _ 22#usize _ v4_pa hcl4_pa hr4
          simp! [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch] at hok
          obtain ⟨r1, hr1, hok⟩ := res_bind_eq_ok hok
          cases r1 with
          | Err e =>
              simp! [core.result.Result.map_err,
                ProverAspis.verifier.candidate.one_tx.coefficients.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at hok
          | Ok v1_pa =>
              have hv1_pa_val := pa_heap_filled_val hResPA _ 22#usize _ v1_pa hcl1_pa hr1
              simp! [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch] at hok
              obtain ⟨⟨l_out, c_out, p_out⟩, hloop_pa, hfin⟩ := res_bind_eq_ok hok
              cases ok_inj_l hfin
              unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients
              rw [hQ_x1]
              simp! [hv6_x1, hv4_x1, hv1_x1, core.result.Result.map_err,
                core.result.Result.Insts.CoreOpsTry.branch]
              have hzero_tr : trQM31 ProverAspis.aspis_core.field.QM31.ZERO =
                  AspisX1.aspis_core.field.QM31.ZERO := by
                simp [trQM31, trCM31, ProverAspis.aspis_core.field.QM31.ZERO,
                  AspisX1.aspis_core.field.QM31.ZERO]
              have hrep4_tr : mapArray trQM31 (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO) =
                  Array.repeat 4#usize AspisX1.aspis_core.field.QM31.ZERO := by
                rw [mapArray_repeat, hzero_tr]
              have ⟨l_out_x1, c_out_x1, p_out_x1, hloop_x1, hrel⟩ :=
                coeffs_loop_rel rho hrho geometry hgeom 22 0#usize v6_pa v4_pa v1_pa v6_x1 v4_x1 v1_x1
                  ProverAspis.aspis_core.field.QM31.ONE l_out c_out p_out
                  rfl (by decide) canon_qm31_one
                  (by simp [hv6_pa_val]) (by simp [hv4_pa_val]) (by simp [hv1_pa_val]) (by simp [hv6_x1_val])
                  (by rw [hv4_x1_val, hv4_pa_val, List.map_replicate, hrep4_tr])
                  (by rw [hv1_x1_val, hv1_pa_val, List.map_replicate, hzero_tr])
                  (fun i hi => by simp at hi)
                  hloop_pa
              have hone_tr : trQM31 ProverAspis.aspis_core.field.QM31.ONE =
                  AspisX1.aspis_core.field.QM31.ONE := by
                simp [trQM31, trCM31, ProverAspis.aspis_core.field.QM31.ONE,
                  AspisX1.aspis_core.field.QM31.ONE]
              rw [← hone_tr, hloop_x1, bind_ok]
              exact ⟨⟨c_out_x1, l_out_x1, p_out_x1⟩, rfl, hrel⟩

/-! ## Section 4: 0-Diff Fold Helpers (`EbyKDot.value`, `push_e4`, `finish_e4`, `cubic`, `first_fold_*`) -/

theorem pa_fast_dot_value_eq_x1 (d : ProverAspis.fast_pairing.canonical.Dot) :
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.value (trFastDot d) =
    ProverAspis.fast_pairing.canonical.Dot.value d := by
  unfold AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.value
    ProverAspis.fast_pairing.canonical.Dot.value
  exact pa_fast_dot_finish_eq_x1 d

theorem pa_eby_value_lift (d : ProverAspis.fast_pairing.EbyKDot) :
    LiftOk (ProverAspis.fast_pairing.EbyKDot.value d)
           (AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.value (HasTr.tr d)) := by
  change LiftOk (ProverAspis.fast_pairing.EbyKDot.finish d)
                (AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.finish (HasTr.tr d))
  exact pa_eby_finish_lift d

theorem pa_kby_value_eq_x1 (d : ProverAspis.fast_pairing.KbyKDot) :
    AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.value (trKbyKDot d) =
    mapRes trQM31 (ProverAspis.fast_pairing.KbyKDot.value d) :=
  pa_kby_finish_eq_x1 d

theorem pa_push_e_lift (dot : ProverAspis.fast_pairing.EbyKDot)
    (val : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (scalar : ProverAspis.aspis_core.field.QM31) :
    LiftOk (ProverAspis.verifier.candidate.one_tx.push_e dot val scalar)
           (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e
              (HasTr.tr dot) (HasTr.tr val) (HasTr.tr scalar)) := by
  unfold ProverAspis.verifier.candidate.one_tx.push_e
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e
  apply LiftOkWith.bind (pa_eby_push_lift dot val scalar)
  intro ⟨r, dot1⟩ _
  cases r with
  | Ok u => exact LiftOkWith.ok ⟨trivial, trivial⟩
  | Err e => exact LiftOkWith.ok ⟨trivial, trivial⟩

private theorem canon_array_eby4 (ds : Array ProverAspis.fast_pairing.EbyKDot 4#usize) :
    HasCanon.canon ds := fun _ _ => trivial

private theorem canon_array_kby4 (ds : Array ProverAspis.fast_pairing.KbyKDot 4#usize) :
    HasCanon.canon ds := fun _ _ => trivial

theorem pa_push_e4_lift (dots : Array ProverAspis.fast_pairing.EbyKDot 4#usize)
    (power : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (h : Array ProverAspis.aspis_core.field.QM31 4#usize)
    (hpow : CanonWide power) (hh : HasCanon.canon h) :
    LiftOk (ProverAspis.verifier.candidate.one_tx.push_e4 dots power h)
           (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4
              (HasTr.tr dots) (HasTr.tr power) (HasTr.tr h)) := by
  unfold ProverAspis.verifier.candidate.one_tx.push_e4
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4
    ProverAspis.verifier.candidate.one_tx.push_e4_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4_loop
  apply LiftOk.loop
  · intro ⟨iter, ds⟩ _
    unfold ProverAspis.verifier.candidate.one_tx.push_e4_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4_loop.body
    apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact LiftOkWith.ok ⟨trivial, canon_array_eby4 ds⟩
    | some k =>
        apply LiftOk.array_index_mut_usize ds k (canon_array_eby4 ds)
        intro ek b1 b2 _ hback
        apply LiftOkWith.bind (LiftOk.array_index_usize h k hh)
        intro q hcq
        apply LiftOkWith.bind (pa_eby_push_lift ek power q)
        intro ⟨r, ek1⟩ _
        obtain ⟨hb_eq, hb_c⟩ := hback ek1 trivial
        cases r with
        | Ok _ =>
            intro res hres
            have heq := ok_inj_l hres; subst heq
            exact ⟨by simp [HasTr.tr, mapCF2, mapCoreResult]; exact hb_eq.symm, trivial, hb_c⟩
        | Err _ =>
            intro res hres
            have heq := ok_inj_l hres; subst heq
            exact ⟨by simp [HasTr.tr, mapCF2, mapCoreResult, trError]; exact hb_eq.symm, trivial, hb_c⟩
  · exact ⟨trivial, canon_array_eby4 dots⟩

theorem pa_push_k4_lift (dots : Array ProverAspis.fast_pairing.KbyKDot 4#usize)
    (c signed : Array ProverAspis.aspis_core.field.QM31 4#usize)
    (hc : HasCanon.canon c) (hs : HasCanon.canon signed) :
    LiftOk (ProverAspis.verifier.candidate.one_tx.push_k4 dots c signed)
           (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4
              (HasTr.tr dots) (HasTr.tr c) (HasTr.tr signed)) := by
  unfold ProverAspis.verifier.candidate.one_tx.push_k4
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4
    ProverAspis.verifier.candidate.one_tx.push_k4_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop
  apply LiftOk.loop
  · intro ⟨iter, ds⟩ _
    unfold ProverAspis.verifier.candidate.one_tx.push_k4_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop.body
    apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact LiftOkWith.ok ⟨trivial, canon_array_kby4 ds⟩
    | some k =>
        apply LiftOk.array_index_mut_usize ds k (canon_array_kby4 ds)
        intro kk b1 b2 _ hback
        apply LiftOkWith.bind (LiftOk.array_index_usize c k hc)
        intro q hcq
        apply LiftOkWith.bind (LiftOk.array_index_usize signed k hs)
        intro q1 hcq1
        apply LiftOkWith.bind (pa_kby_push_lift kk q q1)
        intro ⟨r, kk1⟩ _
        obtain ⟨hb_eq, hb_c⟩ := hback kk1 trivial
        cases r with
        | Ok _ =>
            intro res hres
            have heq := ok_inj_l hres; subst heq
            exact ⟨by simp [HasTr.tr, mapCF2, mapCoreResult]; exact hb_eq.symm, trivial, hb_c⟩
        | Err _ =>
            intro res hres
            have heq := ok_inj_l hres; subst heq
            exact ⟨by simp [HasTr.tr, mapCF2, mapCoreResult, trError]; exact hb_eq.symm, trivial, hb_c⟩
  · exact ⟨trivial, canon_array_kby4 dots⟩

theorem pa_finish_e4_lift (dots : Array ProverAspis.fast_pairing.EbyKDot 4#usize) :
    LiftOk (ProverAspis.verifier.candidate.one_tx.finish_e4 dots)
           (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.finish_e4 (HasTr.tr dots)) := by
  unfold ProverAspis.verifier.candidate.one_tx.finish_e4
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.finish_e4
  apply LiftOkWith.bind (LiftOk.array_index_usize dots 0#usize (canon_array_eby4 dots)); intro ek _
  apply LiftOkWith.bind (pa_eby_value_lift ek); intro we hwe
  apply LiftOkWith.bind (LiftOk.array_index_usize dots 1#usize (canon_array_eby4 dots)); intro ek1 _
  apply LiftOkWith.bind (pa_eby_value_lift ek1); intro we1 hwe1
  apply LiftOkWith.bind (LiftOk.array_index_usize dots 2#usize (canon_array_eby4 dots)); intro ek2 _
  apply LiftOkWith.bind (pa_eby_value_lift ek2); intro we2 hwe2
  apply LiftOkWith.bind (LiftOk.array_index_usize dots 3#usize (canon_array_eby4 dots)); intro ek3 _
  apply LiftOkWith.bind (pa_eby_value_lift ek3); intro we3 hwe3
  intro a ha
  cases ok_inj_l ha
  refine ⟨by rfl, ?_⟩
  intro x hx
  change x ∈ [we, we1, we2, we3] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem pa_cubic_lift (alpha : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (h : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize)
    (halpha : CanonWide alpha) (hh : HasCanon.canon h) :
    LiftOk (ProverAspis.verifier.candidate.one_tx.cubic alpha h)
           (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.cubic (HasTr.tr alpha) (HasTr.tr h)) := by
  unfold ProverAspis.verifier.candidate.one_tx.cubic
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.cubic
  apply LiftOkWith.bind (LiftOk.array_index_usize h 0#usize hh); intro we hwe
  apply LiftOkWith.bind (LiftOk.array_index_usize h 1#usize hh); intro we1 hwe1
  apply LiftOkWith.bind (LiftOk.array_index_usize h 2#usize hh); intro we2 hwe2
  apply LiftOkWith.bind (LiftOk.array_index_usize h 3#usize hh); intro we3 hwe3
  apply LiftOkWith.bind (wide_mul_lift alpha we3 halpha hwe3); intro we4 hwe4
  apply LiftOkWith.bind (wide_add_lift we2 we4 hwe2 hwe4); intro we5 hwe5
  apply LiftOkWith.bind (wide_mul_lift alpha we5 halpha hwe5); intro we6 hwe6
  apply LiftOkWith.bind (wide_add_lift we1 we6 hwe1 hwe6); intro we7 hwe7
  apply LiftOkWith.bind (wide_mul_lift alpha we7 halpha hwe7); intro we8 hwe8
  exact wide_add_lift we we8 hwe hwe8

theorem pa_first_fold_base_lift
    (first : Array ProverAspis.fast_pairing.EbyKDot 4#usize)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (h : Slice (Array ProverAspis.aspis_core.field.QM31 4#usize))
    (hg : HasCanon.canon g) (hh : HasCanon.canon h) :
    LiftOk (ProverAspis.verifier.candidate.one_tx.first_fold_base first g h)
           (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base
              (HasTr.tr first) (HasTr.tr g) (HasTr.tr h)) := by
  unfold ProverAspis.verifier.candidate.one_tx.first_fold_base
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base
    ProverAspis.verifier.candidate.one_tx.first_fold_base_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base_loop
  apply LiftOk.loop
  · intro ⟨iter, f⟩ _
    unfold ProverAspis.verifier.candidate.one_tx.first_fold_base_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base_loop.body
    apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact LiftOkWith.ok ⟨trivial, canon_array_eby4 f⟩
    | some lane =>
        apply LiftOkWith.bind (LiftOk.array_index_usize g lane hg); intro we hwe
        apply LiftOkWith.bind (LiftOk.slice_index_usize h lane hh); intro a ha
        apply LiftOkWith.bind (pa_push_e4_lift f we a hwe ha); intro ⟨r, f1⟩ _
        cases r with
        | Ok u =>
            intro res hres
            simp! [core.result.Result.Insts.CoreOpsTry.branch] at hres
            subst hres
            exact ⟨by simp! [HasTr.tr, mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch],
              trivial, canon_array_eby4 f1⟩
        | Err e =>
            intro res hres
            simp! [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hres
            subst hres
            exact ⟨by simp! [HasTr.tr, mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from], trivial, canon_array_eby4 f1⟩
  · exact ⟨trivial, canon_array_eby4 first⟩

theorem pa_first_fold_extension_lift
    (first : Array ProverAspis.fast_pairing.EbyKDot 4#usize)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (ext : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 3#usize)
    (hg : HasCanon.canon g) (hext : HasCanon.canon ext) :
    LiftOk (ProverAspis.verifier.candidate.one_tx.first_fold_extension first g ext)
           (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension
              (HasTr.tr first) (HasTr.tr g) (HasTr.tr ext)) := by
  unfold ProverAspis.verifier.candidate.one_tx.first_fold_extension
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension
    ProverAspis.verifier.candidate.one_tx.first_fold_extension_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension_loop
  apply LiftOk.loop
  · intro ⟨iter, f⟩ _
    unfold ProverAspis.verifier.candidate.one_tx.first_fold_extension_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension_loop.body
    apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact LiftOkWith.ok ⟨trivial, canon_array_eby4 f⟩
    | some which =>
        apply LiftOkWith.bind_eq; intro idx
        apply LiftOkWith.bind (LiftOk.array_index_usize g idx hg); intro power hpow
        apply LiftOkWith.bind (LiftOk.array_index_usize ext which hext); intro a ha
        apply LiftOkWith.bind (pa_push_e4_lift f power a hpow ha); intro ⟨r, f1⟩ _
        cases r with
        | Ok u =>
            intro res hres
            simp! [core.result.Result.Insts.CoreOpsTry.branch] at hres
            subst hres
            exact ⟨by simp! [HasTr.tr, mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch],
              trivial, canon_array_eby4 f1⟩
        | Err e =>
            intro res hres
            simp! [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hres
            subst hres
            exact ⟨by simp! [HasTr.tr, mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from], trivial, canon_array_eby4 f1⟩
  · exact ⟨trivial, canon_array_eby4 first⟩

#print axioms pa_query_geometry_for_range_canon_full
#print axioms pa_coefficients_ok_implies_x1
#print axioms pa_finish_e4_lift
#print axioms pa_cubic_lift
#print axioms pa_first_fold_base_lift
#print axioms pa_first_fold_extension_lift

end CpLink.VerifyBridge
end
