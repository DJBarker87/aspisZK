import CpVerifReverseWeights
import CpVerifTermField
import CpLinkVerifySecondFold

/-! # Stage 5 Reverse Bridge (`fold_sums`: `AspisX1` → `ProverAspis`)

Proves `x1_fold_sums_ok_implies_pa`: if `AspisX1...fold_sums` returns `ok (.Ok val2_x1)`
on canonical inputs (with `FirstBaseScan` and `second_fold` canonical decodes from
`canonical_scan`, plus PA small heap allocation `SmallTryReserveOkPA`), then
`ProverAspis...fold_sums` returns `ok (.Ok val2_pa)` with `trFoldSums val2_pa = val2_x1`
and `CanonWide val2_pa.rhs2`.

Strategy (avoids duplicating 3,700 lines of `base_lanes_tight` / `second_fold` algebra):
1. Prove PA totality on the three structurally differing pieces (`coefficients`,
   `fold_sums_loop` via `pa_base_lane_refines`, and `second_fold` via
   `final_second_values_read` + `final_second_arithmetic` + `pairing_edot_run_refines`).
2. Prove `RevLiftOk` on the five small 0-diff helpers (`push_e`, `push_e4`, `push_k4`,
   `finish_e4`, `cubic`, `first_fold_base`, `first_fold_extension`, `extension_lane`).
3. Compose step-by-step to obtain `PA.fold_sums ... = ok (.Ok val2_pa)`, then invoke
   `CpLink.VerifyBridge.pa_fold_sums_ok_implies_x1` in one line to conclude
   `trFoldSums val2_pa = val2_x1 ∧ CanonWide val2_pa.rhs2` by determinism.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpVerif.Reverse

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8 CpLink.VerifyBridge
open AspisRefine AspisV8R15.ExactTowerBase
open scoped BigOperators

/-! ## 1. PA Small Heap Allocation Contract & Local Utilities -/

/-- PA counterpart of `SmallTryReserveOkX1`: small heap allocations (`n ≤ 416`)
succeed without OOM in `ProverAspis`. -/
def SmallTryReserveOkPA : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (n : Usize), n.val ≤ 416 →
    ∃ v', alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (.Ok (), v')

private theorem loop_step_rf {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a =
      Aeneas.Std.bind (f a) (fun cf => match cf with
        | .cont a' => loop f a'
        | .done r => ok r) := by
  rw [loop]
  cases f a with
  | ret cf => simp only [bind_ok]; cases cf <;> rfl
  | vis _ _ => rfl
  | div => rfl

private theorem array_ext_rf {α : Type} {N : Usize} {a b : Array α N} (h : a.val = b.val) : a = b :=
  array_eq_of_val_eq_l h

private theorem slice_ext_rf {α : Type} {a b : Slice α} (h : a.val = b.val) : a = b :=
  Slice.ext a b h

private theorem fail_ne_ok_rf {α : Type} (e : Error) (a : α) : (fail e : Result α) ≠ ok a := by
  intro h
  have hwp : (fail e : Result α) ⦃ fun _ => True ⦄ := h ▸ (WP.spec_ok a).mpr trivial
  exact (WP.spec_fail e).mp hwp

private theorem vec_index_usize_ok_rf {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val]'hi) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  dsimp only
  obtain ⟨x, hx, hxv⟩ := wp_to_ok_l (@Slice.index_usize_spec T v.slice i hi)
  rw [hx]; exact congrArg ok hxv

private theorem vec_index_mut_usize_ok_rf {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    ∃ (x : T) (back : T → alloc.vec.Vec T),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (x, back) ∧
      ∀ y, (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice
  dsimp only
  have hi' : i.val < v.slice.val.length := hi
  obtain ⟨⟨x, back⟩, hmut, _, hback⟩ := wp_to_ok_l (@Slice.index_mut_usize_spec T v.slice i hi')
  refine ⟨x, fun y => { slice := back y }, ?_, ?_⟩
  · unfold core.slice.index.Usize.index_mut
    rw [hmut]; simp [bind_ok, pure]
  · intro y; rw [hback]; exact Slice.set_val_eq v.slice i y

private theorem array_index_mut_ok_rf {α : Type} {N : Usize} (a : Array α N) (i : Usize)
    (hi : i.val < N.val) :
    Array.index_mut_usize a i = ok (a.val[i.val]'(by have := a.property; omega), a.set i) := by
  unfold Array.index_mut_usize
  simp [Array.index_usize, hi]

private theorem array_update_ok_rf {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α)
    (hi : i.val < N.val) :
    Array.update a i x = ok (a.set i x) := by
  unfold Array.update; simp [hi]; apply array_ext_rf; simp

private theorem pa_try_reserve_exact_small
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    {T : Type} (v : alloc.vec.Vec T) (n : Usize) (hn : n.val ≤ 416) :
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (.Ok (), v) := by
  obtain ⟨v', hv'⟩ := hSmallPA v n hn
  have heq := hResPA v n (.Ok ()) v' hv'
  subst heq
  exact hv'

private theorem pa_heap_filled_ok
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    {T : Type} (inst : core.marker.Copy T) (n : Usize) (value : T)
    (hn : n.val ≤ 416) (hclone : inst.cloneInst.clone value = ok value) :
    ∃ out : alloc.vec.Vec T,
      ProverAspis.aspis_core.r0.heap.filled inst n value = ok (.Ok out) ∧
      out.val = List.replicate n.val value := by
  unfold ProverAspis.aspis_core.r0.heap.filled
  rw [pa_try_reserve_exact_small hResPA hSmallPA _ n hn, bind_ok]
  simp! [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.resize, alloc.vec.Vec.new, hclone, List.resize]

private theorem clone_array_qm31_pa_rf {N : Usize}
    (a : Array ProverAspis.aspis_core.field.QM31 N) :
    (Array.Insts.CoreMarkerCopy N ProverAspis.aspis_core.field.QM31.Insts.CoreMarkerCopy).cloneInst.clone a = ok a := by
  obtain ⟨a', ha', heq⟩ := wp_to_ok_l
    (core.array.CloneArray.clone_spec ProverAspis.aspis_core.field.QM31.Insts.CoreCloneClone a
      (fun _ _ => rfl))
  exact heq ▸ ha'

private theorem pa_m31_mul_total (a b : U32) (ha : PVQM31.CanonM31 a) (hb : PVQM31.CanonM31 b) :
    ∃ c, ProverAspis.aspis_core.field.M31.mul a b = ok c ∧ PVQM31.CanonM31 c := by
  obtain ⟨c_x1, hc_x1, _, _⟩ := AspisRefine.m31_mul_refines a b ha hb
  obtain ⟨c, hc, hce, cc⟩ := m31_mul_rev a b ha hb c_x1 hc_x1
  exact ⟨c, hc, cc⟩

private theorem pa_m31_neg_total (a : U32) (ha : PVQM31.CanonM31 a) :
    ∃ c, ProverAspis.aspis_core.field.M31.neg a = ok c := by
  unfold ProverAspis.aspis_core.field.M31.neg
  split
  · exact ⟨0#u32, rfl⟩
  · simp [Aeneas.Std.lift]

private theorem pa_qm31_neg_total (q : ProverAspis.aspis_core.field.QM31) (hq : PVQM31.CanonQM31 q) :
    ∃ q', ProverAspis.aspis_core.field.QM31.neg q = ok q' := by
  unfold ProverAspis.aspis_core.field.QM31.neg ProverAspis.aspis_core.field.CM31.neg
  obtain ⟨a0, ha0⟩ := pa_m31_neg_total q.c0.a hq.1.1
  obtain ⟨b0, hb0⟩ := pa_m31_neg_total q.c0.b hq.1.2
  obtain ⟨a1, ha1⟩ := pa_m31_neg_total q.c1.a hq.2.1
  obtain ⟨b1, hb1⟩ := pa_m31_neg_total q.c1.b hq.2.2
  exact ⟨⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩, by simp [ha0, hb0, ha1, hb1, bind_ok]⟩

/-! ## 2. PA Totality for `coefficients`, `fold_sums_loop`, and `second_fold` -/

private theorem pa_coefficients_loop_total
    (rho : ProverAspis.aspis_core.field.QM31) (hrho : PVQM31.CanonQM31 rho)
    (geometry : ProverAspis.verifier.QueryGeometry) (hgeom : CanonQueryGeometryFull geometry) :
    ∀ (rem : ℕ) (start : Usize)
      (l_pa : alloc.vec.Vec (Array ProverAspis.aspis_core.field.QM31 6#usize))
      (c_pa : alloc.vec.Vec (Array ProverAspis.aspis_core.field.QM31 4#usize))
      (p_pa : alloc.vec.Vec ProverAspis.aspis_core.field.QM31)
      (pow : ProverAspis.aspis_core.field.QM31),
      22 - start.val = rem → start.val ≤ 22 →
      PVQM31.CanonQM31 pow →
      l_pa.val.length = 22 → c_pa.val.length = 22 → p_pa.val.length = 22 →
      ∃ l_out c_out p_out,
        ProverAspis.verifier.candidate.one_tx.coefficients_loop
          { start := start, «end» := 22#usize } rho geometry l_pa c_pa p_pa pow =
          ok (l_out, c_out, p_out) := by
  intro rem
  induction rem with
  | zero =>
      intro start l_pa c_pa p_pa pow hrem hle _ _ _ _
      have hs22 : start.val = 22 := by omega
      have hnone := AspisRefine.Parser.range_next_none { start := start, «end» := 22#usize } (by simp [hs22])
      refine ⟨l_pa, c_pa, p_pa, ?_⟩
      unfold ProverAspis.verifier.candidate.one_tx.coefficients_loop
      rw [loop_step_rf]
      simp! [ProverAspis.verifier.candidate.one_tx.coefficients_loop.body, hnone]
  | succ rem ih =>
      intro start l_pa c_pa p_pa pow hrem hle hpow hl hc hp
      have hlt : start.val < 22 := by omega
      obtain ⟨iter1, hnext, hit1_s, hit1_e⟩ :=
        AspisRefine.Parser.range_next_some { start := start, «end» := 22#usize } (by simpa using hlt)
      have hit1_eq : iter1 = { start := iter1.start, «end» := 22#usize } := by
        rcases iter1 with ⟨s1, e1⟩; dsimp only at hit1_e; subst hit1_e; rfl
      obtain ⟨a, hfq_pa, _, hca⟩ := hgeom.2.2.2.2 start hlt
      have ha0 : Array.index_usize a 0#usize = ok (a.val[0]'(by simp)) := by unfold Array.index_usize; simp
      have ha1 : Array.index_usize a 1#usize = ok (a.val[1]'(by simp)) := by unfold Array.index_usize; simp
      have ha2 : Array.index_usize a 2#usize = ok (a.val[2]'(by simp)) := by unfold Array.index_usize; simp
      have ha3 : Array.index_usize a 3#usize = ok (a.val[3]'(by simp)) := by unfold Array.index_usize; simp
      have ha4 : Array.index_usize a 4#usize = ok (a.val[4]'(by simp)) := by unfold Array.index_usize; simp
      have hquarter : PVQM31.CanonM31 ProverAspis.weights.QUARTER := by
        unfold ProverAspis.weights.QUARTER PVQM31.CanonM31; decide
      obtain ⟨r, hr, hcr, _⟩ := pa_qm31_mul_m31_refines pow ProverAspis.weights.QUARTER hpow hquarter
      obtain ⟨q, hq, _, _⟩ := pa_qm31_mul_m31_refines r (a.val[1]'(by simp)) hcr (hca ⟨1, by decide⟩)
      obtain ⟨q1, hq1, _, _⟩ := pa_qm31_mul_m31_refines r (a.val[0]'(by simp)) hcr (hca ⟨0, by decide⟩)
      obtain ⟨m, hm, hcm⟩ := pa_m31_mul_total (a.val[0]'(by simp)) (a.val[1]'(by simp))
        (hca ⟨0, by decide⟩) (hca ⟨1, by decide⟩)
      obtain ⟨q2, hq2, _, _⟩ := pa_qm31_mul_m31_refines r m hcr hcm
      obtain ⟨_, c_back, hc_mut, hc_back⟩ := vec_index_mut_usize_ok_rf c_pa start (by omega)
      obtain ⟨rz, hrz, hcrz, _⟩ := pa_qm31_mul_m31_refines r (a.val[4]'(by simp)) hcr (hca ⟨4, by decide⟩)
      obtain ⟨q3, hq3, _, _⟩ := pa_qm31_mul_m31_refines r (a.val[2]'(by simp)) hcr (hca ⟨2, by decide⟩)
      obtain ⟨q4, hq4, _, _⟩ := pa_qm31_mul_m31_refines r (a.val[3]'(by simp)) hcr (hca ⟨3, by decide⟩)
      obtain ⟨q5, hq5, _, _⟩ := pa_qm31_mul_m31_refines rz (a.val[2]'(by simp)) hcrz (hca ⟨2, by decide⟩)
      obtain ⟨q6, hq6, hcq6, _⟩ := pa_qm31_mul_m31_refines rz (a.val[3]'(by simp)) hcrz (hca ⟨3, by decide⟩)
      obtain ⟨q7, hq7⟩ := pa_qm31_neg_total q6 hcq6
      obtain ⟨_, l_back, hl_mut, hl_back⟩ := vec_index_mut_usize_ok_rf l_pa start (by omega)
      obtain ⟨_, p_back, hp_mut, hp_back⟩ := vec_index_mut_usize_ok_rf p_pa start (by omega)
      obtain ⟨pow1, hpow1, hcpow1, _⟩ := pa_qm31_mul_refines pow rho hpow hrho
      let l_pa1 := l_back (Array.make 6#usize [r, q3, q4, rz, q5, q7])
      let c_pa1 := c_back (Array.make 4#usize [r, q, q1, q2])
      let p_pa1 := p_back pow
      obtain ⟨l_out, c_out, p_out, hrec⟩ := ih iter1.start l_pa1 c_pa1 p_pa1 pow1
        (by dsimp only at hit1_s; omega) (by dsimp only at hit1_s; omega) hcpow1
        (by rw [hl_back]; simp [hl]) (by rw [hc_back]; simp [hc]) (by rw [hp_back]; simp [hp])
      refine ⟨l_out, c_out, p_out, ?_⟩
      unfold ProverAspis.verifier.candidate.one_tx.coefficients_loop
      rw [loop_step_rf]; dsimp only
      have hbody : ProverAspis.verifier.candidate.one_tx.coefficients_loop.body rho geometry
          { start := start, «end» := 22#usize } l_pa c_pa p_pa pow =
          ok (.cont (iter1, l_pa1, c_pa1, p_pa1, pow1)) := by
        unfold ProverAspis.verifier.candidate.one_tx.coefficients_loop.body
        dsimp only [l_pa1, c_pa1, p_pa1]
        simp! only [hnext, hfq_pa, ha0, ha1, ha2, ha3, ha4, hr, hq, hq1, hm, hq2, hc_mut,
          hrz, hq3, hq4, hq5, hq6, hq7, hl_mut, hp_mut, hpow1, bind_ok]
      rw [hbody, bind_ok, hit1_eq]
      exact hrec

theorem pa_coefficients_total
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (rho : ProverAspis.aspis_core.field.QM31) (hrho : PVQM31.CanonQM31 rho)
    (geometry : ProverAspis.verifier.QueryGeometry) (hgeom : CanonQueryGeometryFull geometry) :
    ∃ c_pa, ProverAspis.verifier.candidate.one_tx.coefficients rho geometry = ok (.Ok c_pa) := by
  have hQ_pa : ProverAspis.compact.QUERIES = 22#usize := by unfold ProverAspis.compact.QUERIES; rfl
  have hcl6 := clone_array_qm31_pa_rf (Array.repeat 6#usize ProverAspis.aspis_core.field.QM31.ZERO)
  have hcl4 := clone_array_qm31_pa_rf (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO)
  have hcl1 : ProverAspis.aspis_core.field.QM31.Insts.CoreMarkerCopy.cloneInst.clone
      ProverAspis.aspis_core.field.QM31.ZERO = ok ProverAspis.aspis_core.field.QM31.ZERO := rfl
  obtain ⟨v6, hv6, hv6_val⟩ := pa_heap_filled_ok hResPA hSmallPA _ 22#usize _ (by decide) hcl6
  obtain ⟨v4, hv4, hv4_val⟩ := pa_heap_filled_ok hResPA hSmallPA _ 22#usize _ (by decide) hcl4
  obtain ⟨v1, hv1, hv1_val⟩ := pa_heap_filled_ok hResPA hSmallPA _ 22#usize _ (by decide) hcl1
  have hone : PVQM31.CanonQM31 ProverAspis.aspis_core.field.QM31.ONE := canon_qm31_one
  obtain ⟨l_out, c_out, p_out, hloop⟩ := pa_coefficients_loop_total rho hrho geometry hgeom
    22 0#usize v6 v4 v1 ProverAspis.aspis_core.field.QM31.ONE rfl (by decide) hone
    (by simp [hv6_val]) (by simp [hv4_val]) (by simp [hv1_val])
  refine ⟨⟨c_out, l_out, p_out⟩, ?_⟩
  unfold ProverAspis.verifier.candidate.one_tx.coefficients
  rw [hQ_pa]
  simp! only [hv6, hv4, hv1, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    hloop, bind_ok]

private theorem pa_fold_sums_loop_total
    (openings : Slice U8)
    (c_pa : ProverAspis.verifier.candidate.one_tx.Coefficients)
    (circle_x1 : Slice (Array AspisX1.aspis_core.field.QM31 4#usize))
    (hcx : circle_x1.val = c_pa.circle.val.map (mapArray trQM31))
    (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ c_pa.circle.val.length)
    (hcircle_x1 : 22 ≤ circle_x1.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (cc_pa : ∀ j : Fin 22, ∀ k : Fin 4,
      PVQM31.CanonQM31 ((c_pa.circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp))) :
    ∀ (rem : ℕ) (start : Usize) (h : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 26#usize),
      26 - start.val = rem → start.val ≤ 26 →
      ∃ h_out,
        ProverAspis.verifier.candidate.one_tx.fold_sums_loop
          { start := start, «end» := 26#usize } openings c_pa h = ok (c_pa, h_out) := by
  intro rem
  induction rem with
  | zero =>
      intro start h hrem hle
      have hs26 : start.val = 26 := by omega
      have hnone := AspisRefine.Parser.range_next_none { start := start, «end» := 26#usize } (by simp [hs26])
      refine ⟨h, ?_⟩
      unfold ProverAspis.verifier.candidate.one_tx.fold_sums_loop
      rw [loop_step_rf]
      simp! [ProverAspis.verifier.candidate.one_tx.fold_sums_loop.body, hnone]
  | succ rem ih =>
      intro start h hrem hle
      have hlt : start.val < 26 := by omega
      obtain ⟨iter1, hnext, hit1_s, hit1_e⟩ :=
        AspisRefine.Parser.range_next_some { start := start, «end» := 26#usize } (by simpa using hlt)
      have hit1_eq : iter1 = { start := iter1.start, «end» := 26#usize } := by
        rcases iter1 with ⟨s1, e1⟩; dsimp only at hit1_e; subst hit1_e; rfl
      have hderef_val : (alloc.vec.Vec.deref c_pa.circle).val = c_pa.circle.val := by
        unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
      have hstart_ofNat : UScalar.ofNatCore start.val (by
          have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega) = start :=
        UScalar.eq_of_val_eq rfl
      obtain ⟨row, hrow, _⟩ := pa_base_lane_refines openings (alloc.vec.Vec.deref c_pa.circle) circle_x1
        (by rw [hderef_val]; exact hcx) hlen (by rw [hderef_val]; exact hcircle) hcircle_x1
        scan (fun j k => by simpa only [hderef_val] using cc_pa j k) ⟨start.val, hlt⟩
      rw [hstart_ofNat] at hrow
      have hupd := array_update_ok_rf h start row hlt
      obtain ⟨h_out, hrec⟩ := ih iter1.start (h.set start row)
        (by dsimp only at hit1_s; omega) (by dsimp only at hit1_s; omega)
      refine ⟨h_out, ?_⟩
      unfold ProverAspis.verifier.candidate.one_tx.fold_sums_loop
      rw [loop_step_rf]; dsimp only
      have hbody : ProverAspis.verifier.candidate.one_tx.fold_sums_loop.body openings c_pa
          { start := start, «end» := 26#usize } h =
          ok (.cont (iter1, h.set start row)) := by
        unfold ProverAspis.verifier.candidate.one_tx.fold_sums_loop.body
        simp! only [hnext, hrow, hupd, bind_ok]
      rw [hbody, bind_ok, hit1_eq]
      exact hrec

/-! ## 3. Reverse 0-Diff Fold Helpers (`RevLiftOk`) -/

private theorem canon_array_eby4_rf (ds : Array ProverAspis.fast_pairing.EbyKDot 4#usize) :
    HasCanon.canon ds := fun _ _ => trivial

private theorem canon_array_kby4_rf (ds : Array ProverAspis.fast_pairing.KbyKDot 4#usize) :
    HasCanon.canon ds := fun _ _ => trivial

theorem pa_eby_value_rev (d : ProverAspis.fast_pairing.EbyKDot) :
    RevLiftOk (ProverAspis.fast_pairing.EbyKDot.value d)
      (AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.value (HasTr.tr d)) := by
  change RevLiftOk (ProverAspis.fast_pairing.EbyKDot.finish d)
    (AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.finish (HasTr.tr d))
  exact pa_eby_finish_rev d

theorem pa_kby_value_rev (d : ProverAspis.fast_pairing.KbyKDot) :
    RevLiftOk (ProverAspis.fast_pairing.KbyKDot.value d)
      (AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.value (HasTr.tr d)) := by
  change RevLiftOk (ProverAspis.fast_pairing.KbyKDot.finish d)
    (AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.finish (HasTr.tr d))
  exact pa_kby_finish_rev d

theorem pa_push_e_rev (dot : ProverAspis.fast_pairing.EbyKDot)
    (val : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (scalar : ProverAspis.aspis_core.field.QM31) :
    RevLiftOk (ProverAspis.verifier.candidate.one_tx.push_e dot val scalar)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e
        (HasTr.tr dot) (HasTr.tr val) (HasTr.tr scalar)) := by
  unfold ProverAspis.verifier.candidate.one_tx.push_e
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e
  apply RevLiftOkWith.bind (pa_eby_push_rev dot val scalar)
  intro ⟨r, dot1⟩ _
  cases r with
  | Ok u => exact RevLiftOkWith.ok (a := (core.result.Result.Ok u, dot1)) rfl ⟨trivial, trivial⟩
  | Err e => exact RevLiftOkWith.ok (a := (core.result.Result.Err ProverAspis.verifier.Error.Parse, dot1)) rfl ⟨trivial, trivial⟩

theorem pa_push_e4_rev (dots : Array ProverAspis.fast_pairing.EbyKDot 4#usize)
    (power : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (h : Array ProverAspis.aspis_core.field.QM31 4#usize)
    (hh : HasCanon.canon h) :
    RevLiftOk (ProverAspis.verifier.candidate.one_tx.push_e4 dots power h)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4
        (HasTr.tr dots) (HasTr.tr power) (HasTr.tr h)) := by
  unfold ProverAspis.verifier.candidate.one_tx.push_e4
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4
    ProverAspis.verifier.candidate.one_tx.push_e4_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4_loop
  apply RevLiftOk.loop
  · intro ⟨iter, ds⟩ _
    unfold ProverAspis.verifier.candidate.one_tx.push_e4_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4_loop.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok (), ds)) rfl ⟨trivial, canon_array_eby4_rf ds⟩
    | some k =>
        apply RevLiftOk.array_index_mut_usize ds k (canon_array_eby4_rf ds)
        intro ek b1 b2 _ hback
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize h k hh); intro q _
        apply RevLiftOkWith.bind (pa_eby_push_rev ek power q); intro ⟨r, ek1⟩ _
        obtain ⟨hb_eq, hb_c⟩ := hback ek1 trivial
        cases r with
        | Ok _ =>
            intro res hres
            have heq := ok_inj_l hres; subst heq
            exact ⟨ControlFlow.cont (iter1, b1 ek1), rfl,
              by simp [HasTr.tr, CpLink.VerifyBridge.mapCF2]; exact hb_eq, trivial, hb_c⟩
        | Err _ =>
            intro res hres
            have heq := ok_inj_l hres; subst heq
            exact ⟨ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse, b1 ek1), rfl,
              by simp [HasTr.tr, CpLink.VerifyBridge.mapCF2]; exact ⟨rfl, hb_eq⟩, trivial, hb_c⟩
  · exact ⟨trivial, canon_array_eby4_rf dots⟩

theorem pa_push_k4_rev (dots : Array ProverAspis.fast_pairing.KbyKDot 4#usize)
    (c signed : Array ProverAspis.aspis_core.field.QM31 4#usize)
    (hc : HasCanon.canon c) :
    RevLiftOk (ProverAspis.verifier.candidate.one_tx.push_k4 dots c signed)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4
        (HasTr.tr dots) (HasTr.tr c) (HasTr.tr signed)) := by
  unfold ProverAspis.verifier.candidate.one_tx.push_k4
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4
    ProverAspis.verifier.candidate.one_tx.push_k4_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop
  apply RevLiftOk.loop
  · intro ⟨iter, ds⟩ _
    unfold ProverAspis.verifier.candidate.one_tx.push_k4_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok (), ds)) rfl ⟨trivial, canon_array_kby4_rf ds⟩
    | some k =>
        apply RevLiftOk.array_index_mut_usize ds k (canon_array_kby4_rf ds)
        intro kk b1 b2 _ hback
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize c k hc); intro q _
        have hidx_s : Array.index_usize (HasTr.tr signed) k =
            mapRes trQM31 (Array.index_usize signed k) := by
          change Array.index_usize (mapArray trQM31 signed) k = _
          unfold Array.index_usize
          cases hget : signed.val[k.val]? with
          | none =>
              have h2 : (mapArray trQM31 signed)[k]? = none := by
                change (mapArray trQM31 signed).val[k.val]? = none
                rw [mapArray_val, List.getElem?_map, hget]; rfl
              rw [h2]; simp [mapRes]
          | some xv =>
              have h2 : (mapArray trQM31 signed)[k]? = some (trQM31 xv) := by
                change (mapArray trQM31 signed).val[k.val]? = some (trQM31 xv)
                rw [mapArray_val, List.getElem?_map, hget]; rfl
              rw [h2]; simp [mapRes]
        apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes hidx_s (fun _ _ => trivial)); intro qs _
        apply RevLiftOkWith.bind (pa_kby_push_rev kk q qs); intro ⟨r, kk1⟩ _
        obtain ⟨hb_eq, hb_c⟩ := hback kk1 trivial
        cases r with
        | Ok _ =>
            intro res hres
            have heq := ok_inj_l hres; subst heq
            exact ⟨ControlFlow.cont (iter1, b1 kk1), rfl,
              by simp [HasTr.tr, CpLink.VerifyBridge.mapCF2]; exact hb_eq, trivial, hb_c⟩
        | Err _ =>
            intro res hres
            have heq := ok_inj_l hres; subst heq
            exact ⟨ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse, b1 kk1), rfl,
              by simp [HasTr.tr, CpLink.VerifyBridge.mapCF2]; exact ⟨rfl, hb_eq⟩, trivial, hb_c⟩
  · exact ⟨trivial, canon_array_kby4_rf dots⟩

theorem pa_finish_e4_rev (dots : Array ProverAspis.fast_pairing.EbyKDot 4#usize) :
    RevLiftOk (ProverAspis.verifier.candidate.one_tx.finish_e4 dots)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.finish_e4 (HasTr.tr dots)) := by
  unfold ProverAspis.verifier.candidate.one_tx.finish_e4
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.finish_e4
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize dots 0#usize (canon_array_eby4_rf dots)); intro ek _
  apply RevLiftOkWith.bind (pa_eby_value_rev ek); intro we hwe
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize dots 1#usize (canon_array_eby4_rf dots)); intro ek1 _
  apply RevLiftOkWith.bind (pa_eby_value_rev ek1); intro we1 hwe1
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize dots 2#usize (canon_array_eby4_rf dots)); intro ek2 _
  apply RevLiftOkWith.bind (pa_eby_value_rev ek2); intro we2 hwe2
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize dots 3#usize (canon_array_eby4_rf dots)); intro ek3 _
  apply RevLiftOkWith.bind (pa_eby_value_rev ek3); intro we3 hwe3
  intro b hb
  cases ok_inj_l hb
  refine ⟨Array.make 4#usize [we, we1, we2, we3], rfl, rfl, ?_⟩
  intro x hx
  change x ∈ [we, we1, we2, we3] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem pa_cubic_rev (alpha : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (h : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize)
    (halpha : CanonWide alpha) (hh : HasCanon.canon h) :
    RevLiftOk (ProverAspis.verifier.candidate.one_tx.cubic alpha h)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.cubic (HasTr.tr alpha) (HasTr.tr h)) := by
  unfold ProverAspis.verifier.candidate.one_tx.cubic
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.cubic
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize h 0#usize hh); intro we hwe
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize h 1#usize hh); intro we1 hwe1
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize h 2#usize hh); intro we2 hwe2
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize h 3#usize hh); intro we3 hwe3
  apply RevLiftOkWith.bind (wide_mul_rev alpha we3 halpha hwe3); intro we4 hwe4
  apply RevLiftOkWith.bind (wide_add_rev we2 we4 hwe2 hwe4); intro we5 hwe5
  apply RevLiftOkWith.bind (wide_mul_rev alpha we5 halpha hwe5); intro we6 hwe6
  apply RevLiftOkWith.bind (wide_add_rev we1 we6 hwe1 hwe6); intro we7 hwe7
  apply RevLiftOkWith.bind (wide_mul_rev alpha we7 halpha hwe7); intro we8 hwe8
  exact wide_add_rev we we8 hwe hwe8

theorem pa_first_fold_base_rev
    (first : Array ProverAspis.fast_pairing.EbyKDot 4#usize)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (h : Slice (Array ProverAspis.aspis_core.field.QM31 4#usize))
    (hg : HasCanon.canon g) (hh : HasCanon.canon h) :
    RevLiftOk (ProverAspis.verifier.candidate.one_tx.first_fold_base first g h)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base
        (HasTr.tr first) (HasTr.tr g) (HasTr.tr h)) := by
  unfold ProverAspis.verifier.candidate.one_tx.first_fold_base
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base
    ProverAspis.verifier.candidate.one_tx.first_fold_base_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base_loop
  apply RevLiftOk.loop
  · intro ⟨iter, f⟩ _
    unfold ProverAspis.verifier.candidate.one_tx.first_fold_base_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base_loop.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok (), f)) rfl ⟨trivial, canon_array_eby4_rf f⟩
    | some lane =>
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize g lane hg); intro we _
        apply RevLiftOkWith.bind (RevLiftOk.slice_index_usize h lane hh); intro a ha
        apply RevLiftOkWith.bind (pa_push_e4_rev f we a ha); intro ⟨r, f1⟩ _
        cases r with
        | Ok u =>
            intro res hres
            simp! [HasTr.tr, mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch] at hres
            subst hres
            exact ⟨ControlFlow.cont (iter1, f1),
              by simp! [core.result.Result.Insts.CoreOpsTry.branch],
              rfl, trivial, canon_array_eby4_rf f1⟩
        | Err e =>
            intro res hres
            simp! [HasTr.tr, mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hres
            subst hres
            exact ⟨ControlFlow.done (core.result.Result.Err e, f1),
              by simp! [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from],
              by cases e <;> rfl, trivial, canon_array_eby4_rf f1⟩
  · exact ⟨trivial, canon_array_eby4_rf first⟩

theorem pa_first_fold_extension_rev
    (first : Array ProverAspis.fast_pairing.EbyKDot 4#usize)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (ext : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 3#usize)
    (hg : HasCanon.canon g) (hext : HasCanon.canon ext) :
    RevLiftOk (ProverAspis.verifier.candidate.one_tx.first_fold_extension first g ext)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension
        (HasTr.tr first) (HasTr.tr g) (HasTr.tr ext)) := by
  unfold ProverAspis.verifier.candidate.one_tx.first_fold_extension
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension
    ProverAspis.verifier.candidate.one_tx.first_fold_extension_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension_loop
  apply RevLiftOk.loop
  · intro ⟨iter, f⟩ _
    unfold ProverAspis.verifier.candidate.one_tx.first_fold_extension_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension_loop.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok (), f)) rfl ⟨trivial, canon_array_eby4_rf f⟩
    | some which =>
        apply RevLiftOkWith.bind_eq; intro idx
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize g idx hg); intro power _
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize ext which hext); intro a ha
        apply RevLiftOkWith.bind (pa_push_e4_rev f power a ha); intro ⟨r, f1⟩ _
        cases r with
        | Ok u =>
            intro res hres
            simp! [HasTr.tr, mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch] at hres
            subst hres
            exact ⟨ControlFlow.cont (iter1, f1),
              by simp! [core.result.Result.Insts.CoreOpsTry.branch],
              rfl, trivial, canon_array_eby4_rf f1⟩
        | Err e =>
            intro res hres
            simp! [HasTr.tr, mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hres
            subst hres
            exact ⟨ControlFlow.done (core.result.Result.Err e, f1),
              by simp! [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from],
              by cases e <;> rfl, trivial, canon_array_eby4_rf f1⟩
  · exact ⟨trivial, canon_array_eby4_rf first⟩

private theorem pa_scanned_k_eq_rf (q : Array U8 608#usize) (at_u : Usize) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k q at_u =
      mapRes trQM31 (ProverAspis.verifier.candidate.one_tx.scanned_k q at_u) := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k
    ProverAspis.verifier.candidate.one_tx.scanned_k
  have hcl : ∀ off : Usize,
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call q off =
      ProverAspis.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call q off := by
    intro off
    unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call
      ProverAspis.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call
    rfl
  simp only [hcl, Aeneas.Std.lift, bind_ok, mapRes_bind]
  congr 1; funext m; congr 1; funext m1; congr 1; funext m2; congr 1; funext m3
  simp only [mapRes_ok]; rfl

theorem pa_extension_lane_rev
    (openings : Slice U8)
    (circle : Slice (Array ProverAspis.aspis_core.field.QM31 4#usize))
    (which : Usize) (hcircle : HasCanon.canon circle) :
    RevLiftOk (ProverAspis.verifier.candidate.one_tx.extension_lane openings circle which)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane openings (HasTr.tr circle) which) := by
  unfold ProverAspis.verifier.candidate.one_tx.extension_lane
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane
  apply RevLiftOkWith.bind pa_kby_new_rev; intro kk _
  rw [← eq_compact_QUERIES]
  unfold ProverAspis.verifier.candidate.one_tx.extension_lane_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane_loop
  apply RevLiftOk.loop
  · intro ⟨iter, dots⟩ _
    unfold ProverAspis.verifier.candidate.one_tx.extension_lane_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane_loop.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none =>
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize dots 0#usize (canon_array_kby4_rf dots)); intro kk0 _
        apply RevLiftOkWith.bind (pa_kby_value_rev kk0); intro q0 hq0
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize dots 1#usize (canon_array_kby4_rf dots)); intro kk1 _
        apply RevLiftOkWith.bind (pa_kby_value_rev kk1); intro q1 hq1
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize dots 2#usize (canon_array_kby4_rf dots)); intro kk2 _
        apply RevLiftOkWith.bind (pa_kby_value_rev kk2); intro q2 hq2
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize dots 3#usize (canon_array_kby4_rf dots)); intro kk3 _
        apply RevLiftOkWith.bind (pa_kby_value_rev kk3); intro q3 hq3
        intro b hb
        cases ok_inj_l hb
        refine ⟨ControlFlow.done (core.result.Result.Ok (Array.make 4#usize [q0, q1, q2, q3])), rfl, rfl, ?_⟩
        intro x hx
        change x ∈ [q0, q1, q2, q3] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
    | some i =>
        rw [← eq_compact_OPENING]
        apply RevLiftOkWith.bind_eq; intro i1
        simp only [Aeneas.Std.lift, bind_ok]
        apply RevLiftOkWith.bind_eq; intro s
        apply RevLiftOkWith.bind_eq; intro r
        cases r with
        | Err e =>
            intro res hres
            simp! [core.result.Result.map_err,
              AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hres; subst hres
            exact ⟨ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse),
              by simp! [core.result.Result.map_err,
                ProverAspis.verifier.candidate.one_tx.extension_lane.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from],
              rfl, trivial⟩
        | Ok val =>
            simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            have hcl1 : ∀ s_u : Usize,
                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call which s_u =
                ProverAspis.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call which s_u := fun _ => rfl
            simp only [hcl1]
            apply RevLiftOkWith.bind_eq; intro i5
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_scanned_k_eq_rf val i5) (fun _ _ => trivial)); intro v0 _
            apply RevLiftOkWith.bind_eq; intro i6
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_scanned_k_eq_rf val i6) (fun _ _ => trivial)); intro v1 _
            apply RevLiftOkWith.bind_eq; intro i7
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_scanned_k_eq_rf val i7) (fun _ _ => trivial)); intro v2 _
            apply RevLiftOkWith.bind_eq; intro i8
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_scanned_k_eq_rf val i8) (fun _ _ => trivial)); intro v3 _
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_qm31_add_eq_x1 v0 v1) (fun _ _ => trivial)); intro u _
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_qm31_add_eq_x1 v2 v3) (fun _ _ => trivial)); intro w _
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_qm31_sub_eq_x1 v0 v1) (fun _ _ => trivial)); intro x _
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_qm31_sub_eq_x1 v3 v2) (fun _ _ => trivial)); intro y _
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_qm31_add_eq_x1 u w) (fun _ _ => trivial)); intro q _
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_qm31_add_eq_x1 x y) (fun _ _ => trivial)); intro q1 _
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_qm31_sub_eq_x1 u w) (fun _ _ => trivial)); intro q2 _
            apply RevLiftOkWith.bind (RevLiftOkWith.of_mapRes (pa_qm31_sub_eq_x1 x y) (fun _ _ => trivial)); intro q3 _
            apply RevLiftOkWith.bind (RevLiftOk.slice_index_usize circle i hcircle); intro a ha
            have hmk4_eq : Array.make 4#usize [trQM31 q, trQM31 q1, trQM31 q2, trQM31 q3] =
                HasTr.tr (Array.make 4#usize [q, q1, q2, q3]) := by
              apply array_ext_rf; simp [HasTr.tr, mapArray_val, Array.make]
            rw [hmk4_eq]
            apply RevLiftOkWith.bind (pa_push_k4_rev dots a (Array.make 4#usize [q, q1, q2, q3]) ha)
            intro ⟨r2, dots1⟩ _
            cases r2 with
            | Ok _ =>
                intro res hres
                simp! [HasTr.tr, mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch] at hres
                subst hres
                exact ⟨ControlFlow.cont (iter1, dots1),
                  by simp! [core.result.Result.Insts.CoreOpsTry.branch],
                  rfl, trivial, canon_array_kby4_rf dots1⟩
            | Err e =>
                intro res hres
                simp! [HasTr.tr, mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at hres
                subst hres
                exact ⟨ControlFlow.done (core.result.Result.Err e),
                  by simp! [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from],
                  by cases e <;> rfl, trivial⟩
  · exact ⟨trivial, canon_array_kby4_rf _⟩

/-! ## 4. PA Totality for `second_fold` -/

private def untrWideExact_rf (w : AspisX1.aspis_core.field.wide_exact.WideExact) :
    ProverAspis.aspis_core.field.wide_exact.WideExact :=
  ⟨untrQM31 w.c0, untrQM31 w.c1⟩

private theorem trWideExact_untrWideExact_rf (w : AspisX1.aspis_core.field.wide_exact.WideExact) :
    trWideExact (untrWideExact_rf w) = w := by
  cases w with | mk c0 c1 =>
    simp [trWideExact, untrWideExact_rf, trQM31_untrQM31]

private theorem untrWideExact_trWideExact_rf (w : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    untrWideExact_rf (trWideExact w) = w := by
  cases w with | mk c0 c1 =>
    simp [trWideExact, untrWideExact_rf, untrQM31_trQM31]

private def EDotInvPA (s : ProverAspis.fast_pairing.EbyKDot) (n : ℕ) (sum : AspisWideTower.WideExact) : Prop :=
  ∃ (a b c d e f g h : U64) (m : Usize),
    trEbyKDot s = ⟨dotState a b c d, dotState e f g h, m⟩ ∧
    m.val = n ∧
    rawChannelBound a b c d n ∧
    rawChannelBound e f g h n ∧
    (⟨absRaw a b c d, absRaw e f g h⟩ : AspisWideTower.WideExact) = sum

private theorem edotInvPA_zero :
    ∃ ek0 : ProverAspis.fast_pairing.EbyKDot,
      ProverAspis.fast_pairing.EbyKDot.new = ok ek0 ∧
      EDotInvPA ek0 0 0 := by
  obtain ⟨ek0, hek0⟩ : ∃ ek0, ProverAspis.fast_pairing.EbyKDot.new = ok ek0 := by
    refine ⟨⟨⟨Array.repeat 4#usize 0#u64⟩, ⟨Array.repeat 4#usize 0#u64⟩, 0#usize⟩, ?_⟩
    unfold ProverAspis.fast_pairing.EbyKDot.new ProverAspis.fast_pairing.canonical.Dot.new
    simp only [bind_ok]
  have ⟨hx1, _⟩ := pa_eby_new_lift ek0 hek0
  refine ⟨ek0, hek0, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#usize, ?_, rfl,
    by simp [rawChannelBound], by simp [rawChannelBound], rfl⟩
  have hzero : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.new =
      ok (⟨dotState 0#u64 0#u64 0#u64 0#u64, dotState 0#u64 0#u64 0#u64 0#u64, 0#usize⟩ :
        AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot) := by
    simp only [AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.new,
      AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.new, bind_ok]; rfl
  exact ok_inj_l (hx1.symm.trans hzero)

private theorem edotInvPA_push
    {s : ProverAspis.fast_pairing.EbyKDot} {n : ℕ} {sum : AspisWideTower.WideExact}
    (hinv : EDotInvPA s n sum) (hn : n + 1 ≤ 4096)
    (x : ProverAspis.aspis_core.field.wide_exact.WideExact) (y : ProverAspis.aspis_core.field.QM31)
    (hx : CanonWide x) (hy : PVQM31.CanonQM31 y) :
    ∃ s', ProverAspis.verifier.candidate.one_tx.push_e s x y = ok (.Ok (), s') ∧
      EDotInvPA s' (n + 1)
        (sum + absE (trWideExact x) * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (trQM31 y))) := by
  obtain ⟨a, b, c, d, e, f, g, h, m, htr, hm, hab, hef, hsum⟩ := hinv
  subst hm
  obtain ⟨a', b', c', d', e', f', g', h', m', hrun, hm', hab', hef', hsum'⟩ :=
    pairing_edot_run_refines [(trWideExact x, trQM31 y)]
      (by intro p hp; simp at hp; subst hp; exact ⟨hx, canonQM31_tr y hy⟩)
      a b c d e f g h m (by simpa using hn) hab hef
  simp only [eDotRun] at hrun
  obtain ⟨⟨r, s1_x1⟩, hpush_x1, hrun⟩ := res_bind_eq_ok hrun
  cases r with
  | Err _ => exact absurd hrun (fail_ne_ok_rf _ _)
  | Ok u =>
      cases u
      have hs1 : s1_x1 = ⟨dotState a' b' c' d', dotState e' f' g' h', m'⟩ := ok_inj_l hrun
      subst hs1
      have hpe_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e
          (trEbyKDot s) (trWideExact x) (trQM31 y) =
          ok (.Ok (), ⟨dotState a' b' c' d', dotState e' f' g' h', m'⟩) := by
        rw [htr]; unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e
        rw [hpush_x1, bind_ok]; rfl
      obtain ⟨⟨r_pa, s'_pa⟩, hpe_pa, hpair_eq, _⟩ := pa_push_e_rev s x y _ hpe_x1
      have hr_ok : r_pa = .Ok () := by
        have hfst := congrArg Prod.fst hpair_eq
        cases r_pa with
        | Ok u => cases u; rfl
        | Err _ => simp [HasTr.tr, mapCoreResult] at hfst
      subst hr_ok
      have hs_eq : trEbyKDot s'_pa = ⟨dotState a' b' c' d', dotState e' f' g' h', m'⟩ :=
        congrArg Prod.snd hpair_eq
      refine ⟨s'_pa, hpe_pa, a', b', c', d', e', f', g', h', m', hs_eq, by simpa using hm',
        by rw [← (by simpa using hm' : m'.val = m.val + 1)]; exact hab',
        by rw [← (by simpa using hm' : m'.val = m.val + 1)]; exact hef', ?_⟩
      rw [hsum', hsum]; simp [ePairingModelSum]

private theorem pa_second_fold_read_total (q : Slice U8) (hqlen : 800 ≤ q.val.length)
    (f : Fin 4 → AspisWideTower.WideExact)
    (hf : ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf q) k.val)) = some (f k)) :
    ∃ v_pa : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize,
      core.array.from_fn 4#usize
        ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact q = ok v_pa ∧
      ∀ k : Fin 4, CanonWide (v_pa.val[k.val]'(by simp)) := by
  have hcl_x1 : ∀ (j : Usize) (hj : j.val < 4),
      ∃ z, AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut q j =
          ok (z, q) ∧ AspisRefine.CanonE z := by
    intro j hj
    have hlen' : (finalSecondLeaf q).val.length = 128 := by
      simp only [finalSecondLeaf, Slice.from_val, List.slice_length]; rw [Nat.min_eq_right (by omega)]
    have hs := final_second_leaf_slice q hqlen
    simp only [core.slice.index.Slice.index] at hs
    obtain ⟨z, hz, cz, _⟩ := final_message_field_canonical (finalSecondLeaf q) j (by omega)
      (by rw [hlen']; omega) (f ⟨j.val, hj⟩) (hf ⟨j.val, hj⟩)
    exact ⟨z, by simp [AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut,
      core.slice.index.Slice.index, hs, hz], cz⟩
  have hcl_pa : ∀ (j : Usize) (hj : j.val < 4),
      ∃ w, ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut q j =
          ok (w, q) ∧ CanonWide w := by
    intro j hj
    obtain ⟨z, hz_x1, cz⟩ := hcl_x1 j hj
    have hpa : ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut q j =
        ok (untrWideExact_rf z, q) := by
      unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut at hz_x1
      unfold ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut
      obtain ⟨s, hs, hz_x1⟩ := res_bind_eq_ok hz_x1
      rw [hs, bind_ok]
      obtain ⟨w, hw, hz_x1⟩ := res_bind_eq_ok hz_x1
      have hwz : w = z := (Prod.mk.inj (ok_inj_l hz_x1)).1
      subst hwz
      have hw_pa : ProverAspis.weights.field s j = ok (untrWideExact_rf w) := by
        have hmap := pa_weights_field_eq_x1 s j
        rw [hmap] at hw
        obtain ⟨u, hu, heq⟩ := eq_ok_of_mapRes_ok hw
        have : u = untrWideExact_rf w := by rw [← heq]; exact (untrWideExact_trWideExact_rf u).symm
        subst this; exact hu
      rw [hw_pa, bind_ok]
    exact ⟨untrWideExact_rf z, hpa, by rw [canonWide_iff_canonE_tr, trWideExact_untrWideExact_rf]; exact cz⟩
  have hspec := core.array.from_fn.spec_stateless 4#usize
    ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact q
    (post := fun _ v => CanonWide v.1 ∧ v.2 = q)
    (by
      intro i hi
      obtain ⟨w, hw, cw⟩ := hcl_pa i hi
      change WP.spec (ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut q i) _
      rw [hw]; exact (WP.spec_ok _).mpr ⟨cw, rfl⟩)
    (by intro _ _ hv; exact hv.2)
  obtain ⟨v_pa, hv_pa, hget⟩ := wp_to_ok_l hspec
  exact ⟨v_pa, hv_pa, fun k => (hget k.val (by simp)).1⟩

private theorem pa_second_fold_loop_total
    (openings : Slice U8) (queries : Array U32 22#usize)
    (hlen : 18304 ≤ openings.val.length)
    (hsec : ∀ j : Fin 22, ∀ k : Fin 4, ∃ f : AspisWideTower.WideExact,
      AspisR1.FoldedLeafCodec.decodeWide
        (codecModelBytes (finalMessageCell (finalSecondLeaf (AspisRefine.Parser.byteSlice openings (j.val * 832) 832)) k.val)) = some f)
    (geometry : ProverAspis.verifier.QueryGeometry)
    (c_pa : ProverAspis.verifier.candidate.one_tx.Coefficients)
    (c_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (hrel : CoeffsRel geometry c_pa c_x1) :
    ∀ (rem : ℕ) (start : Usize)
      (sec_pa : Array ProverAspis.fast_pairing.EbyKDot 4#usize)
      (right_pa : ProverAspis.fast_pairing.EbyKDot)
      (sum0 sum1 sum2 sum3 sumr : AspisWideTower.WideExact),
      22 - start.val = rem → start.val ≤ 22 →
      EDotInvPA (sec_pa.val[0]'(by simp)) start.val sum0 →
      EDotInvPA (sec_pa.val[1]'(by simp)) (2 * start.val) sum1 →
      EDotInvPA (sec_pa.val[2]'(by simp)) start.val sum2 →
      EDotInvPA (sec_pa.val[3]'(by simp)) (2 * start.val) sum3 →
      EDotInvPA right_pa start.val sumr →
      ∃ sec_out right_out,
        ProverAspis.verifier.candidate.one_tx.second_fold_loop
          { start := start, «end» := ProverAspis.compact.QUERIES } openings queries c_pa sec_pa right_pa =
          ok (.Ok (), sec_out, right_out) := by
  intro rem
  induction rem with
  | zero =>
      intro start sec_pa right_pa _ _ _ _ _ hrem hle _ _ _ _ _
      have hs22 : start.val = 22 := by omega
      have hQ_pa : ProverAspis.compact.QUERIES = 22#usize := by unfold ProverAspis.compact.QUERIES; rfl
      have hnone := AspisRefine.Parser.range_next_none { start := start, «end» := 22#usize } (by simp [hs22])
      refine ⟨sec_pa, right_pa, ?_⟩
      unfold ProverAspis.verifier.candidate.one_tx.second_fold_loop
      rw [hQ_pa, loop_step_rf]
      simp! [ProverAspis.verifier.candidate.one_tx.second_fold_loop.body, hnone]
  | succ rem ih =>
      intro start sec_pa right_pa sum0 sum1 sum2 sum3 sumr hrem hle h0 h1 h2 h3 hr
      have hlt : start.val < 22 := by omega
      let i0 : Fin 22 := ⟨start.val, hlt⟩
      have hQ_pa : ProverAspis.compact.QUERIES = 22#usize := by unfold ProverAspis.compact.QUERIES; rfl
      obtain ⟨iter1, hnext, hit1_s, hit1_e⟩ :=
        AspisRefine.Parser.range_next_some { start := start, «end» := 22#usize } (by simpa using hlt)
      have hit1_pa : iter1 = { start := iter1.start, «end» := ProverAspis.compact.QUERIES } := by
        rcases iter1 with ⟨s1, e1⟩; dsimp only at hit1_e; subst hit1_e; rw [hQ_pa]
      have hOP : ProverAspis.compact.OPENING = ok 832#usize := by
        rw [eq_compact_OPENING]; exact AspisRefine.Parser.opening_bytes
      have hm1 : (Usize.wrapping_mul start 832#usize).val = start.val * 832 := by
        apply geometry_small_mul; change start.val * 832 < 4294967296; omega
      have ha1 : (Usize.wrapping_add start 1#usize).val = start.val + 1 := by
        rw [geometry_small_add]; rfl; change start.val + 1 < 4294967296; omega
      have hm2 : (Usize.wrapping_mul (Usize.wrapping_add start 1#usize) 832#usize).val = (start.val + 1) * 832 := by
        have h := geometry_small_mul (Usize.wrapping_add start 1#usize) 832#usize
          (by rw [ha1]; change (start.val + 1) * 832 < 4294967296; omega)
        rwa [ha1] at h
      have hq_ok : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
          { start := Usize.wrapping_mul start 832#usize, «end» := Usize.wrapping_mul (Usize.wrapping_add start 1#usize) 832#usize } =
          ok (AspisRefine.Parser.byteSlice openings (i0.val * 832) 832) := by
        unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
          core.slice.index.SliceIndexRangeUsizeSlice.index
        dsimp only
        have hcond : Usize.wrapping_mul start 832#usize ≤ Usize.wrapping_mul (Usize.wrapping_add start 1#usize) 832#usize ∧
            (Usize.wrapping_mul (Usize.wrapping_add start 1#usize) 832#usize).val ≤ openings.length := by
          refine ⟨?_, ?_⟩
          · change (Usize.wrapping_mul _ _).val ≤ (Usize.wrapping_mul _ _).val; rw [hm1, hm2]; omega
          · rw [hm2, Slice.length]; omega
        simp only [hcond, and_self, ↓reduceIte]
        congr 1; apply slice_ext_rf
        simp only [Slice.from_val, AspisRefine.Parser.byteSlice, hm1, hm2, List.slice, i0]
        have hsub832 : (start.val + 1) * 832 - start.val * 832 = 832 := by omega
        rw [hsub832]
      let q := AspisRefine.Parser.byteSlice openings (i0.val * 832) 832
      have hqlen : 800 ≤ q.val.length := by
        have : q.val.length = 832 := by
          simp [q, AspisRefine.Parser.byteSlice, Slice.from_val, i0]; omega
        omega
      let f_i : Fin 4 → AspisWideTower.WideExact := fun k => Classical.choose (hsec i0 k)
      have hf_i : ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
          (codecModelBytes (finalMessageCell (finalSecondLeaf q) k.val)) = some (f_i k) :=
        fun k => Classical.choose_spec (hsec i0 k)
      obtain ⟨v_pa, hv_pa, cv_pa⟩ := pa_second_fold_read_total q hqlen f_i hf_i
      have hv0 : Array.index_usize v_pa 0#usize = ok (v_pa.val[0]'(by simp)) := by simp [Array.index_usize]
      have hv1 : Array.index_usize v_pa 1#usize = ok (v_pa.val[1]'(by simp)) := by simp [Array.index_usize]
      have hv2 : Array.index_usize v_pa 2#usize = ok (v_pa.val[2]'(by simp)) := by simp [Array.index_usize]
      have hv3 : Array.index_usize v_pa 3#usize = ok (v_pa.val[3]'(by simp)) := by simp [Array.index_usize]
      obtain ⟨u_x1, hu_x1, _, _⟩ := wide_add_refines (trWideExact (v_pa.val[0]'(by simp))) (trWideExact (v_pa.val[1]'(by simp))) (cv_pa 0) (cv_pa 1)
      obtain ⟨u_pa, hu_pa, _, cu_pa⟩ := wide_add_rev _ _ (cv_pa 0) (cv_pa 1) u_x1 hu_x1
      obtain ⟨w_x1, hw_x1, _, _⟩ := wide_add_refines (trWideExact (v_pa.val[2]'(by simp))) (trWideExact (v_pa.val[3]'(by simp))) (cv_pa 2) (cv_pa 3)
      obtain ⟨w_pa, hw_pa, _, cw_pa⟩ := wide_add_rev _ _ (cv_pa 2) (cv_pa 3) w_x1 hw_x1
      obtain ⟨d1_x1, hd1_x1, _, _⟩ := wide_sub_refines (trWideExact (v_pa.val[0]'(by simp))) (trWideExact (v_pa.val[1]'(by simp))) (cv_pa 0) (cv_pa 1)
      obtain ⟨d1_pa, hd1_pa, _, cd1_pa⟩ := wide_sub_rev _ _ (cv_pa 0) (cv_pa 1) d1_x1 hd1_x1
      obtain ⟨d2_x1, hd2_x1, _, _⟩ := wide_sub_refines (trWideExact (v_pa.val[3]'(by simp))) (trWideExact (v_pa.val[2]'(by simp))) (cv_pa 3) (cv_pa 2)
      obtain ⟨d2_pa, hd2_pa, _, cd2_pa⟩ := wide_sub_rev _ _ (cv_pa 3) (cv_pa 2) d2_x1 hd2_x1
      obtain ⟨uw_add_x1, huw_add_x1, _, _⟩ := wide_add_refines (trWideExact u_pa) (trWideExact w_pa) cu_pa cw_pa
      obtain ⟨we4_pa, hwe4_pa, _, cwe4_pa⟩ := wide_add_rev _ _ cu_pa cw_pa uw_add_x1 huw_add_x1
      obtain ⟨uw_sub_x1, huw_sub_x1, _, _⟩ := wide_sub_refines (trWideExact u_pa) (trWideExact w_pa) cu_pa cw_pa
      obtain ⟨we5_pa, hwe5_pa, _, cwe5_pa⟩ := wide_sub_rev _ _ cu_pa cw_pa uw_sub_x1 huw_sub_x1
      have hcirc_pa_len : start.val < c_pa.circle.val.length := by have := hrel.1; omega
      have hline_pa_len : start.val < c_pa.line.val.length := by have := hrel.2.1; omega
      have hrho_pa_len : start.val < c_pa.rho.val.length := by have := hrel.2.2.1; omega
      have hline_x1_len : start.val < c_x1.line.val.length := by have := hrel.2.2.2.2.2.1; omega
      have hrel_i := hrel.2.2.2.2.2.2 i0 hcirc_pa_len hline_pa_len hrho_pa_len hline_x1_len
      obtain ⟨_, hrho_pa_c, hl_pa_c, _⟩ := hrel_i
      have hl_idx := vec_index_usize_ok_rf c_pa.line start hline_pa_len
      let l_pa := c_pa.line.val[start.val]'hline_pa_len
      have hl0 : Array.index_usize l_pa 0#usize = ok (l_pa.val[0]'(by simp)) := by simp [Array.index_usize]
      have hl1 : Array.index_usize l_pa 1#usize = ok (l_pa.val[1]'(by simp)) := by simp [Array.index_usize]
      have hl2 : Array.index_usize l_pa 2#usize = ok (l_pa.val[2]'(by simp)) := by simp [Array.index_usize]
      have hl3 : Array.index_usize l_pa 3#usize = ok (l_pa.val[3]'(by simp)) := by simp [Array.index_usize]
      have hl4 : Array.index_usize l_pa 4#usize = ok (l_pa.val[4]'(by simp)) := by simp [Array.index_usize]
      have hl5 : Array.index_usize l_pa 5#usize = ok (l_pa.val[5]'(by simp)) := by simp [Array.index_usize]
      obtain ⟨ek1_pa, hpe0, h0'⟩ := edotInvPA_push h0 (by omega) we4_pa (l_pa.val[0]'(by simp)) cwe4_pa (hl_pa_c ⟨0, by decide⟩)
      obtain ⟨ek3_pa, hpe1a, h1a'⟩ := edotInvPA_push h1 (by omega) d1_pa (l_pa.val[1]'(by simp)) cd1_pa (hl_pa_c ⟨1, by decide⟩)
      obtain ⟨ek5_pa, hpe1b, h1b'⟩ := edotInvPA_push h1a' (by omega) d2_pa (l_pa.val[2]'(by simp)) cd2_pa (hl_pa_c ⟨2, by decide⟩)
      obtain ⟨ek7_pa, hpe2, h2'⟩ := edotInvPA_push h2 (by omega) we5_pa (l_pa.val[3]'(by simp)) cwe5_pa (hl_pa_c ⟨3, by decide⟩)
      obtain ⟨ek9_pa, hpe3a, h3a'⟩ := edotInvPA_push h3 (by omega) d1_pa (l_pa.val[4]'(by simp)) cd1_pa (hl_pa_c ⟨4, by decide⟩)
      obtain ⟨ek11_pa, hpe3b, h3b'⟩ := edotInvPA_push h3a' (by omega) d2_pa (l_pa.val[5]'(by simp)) cd2_pa (hl_pa_c ⟨5, by decide⟩)
      have hqi_ok : Array.index_usize queries start = ok (queries.val[start.val]'(by simp; omega)) := by
        unfold Array.index_usize; simp [hlt]
      obtain ⟨bit_u, hrem_ok, hbit_eq⟩ := wp_to_ok_l
        (UScalar.rem_spec (x := UScalar.cast UScalarTy.Usize (queries.val[start.val]'(by simp; omega)))
          (y := 4#usize) (by show (4#usize).val ≠ 0; simp))
      have hbit_val : bit_u.val < 4 := by
        rw [hbit_eq, show (4#usize).val = 4 from rfl]; exact Nat.mod_lt _ (by decide)
      have hvb_ok : Array.index_usize v_pa bit_u = ok (v_pa.val[bit_u.val]'(by simp; omega)) := by
        unfold Array.index_usize; simp [hbit_val]
      have hrho_idx := vec_index_usize_ok_rf c_pa.rho start hrho_pa_len
      obtain ⟨right1_pa, hper, hr'⟩ := edotInvPA_push hr (by omega)
        (v_pa.val[bit_u.val]'(by simp; omega)) (c_pa.rho.val[start.val]'hrho_pa_len)
        (cv_pa ⟨bit_u.val, hbit_val⟩) hrho_pa_c
      let sec1 := sec_pa.set 0#usize ek1_pa
      let sec2 := sec1.set 1#usize ek3_pa
      let sec3 := sec2.set 1#usize ek5_pa
      let sec4 := sec3.set 2#usize ek7_pa
      let sec5 := sec4.set 3#usize ek9_pa
      let sec6 := sec5.set 3#usize ek11_pa
      have hmut0 := array_index_mut_ok_rf sec_pa 0#usize (by decide)
      have hmut1a := array_index_mut_ok_rf sec1 1#usize (by decide)
      have hmut1b := array_index_mut_ok_rf sec2 1#usize (by decide)
      have hmut2 := array_index_mut_ok_rf sec3 2#usize (by decide)
      have hmut3a := array_index_mut_ok_rf sec4 3#usize (by decide)
      have hmut3b := array_index_mut_ok_rf sec5 3#usize (by decide)
      have hget0 : sec_pa.val[(0#usize).val]'(by simp) = sec_pa.val[0]'(by simp) := rfl
      have hget1a : sec1.val[(1#usize).val]'(by simp) = sec_pa.val[1]'(by simp) := by simp [sec1]
      have hget1b : sec2.val[(1#usize).val]'(by simp) = ek3_pa := by simp [sec2]
      have hget2 : sec3.val[(2#usize).val]'(by simp) = sec_pa.val[2]'(by simp) := by simp [sec3, sec2, sec1]
      have hget3a : sec4.val[(3#usize).val]'(by simp) = sec_pa.val[3]'(by simp) := by simp [sec4, sec3, sec2, sec1]
      have hget3b : sec5.val[(3#usize).val]'(by simp) = ek9_pa := by simp [sec5]
      have hs6_0 : sec6.val[0]'(by simp) = ek1_pa := by simp [sec6, sec5, sec4, sec3, sec2, sec1]
      have hs6_1 : sec6.val[1]'(by simp) = ek5_pa := by simp [sec6, sec5, sec4, sec3, sec2, sec1]
      have hs6_2 : sec6.val[2]'(by simp) = ek7_pa := by simp [sec6, sec5, sec4, sec3, sec2, sec1]
      have hs6_3 : sec6.val[3]'(by simp) = ek11_pa := by simp [sec6, sec5, sec4, sec3, sec2, sec1]
      dsimp only at hit1_s
      obtain ⟨sec_out, right_out, hrec⟩ := ih iter1.start sec6 right1_pa _ _ _ _ _
        (by omega) (by omega)
        (by rw [hs6_0, hit1_s]; exact h0')
        (by rw [hs6_1, hit1_s, Nat.mul_add, Nat.mul_one]; exact h1b')
        (by rw [hs6_2, hit1_s]; exact h2')
        (by rw [hs6_3, hit1_s, Nat.mul_add, Nat.mul_one]; exact h3b')
        (by rw [hit1_s]; exact hr')
      refine ⟨sec_out, right_out, ?_⟩
      unfold ProverAspis.verifier.candidate.one_tx.second_fold_loop
      rw [hQ_pa, loop_step_rf]; dsimp only
      have hbody : ProverAspis.verifier.candidate.one_tx.second_fold_loop.body openings queries c_pa
          { start := start, «end» := 22#usize } sec_pa right_pa =
          ok (.cont (iter1, sec6, right1_pa)) := by
        unfold ProverAspis.verifier.candidate.one_tx.second_fold_loop.body
        simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl] at hu_pa hw_pa hd1_pa hd2_pa
        dsimp only [q, l_pa, sec1, sec2, sec3, sec4, sec5, sec6] at hq_ok hv_pa hl_idx hl0 hl1 hl2 hl3 hl4 hl5 hpe0 hpe1a hpe1b hpe2 hpe3a hpe3b hvb_ok hmut0 hmut1a hmut1b hmut2 hmut3a hmut3b hget0 hget1a hget1b hget2 hget3a hget3b ⊢
        simp! only [hnext, hOP, Aeneas.Std.lift, hq_ok, hv_pa, hv0, hv1, hv2, hv3,
          hu_pa, hw_pa, hd1_pa, hd2_pa, hl_idx, hmut0, hget0, hwe4_pa, hl0, hpe0,
          hmut1a, hget1a, hl1, hpe1a, hmut1b, hget1b, hl2, hpe1b,
          hmut2, hget2, hwe5_pa, hl3, hpe2,
          hmut3a, hget3a, hl4, hpe3a, hmut3b, hget3b, hl5, hpe3b,
          hqi_ok, hrem_ok, hvb_ok, hrho_idx, hper, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [hbody, bind_ok, hit1_pa]
      exact hrec

private theorem pa_second_fold_total
    (openings : Slice U8) (queries : Array U32 22#usize)
    (hlen : 18304 ≤ openings.val.length)
    (hsec : ∀ j : Fin 22, ∀ k : Fin 4, ∃ f : AspisWideTower.WideExact,
      AspisR1.FoldedLeafCodec.decodeWide
        (codecModelBytes (finalMessageCell (finalSecondLeaf (AspisRefine.Parser.byteSlice openings (j.val * 832) 832)) k.val)) = some f)
    (geometry : ProverAspis.verifier.QueryGeometry)
    (c_pa : ProverAspis.verifier.candidate.one_tx.Coefficients)
    (c_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (hrel : CoeffsRel geometry c_pa c_x1)
    (ek0 : ProverAspis.fast_pairing.EbyKDot)
    (hek0 : ProverAspis.fast_pairing.EbyKDot.new = ok ek0) :
    ∃ sec_pa right_pa,
      ProverAspis.verifier.candidate.one_tx.second_fold openings queries c_pa geometry
        (Array.make 4#usize [ek0, ek0, ek0, ek0]) ek0 =
        ok (.Ok (), sec_pa, right_pa) := by
  obtain ⟨ek0', hek0', hinv0⟩ := edotInvPA_zero
  have heq : ek0 = ek0' := ok_inj_l (hek0.symm.trans hek0')
  subst heq
  unfold ProverAspis.verifier.candidate.one_tx.second_fold
  exact pa_second_fold_loop_total openings queries hlen hsec geometry c_pa c_x1 hrel
    22 0#usize (Array.make 4#usize [ek0, ek0, ek0, ek0]) ek0 0 0 0 0 0 rfl (by decide)
    (by simpa [Array.make] using hinv0)
    (by simpa [Array.make] using hinv0)
    (by simpa [Array.make] using hinv0)
    (by simpa [Array.make] using hinv0)
    hinv0

/-! ## 5. Main Stage 5 Reverse Theorem (`x1_fold_sums_ok_implies_pa`) -/

theorem x1_fold_sums_ok_implies_pa
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : ProverAspis.aspis_core.field.QM31) (hrho : PVQM31.CanonQM31 rho)
    (alpha : Array ProverAspis.aspis_core.field.wide_exact.WideExact 2#usize) (halpha : HasCanon.canon alpha)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize) (hg : HasCanon.canon g)
    (geometry : ProverAspis.verifier.QueryGeometry) (hgeom : CanonQueryGeometryFull geometry)
    (hlen : 18304 ≤ openings.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)))
    (hsec : ∀ j : Fin 22, ∀ k : Fin 4, ∃ f : AspisWideTower.WideExact,
      AspisR1.FoldedLeafCodec.decodeWide
        (codecModelBytes (finalMessageCell (finalSecondLeaf (AspisRefine.Parser.byteSlice openings (j.val * 832) 832)) k.val)) = some f)
    (val2_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.FoldSums)
    (hx1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums openings queries
      (trQM31 rho) (mapArray trWideExact alpha) (mapArray trWideExact g)
      (trQueryGeometry geometry) AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
      ok (.Ok val2_x1)) :
    ∃ val2_pa : ProverAspis.verifier.candidate.one_tx.FoldSums,
      ProverAspis.verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry
        ProverAspis.verifier.candidate.one_tx.Hook.NONE = ok (.Ok val2_pa) ∧
      trFoldSums val2_pa = val2_x1 ∧
      CanonWide val2_pa.rhs2 := by
  have hx1_copy := hx1
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums at hx1
  rw [← eq_compact_OPENING, ← eq_compact_QUERIES] at hx1
  obtain ⟨i1, hi1, hx1⟩ := res_bind_eq_ok hx1
  simp only [Aeneas.Std.lift, bind_ok] at hx1
  split at hx1
  · cases ok_inj_l hx1
  rename_i hlen_eq
  -- 1. PA `coefficients` total → matches X1 `c_x1` via `pa_coefficients_ok_implies_x1`
  obtain ⟨c_pa, hcoeffs_pa⟩ := pa_coefficients_total hResPA hSmallPA rho hrho geometry hgeom
  obtain ⟨c_x1, hcoeffs_x1, hrel⟩ :=
    pa_coefficients_ok_implies_x1 hResPA hResX1 hSmallX1 rho hrho geometry hgeom c_pa hcoeffs_pa
  rw [hcoeffs_x1, bind_ok] at hx1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note] at hx1
  -- 2. `EbyKDot.new`
  obtain ⟨ek0_x1, hek0_x1, hx1⟩ := res_bind_eq_ok hx1
  obtain ⟨ek0_pa, hek0_pa, hek0_tr, _⟩ := pa_eby_new_rev ek0_x1 hek0_x1
  have hek0_eq : trEbyKDot ek0_pa = ek0_x1 := hek0_tr
  subst hek0_eq
  -- 3. PA `fold_sums_loop` total → matches X1 `base_lanes_tight`
  have hcircle_pa_len : 22 ≤ c_pa.circle.val.length := by have := hrel.1; omega
  have hcircle_x1_len : 22 ≤ c_x1.circle.val.length := by
    rw [hrel.2.2.2.1, List.length_map]; exact hcircle_pa_len
  have hcc_pa : ∀ j : Fin 22, ∀ k : Fin 4,
      PVQM31.CanonQM31 ((c_pa.circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle_pa_len)).val[k.val]'(by simp)) := by
    intro j k
    have hrel_j := hrel.2.2.2.2.2.2 j
      (by have := hrel.1; omega) (by have := hrel.2.1; omega)
      (by have := hrel.2.2.1; omega) (by have := hrel.2.2.2.2.2.1; omega)
    exact hrel_j.1 k
  have hcx_deref : (alloc.vec.Vec.deref c_x1.circle).val = c_pa.circle.val.map (mapArray trQM31) := by
    unfold alloc.vec.Vec.deref; rw [Slice.from_val]; exact hrel.2.2.2.1
  obtain ⟨h1_pa, hloop_pa⟩ := pa_fold_sums_loop_total openings c_pa (alloc.vec.Vec.deref c_x1.circle)
    hcx_deref (Nat.le_trans (by decide) hlen) hcircle_pa_len
    (by rw [hcx_deref, List.length_map]; exact hcircle_pa_len) scan hcc_pa
    26 0#usize (Array.repeat 26#usize (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO))
    rfl (by decide)
  obtain ⟨_, hh1_canon, out_x1, htight_x1, hout_deref⟩ :=
    pa_fold_sums_loop_eq_x1_base_lanes_tight hResX1 hSmallX1 openings geometry c_pa c_x1 hrel
      (Nat.le_trans (by decide) hlen) scan
      (Array.repeat 26#usize (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO))
      c_pa h1_pa hloop_pa
  rw [htight_x1, bind_ok] at hx1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hx1
  -- 4. `first_fold_base` (0-diff reverse)
  have hh1_slice_canon : HasCanon.canon (Array.to_slice h1_pa) := by
    intro x hx; exact hh1_canon x (by simpa [Array.to_slice, Slice.from_val] using hx)
  have hmk4_ek : ∀ (hpf : [trEbyKDot ek0_pa, trEbyKDot ek0_pa, trEbyKDot ek0_pa, trEbyKDot ek0_pa].length = (4#usize).val),
      Array.make 4#usize [trEbyKDot ek0_pa, trEbyKDot ek0_pa, trEbyKDot ek0_pa, trEbyKDot ek0_pa] hpf =
      HasTr.tr (Array.make 4#usize [ek0_pa, ek0_pa, ek0_pa, ek0_pa]) := by
    intro _; apply array_ext_rf; simp [HasTr.tr, mapArray_val, Array.make]
  rw [hout_deref, hmk4_ek] at hx1
  obtain ⟨⟨r1_x1, first_x1⟩, hfb_x1, hx1⟩ := res_bind_eq_ok hx1
  cases r1_x1 with
  | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hx1
  | Ok u =>
      cases u
      obtain ⟨⟨r1_pa, first_pa⟩, hfb_pa, hfb_tr, _⟩ :=
        pa_first_fold_base_rev (Array.make 4#usize [ek0_pa, ek0_pa, ek0_pa, ek0_pa]) g (Array.to_slice h1_pa)
          hg hh1_slice_canon (.Ok (), first_x1) hfb_x1
      have hr1_ok : r1_pa = .Ok () := by
        have hfst := congrArg Prod.fst hfb_tr
        cases r1_pa with
        | Ok u => cases u; rfl
        | Err _ => simp [HasTr.tr, mapCoreResult] at hfst
      subst hr1_ok
      have hfirst_eq : mapArray trEbyKDot first_pa = first_x1 := congrArg Prod.snd hfb_tr
      subst hfirst_eq
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hx1
      -- 5. `extension_lane` 0, 1, 2 (0-diff reverse)
      have hcirc_canon : HasCanon.canon (alloc.vec.Vec.deref c_pa.circle) := by
        intro row hrow
        have hd_pa : (alloc.vec.Vec.deref c_pa.circle).val = c_pa.circle.val := by
          unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
        rw [hd_pa] at hrow
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hrow
        have hidx22 : idx < 22 := by have := hrel.1; omega
        intro q hq
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
        exact hcc_pa ⟨idx, hidx22⟩ ⟨k, by simpa using hk⟩
      have hderef_tr : alloc.vec.Vec.deref c_x1.circle = HasTr.tr (alloc.vec.Vec.deref c_pa.circle) := by
        apply slice_ext_rf
        rw [hcx_deref]
        change c_pa.circle.val.map (mapArray trQM31) = (mapSlice (mapArray trQM31) (alloc.vec.Vec.deref c_pa.circle)).val
        rw [mapSlice_val]; unfold alloc.vec.Vec.deref; rw [Slice.from_val]
      rw [hderef_tr] at hx1
      obtain ⟨r2_x1, hext0_x1, hx1⟩ := res_bind_eq_ok hx1
      cases r2_x1 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at hx1
      | Ok val1_x1 =>
        obtain ⟨r2_pa, hext0_pa, hr2_tr, hr2_c⟩ :=
          pa_extension_lane_rev openings (alloc.vec.Vec.deref c_pa.circle) 0#usize hcirc_canon (.Ok val1_x1) hext0_x1
        cases r2_pa with
        | Err _ => simp [HasTr.tr, mapCoreResult] at hr2_tr
        | Ok val1_pa =>
          have hval1_eq : mapArray trQM31 val1_pa = val1_x1 := by
            simp [HasTr.tr, mapCoreResult] at hr2_tr; exact hr2_tr
          subst hval1_eq
          simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hx1
          obtain ⟨r3_x1, hext1_x1, hx1⟩ := res_bind_eq_ok hx1
          cases r3_x1 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at hx1
          | Ok val2_x1e =>
            obtain ⟨r3_pa, hext1_pa, hr3_tr, hr3_c⟩ :=
              pa_extension_lane_rev openings (alloc.vec.Vec.deref c_pa.circle) 1#usize hcirc_canon (.Ok val2_x1e) hext1_x1
            cases r3_pa with
            | Err _ => simp [HasTr.tr, mapCoreResult] at hr3_tr
            | Ok val2_pae =>
              have hval2_eq : mapArray trQM31 val2_pae = val2_x1e := by
                simp [HasTr.tr, mapCoreResult] at hr3_tr; exact hr3_tr
              subst hval2_eq
              simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hx1
              obtain ⟨r4_x1, hext2_x1, hx1⟩ := res_bind_eq_ok hx1
              cases r4_x1 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at hx1
              | Ok val3_x1e =>
                obtain ⟨r4_pa, hext2_pa, hr4_tr, hr4_c⟩ :=
                  pa_extension_lane_rev openings (alloc.vec.Vec.deref c_pa.circle) 2#usize hcirc_canon (.Ok val3_x1e) hext2_x1
                cases r4_pa with
                | Err _ => simp [HasTr.tr, mapCoreResult] at hr4_tr
                | Ok val3_pae =>
                  have hval3_eq : mapArray trQM31 val3_pae = val3_x1e := by
                    simp [HasTr.tr, mapCoreResult] at hr4_tr; exact hr4_tr
                  subst hval3_eq
                  simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hx1
                  -- 6. `first_fold_extension` (0-diff reverse)
                  have hmk3_eq : ∀ (hpf : [mapArray trQM31 val1_pa, mapArray trQM31 val2_pae, mapArray trQM31 val3_pae].length = (3#usize).val),
                      Array.make 3#usize [mapArray trQM31 val1_pa, mapArray trQM31 val2_pae, mapArray trQM31 val3_pae] hpf =
                      HasTr.tr (Array.make 3#usize [val1_pa, val2_pae, val3_pae]) := by
                    intro _; apply array_ext_rf; simp [HasTr.tr, mapArray_val, Array.make]
                  have hmk3_c : HasCanon.canon (Array.make 3#usize [val1_pa, val2_pae, val3_pae]) := by
                    intro x hx; change x ∈ [val1_pa, val2_pae, val3_pae] at hx
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl <;> assumption
                  rw [hmk3_eq] at hx1
                  obtain ⟨⟨r5_x1, first1_x1⟩, hfe_x1, hx1⟩ := res_bind_eq_ok hx1
                  cases r5_x1 with
                  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at hx1
                  | Ok u =>
                    cases u
                    obtain ⟨⟨r5_pa, first1_pa⟩, hfe_pa, hfe_tr, _⟩ :=
                      pa_first_fold_extension_rev first_pa g (Array.make 3#usize [val1_pa, val2_pae, val3_pae])
                        hg hmk3_c (.Ok (), first1_x1) hfe_x1
                    have hr5_ok : r5_pa = .Ok () := by
                      have hfst := congrArg Prod.fst hfe_tr
                      cases r5_pa with
                      | Ok u => cases u; rfl
                      | Err _ => simp [HasTr.tr, mapCoreResult] at hfst
                    subst hr5_ok
                    have hfirst1_eq : mapArray trEbyKDot first1_pa = first1_x1 := congrArg Prod.snd hfe_tr
                    subst hfirst1_eq
                    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hx1
                    -- 7. `alpha[0]`, `finish_e4 first1`, `cubic` → `lhs1`
                    obtain ⟨we_a0_x1, hwe_a0_x1, hx1⟩ := res_bind_eq_ok hx1
                    obtain ⟨we_a0_pa, hwe_a0_pa, hwe_a0_tr, hwe_a0_c⟩ :=
                      RevLiftOk.array_index_usize alpha 0#usize halpha we_a0_x1 hwe_a0_x1
                    have hwe_a0_eq : trWideExact we_a0_pa = we_a0_x1 := hwe_a0_tr
                    subst hwe_a0_eq
                    obtain ⟨a1_x1, ha1_x1, hx1⟩ := res_bind_eq_ok hx1
                    obtain ⟨a1_pa, ha1_pa, ha1_tr, ha1_c⟩ := pa_finish_e4_rev first1_pa a1_x1 ha1_x1
                    have ha1_eq : mapArray trWideExact a1_pa = a1_x1 := ha1_tr
                    subst ha1_eq
                    obtain ⟨lhs1_x1, hlhs1_x1, hx1⟩ := res_bind_eq_ok hx1
                    obtain ⟨lhs1_pa, hlhs1_pa, hlhs1_tr, _⟩ :=
                      pa_cubic_rev we_a0_pa a1_pa hwe_a0_c ha1_c lhs1_x1 hlhs1_x1
                    -- 8. PA `second_fold` total → matches X1 `second_fold` via `pa_second_fold_finish_eq_x1`
                    obtain ⟨sec_pa, right_pa, hsf_pa⟩ :=
                      pa_second_fold_total openings queries hlen hsec geometry c_pa c_x1 hrel ek0_pa hek0_pa
                    obtain ⟨sec_x1, hsf_x1, hfin_sf⟩ :=
                      pa_second_fold_finish_eq_x1 openings queries hlen hsec geometry hgeom c_pa c_x1 hrel ek0_pa hek0_pa sec_pa right_pa hsf_pa
                    have hmk_ek_eq : HasTr.tr (Array.make 4#usize [ek0_pa, ek0_pa, ek0_pa, ek0_pa]) =
                        Array.make 4#usize [trEbyKDot ek0_pa, trEbyKDot ek0_pa, trEbyKDot ek0_pa, trEbyKDot ek0_pa] :=
                      array_ext_rf rfl
                    rw [hmk_ek_eq, hsf_x1, bind_ok] at hx1
                    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hx1
                    obtain ⟨we_a1_x1, hwe_a1_x1, hx1⟩ := res_bind_eq_ok hx1
                    obtain ⟨we_a1_pa, hwe_a1_pa, hwe_a1_tr, hwe_a1_c⟩ :=
                      RevLiftOk.array_index_usize alpha 1#usize halpha we_a1_x1 hwe_a1_x1
                    have hwe_a1_eq : trWideExact we_a1_pa = we_a1_x1 := hwe_a1_tr
                    subst hwe_a1_eq
                    obtain ⟨a2_x1, ha2_x1, hx1⟩ := res_bind_eq_ok hx1
                    -- PA `finish_e4 sec_pa` exists because every `EbyKDot.value` is total (via `pairing_edot_finish_refines` or directly via `pa_eby_value_rev`? Wait: `sec_pa` matches `sec_x1` only on `[0,2]`; for `[1,3]` `PA.EbyKDot.value` is total via `EDotInvPA`!)
                    -- Actually `PA.finish_e4 sec_pa` is total on ANY `sec_pa`!
                    have ha2_pa_ex : ∃ a2_pa, ProverAspis.verifier.candidate.one_tx.finish_e4 sec_pa = ok a2_pa := by
                      have hval_tot : ∀ d : ProverAspis.fast_pairing.EbyKDot,
                          ∃ w, ProverAspis.fast_pairing.EbyKDot.value d = ok w := by
                        intro d
                        obtain ⟨a0, b0, c0, d0, e0, f0, g0, h0, hdot⟩ : ∃ a0 b0 c0 d0 e0 f0 g0 h0,
                            trEbyKDot d = ⟨dotState a0 b0 c0 d0, dotState e0 f0 g0 h0, d.count⟩ := by
                          refine ⟨d.c0.sums.val[0]'(by simp), d.c0.sums.val[1]'(by simp),
                            d.c0.sums.val[2]'(by simp), d.c0.sums.val[3]'(by simp),
                            d.c1.sums.val[0]'(by simp), d.c1.sums.val[1]'(by simp),
                            d.c1.sums.val[2]'(by simp), d.c1.sums.val[3]'(by simp), ?_⟩
                          rcases d with ⟨⟨ac0⟩, ⟨ac1⟩, cnt⟩
                          simp only [trEbyKDot, trFastDot, dotState]
                          have hdot4 : ∀ ac : Array U64 4#usize,
                              ac = Array.make 4#usize [ac.val[0]'(by simp), ac.val[1]'(by simp), ac.val[2]'(by simp), ac.val[3]'(by simp)] := by
                            intro ac; apply array_ext_rf
                            refine List.ext_getElem (by simp) fun i hi _ => ?_
                            have hi4 : i < 4 := by simpa using hi
                            interval_cases i <;> simp [Array.make]
                          rw [← hdot4 ac0, ← hdot4 ac1]
                        obtain ⟨z, hz, _, _⟩ := pairing_edot_finish_refines a0 b0 c0 d0 e0 f0 g0 h0 d.count
                        have hv_x1 : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.value (trEbyKDot d) = ok z := by
                          rw [hdot, pairing_edot_value_eq_finish, hz]
                        obtain ⟨w, hw, _, _⟩ := pa_eby_value_rev d z hv_x1
                        exact ⟨w, hw⟩
                      obtain ⟨w0, hw0⟩ := hval_tot (sec_pa.val[0]'(by simp))
                      obtain ⟨w1, hw1⟩ := hval_tot (sec_pa.val[1]'(by simp))
                      obtain ⟨w2, hw2⟩ := hval_tot (sec_pa.val[2]'(by simp))
                      obtain ⟨w3, hw3⟩ := hval_tot (sec_pa.val[3]'(by simp))
                      refine ⟨Array.make 4#usize [w0, w1, w2, w3], ?_⟩
                      unfold ProverAspis.verifier.candidate.one_tx.finish_e4
                      simp [Array.index_usize, hw0, hw1, hw2, hw3]
                    obtain ⟨a2_pa, ha2_pa⟩ := ha2_pa_ex
                    obtain ⟨ha2_x1', ha2_c⟩ := hfin_sf a2_pa ha2_pa
                    have ha2_eq : mapArray trWideExact a2_pa = a2_x1 := ok_inj_l (ha2_x1'.symm.trans ha2_x1)
                    subst ha2_eq
                    obtain ⟨rhs2_x1, hrhs2_x1, hx1⟩ := res_bind_eq_ok hx1
                    obtain ⟨rhs2_pa, hrhs2_pa, hrhs2_tr, hrhs2_c⟩ :=
                      pa_cubic_rev we_a1_pa a2_pa hwe_a1_c ha2_c rhs2_x1 hrhs2_x1
                    -- 9. `EbyKDot.finish right_pa` → `rhs1`
                    obtain ⟨rhs1_x1, hrhs1_x1, hx1⟩ := res_bind_eq_ok hx1
                    obtain ⟨rhs1_pa, hrhs1_pa, hrhs1_tr, _⟩ := pa_eby_finish_rev right_pa rhs1_x1 hrhs1_x1
                    -- 10. Assemble PA `fold_sums` = `ok (.Ok val2_pa)` & invoke `pa_fold_sums_ok_implies_x1`!
                    let val2_pa : ProverAspis.verifier.candidate.one_tx.FoldSums :=
                      { lhs1 := lhs1_pa, rhs1 := rhs1_pa, rhs2 := rhs2_pa }
                    have hpa_full : ProverAspis.verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry
                        ProverAspis.verifier.candidate.one_tx.Hook.NONE = ok (.Ok val2_pa) := by
                      unfold ProverAspis.verifier.candidate.one_tx.fold_sums
                      rw [hi1, bind_ok]
                      simp only [Aeneas.Std.lift, hlen_eq, Bool.false_eq_true, ↓reduceIte, bind_ok]
                      rw [hcoeffs_pa, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                        ProverAspis.verifier.candidate.one_tx.Hook.note]
                      rw [hek0_pa, bind_ok, hloop_pa, bind_ok]
                      simp! only [hfb_pa, hext0_pa, hext1_pa, hext2_pa, hfe_pa, hwe_a0_pa, ha1_pa,
                        hlhs1_pa, hsf_pa, hwe_a1_pa, ha2_pa, hrhs2_pa, hrhs1_pa,
                        core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      rfl
                    obtain ⟨hx1_from_pa, hcanon_rhs2⟩ :=
                      pa_fold_sums_ok_implies_x1 hResPA hResX1 hSmallX1 openings queries rho hrho
                        alpha halpha g hg geometry hgeom hlen scan hsec val2_pa hpa_full
                    have hval_eq : trFoldSums val2_pa = val2_x1 := by
                      have hok_eq := ok_inj_l (hx1_from_pa.symm.trans hx1_copy)
                      injection hok_eq
                    exact ⟨val2_pa, hpa_full, hval_eq, hcanon_rhs2⟩

#print axioms x1_fold_sums_ok_implies_pa

end CpVerif.Reverse
end
