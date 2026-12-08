import R2LGlueDomainBuild
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

/-! ## 1. Generic `CodeFieldRel` for `M31` and `QM31` -/

/-- Relational specification of `aspis_core.r0.scalar.CodeField T` into `FieldInstance54.QM31`. -/
structure CodeFieldRel {T : Type} (inst : aspis_core.r0.scalar.CodeField T)
    (canon : T → Prop) (abs : T → FieldInstance54.QM31) : Prop where
  zero : ∃ z, inst.ZERO = ok z ∧ canon z ∧ abs z = 0
  clone_id : ∀ x, inst.coremarkerCopyInst.cloneInst.clone x = ok x
  from_m31 : ∀ m, CanonM31 m →
    ∃ y, inst.from_m31 m = ok y ∧ canon y ∧ abs y = FieldInstanceVb.embed (PVQM31.absM31 m)
  add : ∀ a b, canon a → canon b →
    ∃ c, inst.add a b = ok c ∧ canon c ∧ abs c = abs a + abs b
  sub : ∀ a b, canon a → canon b →
    ∃ c, inst.sub a b = ok c ∧ canon c ∧ abs c = abs a - abs b
  mul : ∀ a b, canon a → canon b →
    ∃ c, inst.mul a b = ok c ∧ canon c ∧ abs c = abs a * abs b

private theorem m31_rem_p_eq (m : aspis_core.field.M31) (hm : CanonM31 m) :
    m % aspis_core.field.P = ok m := by
  have hp : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
  have hpv : (2147483647#u32).val = 2147483647 := by decide
  rw [hp]
  obtain ⟨y, hy, hyv⟩ := I2.spec_to_ok29 (U32.rem_spec (by omega : (2147483647#u32).val ≠ 0) (x := m))
  rw [hy]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hyv, hpv]
  exact Nat.mod_eq_of_lt hm

theorem codeFieldRel_m31 :
    CodeFieldRel aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField
      CanonM31 (fun x => FieldInstanceVb.embed (PVQM31.absM31 x)) where
  zero := by
    refine ⟨aspis_core.field.M31.ZERO, ?_, ?_, ?_⟩
    · unfold aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.ZERO
      rfl
    · unfold CanonM31 aspis_core.field.M31.ZERO; decide
    · have h0 : PVQM31.absM31 aspis_core.field.M31.ZERO = 0 := by
        unfold PVQM31.absM31 aspis_core.field.M31.ZERO; rfl
      rw [h0, map_zero]
  clone_id := fun x => by
    simp [aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField,
      aspis_core.field.M31.Insts.CoreCloneClone.clone]
  from_m31 := fun m hm => by
    refine ⟨m, ?_, hm, rfl⟩
    unfold aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField
      aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    simp only [m31_rem_p_eq m hm, bind_ok]
  add := fun a b ha hb => by
    obtain ⟨c, hc, hcc, hcv⟩ := PVQM31.m31_add_refines a b ha hb
    exact ⟨c, hc, hcc, by rw [hcv, map_add]⟩
  sub := fun a b ha hb => by
    obtain ⟨c, hc, hcc, hcv⟩ := PVQM31.m31_sub_refines a b ha hb
    exact ⟨c, hc, hcc, by rw [hcv, map_sub]⟩
  mul := fun a b ha hb => by
    obtain ⟨c, hc, hcc, hcv⟩ := PVQM31.m31_mul_refines a b ha hb
    exact ⟨c, hc, hcc, by rw [hcv, map_mul]⟩

theorem codeFieldRel_qm31 :
    CodeFieldRel aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
      PVQM31.CanonQM31 PVQM31.absQM31 where
  zero := by
    refine ⟨aspis_core.field.QM31.ZERO, ?_, ?_, ?_⟩
    · unfold aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ZERO
      rfl
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        (unfold PVQM31.CanonM31 aspis_core.field.QM31.ZERO AspisV8R15.ExactTowerBase.P; decide)
    · exact PVQM31.absQM31_zero
  clone_id := fun x => by
    simp [aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField,
      aspis_core.field.QM31.Insts.CoreCloneClone.clone]
  from_m31 := fun m hm => by
    refine ⟨{ c0 := { a := m, b := aspis_core.field.M31.ZERO },
              c1 := aspis_core.field.CM31.ZERO }, ?_, ?_, ?_⟩
    · have hm1 : aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31 m = ok m := by
        unfold aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        rw [m31_rem_p_eq m hm]; simp only [bind_ok]
      have hcm : aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 m =
          ok { a := m, b := aspis_core.field.M31.ZERO } := by
        unfold aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
          aspis_core.field.CM31.from_m31
        rw [hm1]; simp only [bind_ok]
      unfold aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.QM31.from_cm31
      dsimp only
      rw [hcm]; simp only [bind_ok]
    · have h0c : PVQM31.CanonM31 aspis_core.field.M31.ZERO := by
        unfold PVQM31.CanonM31 aspis_core.field.M31.ZERO AspisV8R15.ExactTowerBase.P; decide
      have h0cm : PVQM31.CanonCM31 aspis_core.field.CM31.ZERO := by
        refine ⟨?_, ?_⟩ <;> (unfold PVQM31.CanonM31 aspis_core.field.CM31.ZERO AspisV8R15.ExactTowerBase.P; decide)
      exact ⟨⟨hm, h0c⟩, h0cm⟩
    · have h0 : PVQM31.absM31 aspis_core.field.M31.ZERO = 0 := by
        unfold PVQM31.absM31 aspis_core.field.M31.ZERO; rfl
      unfold PVQM31.absQM31 PVQM31.absCM31 aspis_core.field.CM31.ZERO
      simp only [h0]
      rfl
  add := fun a b ha hb => PVQM31.qm31_add_refines a b ha hb
  sub := fun a b ha hb => PVQM31.qm31_sub_refines a b ha hb
  mul := fun a b ha hb => PVQM31.qm31_mul_refines a b ha hb

/-! ## 2. Exact `heap.filled` values -/

theorem heap_filled_ok_val {T : Type} [Inhabited T]
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (inst : core.marker.Copy T) (count : Usize) (value : T)
    (hclone : inst.cloneInst.clone value = ok value)
    (out : alloc.vec.Vec T)
    (h : aspis_core.r0.heap.filled inst count value = ok (.Ok out)) :
    out.val.length = count.val ∧ ∀ j, j < count.val → out.val[j]! = value := by
  unfold aspis_core.r0.heap.filled at h
  obtain ⟨⟨r, vec⟩, hres, h⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
      core.convert.FromSame.from] at h
  | Ok _ =>
    have hvec_empty : vec.val = [] := by
      have hc := contents _ _ _ _ _ hres
      simpa [alloc.vec.Vec.new] using hc
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨out1, hrz, h⟩ := I1.bind_returns _ _ _ h
    have hout : out1 = out := by
      have h1 : core.result.Result.Ok out1 = core.result.Result.Ok out := Result.ok_injective h
      cases h1; rfl
    subst hout
    obtain ⟨out2, hrz2, hval2⟩ := I2.spec_to_ok29 (alloc.vec.Vec.resize_spec inst.cloneInst vec count value hclone)
    have h12 : out1 = out2 := Result.ok_injective (hrz.symm.trans hrz2)
    have hlist : out1.val = List.replicate count.val value := by
      rw [h12, hval2, hvec_empty]; simp [List.resize]
    refine ⟨by rw [hlist, List.length_replicate], fun j hj => ?_⟩
    rw [hlist, getElem!_pos _ _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate]

/-! ## 3. Pure algebra: `lineEval` halving identity -/

private theorem lineBasis_even (j : Nat) (x : FieldInstance54.QM31) :
    lineBasis (2 * j) x = lineBasis j (2 * x * x - 1) := by
  by_cases hj : j = 0
  · subst hj; unfold lineBasis; simp
  · conv_lhs => unfold lineBasis
    have h2j : 2 * j ≠ 0 := by omega
    have hmod : (2 * j) % 2 = 0 := by omega
    have hdiv : (2 * j) / 2 = j := by omega
    simp [h2j, hmod, hdiv]

private theorem lineBasis_odd (j : Nat) (x : FieldInstance54.QM31) :
    lineBasis (2 * j + 1) x = x * lineBasis j (2 * x * x - 1) := by
  conv_lhs => unfold lineBasis
  have h2j : 2 * j + 1 ≠ 0 := by omega
  have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp [h2j, hmod, hdiv]

theorem lineEval_one (q : Fin 1 → FieldInstance54.QM31) (x : FieldInstance54.QM31) :
    lineEval q x = q ⟨0, by omega⟩ := by
  unfold lineEval
  rw [Fin.sum_univ_one]
  unfold lineBasis; simp

theorem lineEval_split (n : Nat) (q : Fin (2 * n) → FieldInstance54.QM31) (x : FieldInstance54.QM31) :
    lineEval q x =
      lineEval (fun j : Fin n => q ⟨2 * j.val, by omega⟩) (2 * x * x - 1) +
      x * lineEval (fun j : Fin n => q ⟨2 * j.val + 1, by omega⟩) (2 * x * x - 1) := by
  unfold lineEval
  have hsplit : ∀ m : Nat, ∀ f : Nat → FieldInstance54.QM31,
      (∑ i ∈ Finset.range (2 * m), f i) =
      (∑ j ∈ Finset.range m, f (2 * j)) + (∑ j ∈ Finset.range m, f (2 * j + 1)) := by
    intro m f
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have h1 : (∑ i : Fin (2 * n), q i * lineBasis i.val x) =
      ∑ i ∈ Finset.range (2 * n),
        (if h : i < 2 * n then q ⟨i, h⟩ * lineBasis i x else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  rw [h1, hsplit n]
  have heven : (∑ j ∈ Finset.range n,
      (if h : 2 * j < 2 * n then q ⟨2 * j, h⟩ * lineBasis (2 * j) x else 0)) =
      ∑ j : Fin n, q ⟨2 * j.val, by omega⟩ * lineBasis j.val (2 * x * x - 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [show 2 * j.val < 2 * n by omega, ↓reduceDIte, lineBasis_even]
  have hodd : (∑ j ∈ Finset.range n,
      (if h : 2 * j + 1 < 2 * n then q ⟨2 * j + 1, h⟩ * lineBasis (2 * j + 1) x else 0)) =
      x * ∑ j : Fin n, q ⟨2 * j.val + 1, by omega⟩ * lineBasis j.val (2 * x * x - 1) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [show 2 * j.val + 1 < 2 * n by omega, ↓reduceDIte, lineBasis_odd]
    ring
  rw [heven, hodd]

/-! ## 4. `split_coefficients`, `merge_evaluations`, and `EncodingDomain.evaluate` -/

theorem usize_add1_eval (_platform : I1.PlatformWord64) (a : Usize) (ha : a.val + 1 < 2 ^ 32) :
    (Usize.wrapping_add a 1#usize).val = a.val + 1 :=
  PlatformWord.usize_wrapping_add_one a ha

theorem usize_mul2_eval (_platform : I1.PlatformWord64) (a : Usize) (ha : 2 * a.val < 2 ^ 32) :
    (Usize.wrapping_mul 2#usize a).val = 2 * a.val := by
  have h2 : (2#usize).val = 2 := rfl
  simpa [h2] using PlatformWord.usize_wrapping_mul_val 2#usize a (by rw [h2]; omega)

theorem split_coefficients_loop_ok {T : Type} [Inhabited T]
    (_platform : I1.PlatformWord64) (n : Nat) (hn : 2 * n < 2 ^ 63)
    (coeffs : Slice T) (hc_len : coeffs.val.length = 2 * n) :
    ∀ (k : Nat) (even odd : Slice T) (j : Usize),
      even.val.length = n → odd.val.length = n → j.val + k = n →
      (∀ i, i < j.val → even.val[i]! = coeffs.val[2 * i]! ∧ odd.val[i]! = coeffs.val[2 * i + 1]!) →
      ∃ e' o', host_commitment.split_coefficients_loop coeffs even odd j = ok (e', o') ∧
        e'.val.length = n ∧ o'.val.length = n ∧
        ∀ i, i < n → e'.val[i]! = coeffs.val[2 * i]! ∧ o'.val[i]! = coeffs.val[2 * i + 1]! := by
  intro k
  induction k with
  | zero =>
    intro even odd j he ho hj hpre
    have hnot : ¬ (j < Slice.len even) := by change ¬ (j.val < even.val.length); omega
    refine ⟨even, odd, ?_, he, ho, fun i hi => hpre i (by omega)⟩
    unfold host_commitment.split_coefficients_loop; rw [loop]
    unfold host_commitment.split_coefficients_loop.body
    simp [hnot, bind_ok]
  | succ m ih =>
    intro even odd j he ho hj hpre
    have hlt : j < Slice.len even := by change j.val < even.val.length; omega
    have hmax : coeffs.val.length ≤ Usize.max := coeffs.length_ineq
    have hms : Usize.max < UScalar.size .Usize := by
      have hs := PlatformWord.two_pow_32_le_two_pow_usize_numBits
      rw [← PlatformWord.uscalar_usize_max_eq_usize_max, UScalar.max, UScalar.size_def]
      omega
    have h2j : (Usize.wrapping_mul 2#usize j).val = 2 * j.val := by
      rw [Usize.wrapping_mul_val_eq, show (2#usize).val = 2 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have h2j1 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize).val = 2 * j.val + 1 := by
      rw [Usize.wrapping_add_val_eq, h2j, show (1#usize).val = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have hidx0 : Slice.index_usize coeffs (Usize.wrapping_mul 2#usize j) = ok coeffs.val[2 * j.val]! := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, h2j, List.getElem?_eq_getElem (by omega), getElem!_pos coeffs.val (2 * j.val) (by omega)]
    have hidx1 : Slice.index_usize coeffs (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize) =
        ok coeffs.val[2 * j.val + 1]! := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, h2j1, List.getElem?_eq_getElem (by omega), getElem!_pos coeffs.val (2 * j.val + 1) (by omega)]
    obtain ⟨e1, he1_eq, he1_val⟩ := I2.spec_to_ok29
      (Slice.update_spec even j coeffs.val[2 * j.val]! (by simpa [Slice.length] using (show j.val < even.val.length by omega)))
    obtain ⟨o1, ho1_eq, ho1_val⟩ := I2.spec_to_ok29
      (Slice.update_spec odd j coeffs.val[2 * j.val + 1]! (by simpa [Slice.length] using (show j.val < odd.val.length by omega)))
    have he1_list : e1.val = even.val.set j.val coeffs.val[2 * j.val]! := by rw [he1_val, Slice.set_val_eq]
    have ho1_list : o1.val = odd.val.set j.val coeffs.val[2 * j.val + 1]! := by rw [ho1_val, Slice.set_val_eq]
    have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
      rw [Usize.wrapping_add_val_eq, show (1#usize).val = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨e', o', hloop, he'l, ho'l, hval⟩ := ih e1 o1 (Usize.wrapping_add j 1#usize)
      (by rw [he1_list, List.length_set, he]) (by rw [ho1_list, List.length_set, ho])
      (by rw [hj1]; omega) (fun i hi => by
        rw [he1_list, ho1_list]
        by_cases hij : i = j.val
        · subst hij
          rw [getElem!_pos (even.val.set j.val coeffs.val[2 * j.val]!) j.val (by rw [List.length_set]; omega),
              List.getElem_set_self,
              getElem!_pos (odd.val.set j.val coeffs.val[2 * j.val + 1]!) j.val (by rw [List.length_set]; omega),
              List.getElem_set_self]
          exact ⟨rfl, rfl⟩
        · rw [getElem!_pos (even.val.set j.val coeffs.val[2 * j.val]!) i (by rw [List.length_set]; omega),
              List.getElem_set_ne (Ne.symm hij),
              ← getElem!_pos even.val i (by omega),
              getElem!_pos (odd.val.set j.val coeffs.val[2 * j.val + 1]!) i (by rw [List.length_set]; omega),
              List.getElem_set_ne (Ne.symm hij),
              ← getElem!_pos odd.val i (by omega)]
          exact hpre i (by rw [hj1] at hi; omega))
    refine ⟨e', o', ?_, he'l, ho'l, hval⟩
    unfold host_commitment.split_coefficients_loop; rw [loop]
    have hbody : host_commitment.split_coefficients_loop.body coeffs even odd j =
        ok (ControlFlow.cont (e1, o1, Usize.wrapping_add j 1#usize)) := by
      unfold host_commitment.split_coefficients_loop.body
      simp only [ite_eq_left hlt, lift, bind_ok, hidx0, he1_eq, hidx1, ho1_eq]
    simp only [hbody, bind_ok]; exact hloop

theorem merge_evaluations_loop_ok {T : Type} [Inhabited T]
    {inst : aspis_core.r0.scalar.CodeField T} {canon : T → Prop} {abs : T → FieldInstance54.QM31}
    (hrel : CodeFieldRel inst canon abs)
    (_platform : I1.PlatformWord64) (m : Nat) (hm : 2 * m < 2 ^ 63)
    (nodes : Slice aspis_core.field.M31) (a b : Slice T)
    (hn_len : nodes.val.length = 2 * m) (ha_len : a.val.length = m) (hb_len : b.val.length = m)
    (hn_c : ∀ j, j < 2 * m → CanonM31 nodes.val[j]!)
    (ha_c : ∀ i, i < m → canon a.val[i]!) (hb_c : ∀ i, i < m → canon b.val[i]!) :
    ∀ (k : Nat) (out : Slice T) (j : Usize),
      out.val.length = 2 * m → j.val + k = 2 * m →
      (∀ i, i < j.val → canon out.val[i]! ∧
        abs out.val[i]! = abs a.val[i / 2]! +
          FieldInstanceVb.embed (PVQM31.absM31 nodes.val[i]!) * abs b.val[i / 2]!) →
      ∃ out', host_commitment.merge_evaluations_loop inst nodes a b out j = ok out' ∧
        out'.val.length = 2 * m ∧
        ∀ i, i < 2 * m → canon out'.val[i]! ∧
          abs out'.val[i]! = abs a.val[i / 2]! +
            FieldInstanceVb.embed (PVQM31.absM31 nodes.val[i]!) * abs b.val[i / 2]! := by
  intro k
  induction k with
  | zero =>
    intro out j ho hj hpre
    have hnot : ¬ (j < Slice.len nodes) := by change ¬ (j.val < nodes.val.length); omega
    refine ⟨out, ?_, ho, fun i hi => hpre i (by omega)⟩
    unfold host_commitment.merge_evaluations_loop; rw [loop]
    unfold host_commitment.merge_evaluations_loop.body
    simp [hnot, bind_ok]
  | succ r ih =>
    intro out j ho hj hpre
    have hlt : j < Slice.len nodes := by change j.val < nodes.val.length; omega
    have h2v : (2#usize).val = 2 := rfl
    obtain ⟨j2, hj2_eq, hj2_val⟩ := I2.spec_to_ok29 (Usize.div_spec (by omega : (2#usize).val ≠ 0) (x := j))
    have hj2v : j2.val = j.val / 2 := by rw [hj2_val, h2v]
    have hidx_a : Slice.index_usize a j2 = ok a.val[j.val / 2]! := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, hj2v, List.getElem?_eq_getElem (by omega), getElem!_pos a.val (j.val / 2) (by omega)]
    have hidx_b : Slice.index_usize b j2 = ok b.val[j.val / 2]! := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, hj2v, List.getElem?_eq_getElem (by omega), getElem!_pos b.val (j.val / 2) (by omega)]
    have hidx_n : Slice.index_usize nodes j = ok nodes.val[j.val]! := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega), getElem!_pos nodes.val j.val (by omega)]
    obtain ⟨t1, ht1_eq, ht1_c, ht1_v⟩ := hrel.from_m31 nodes.val[j.val]! (hn_c j.val (by omega))
    obtain ⟨t3, ht3_eq, ht3_c, ht3_v⟩ := hrel.mul t1 b.val[j.val / 2]! ht1_c (hb_c (j.val / 2) (by omega))
    obtain ⟨t4, ht4_eq, ht4_c, ht4_v⟩ := hrel.add a.val[j.val / 2]! t3 (ha_c (j.val / 2) (by omega)) ht3_c
    obtain ⟨out1, hout1_eq, hout1_val⟩ := I2.spec_to_ok29
      (Slice.update_spec out j t4 (by simpa [Slice.length] using (show j.val < out.val.length by omega)))
    have hout1_list : out1.val = out.val.set j.val t4 := by rw [hout1_val, Slice.set_val_eq]
    have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
      have hmax : nodes.val.length ≤ Usize.max := nodes.length_ineq
      have hms : Usize.max < UScalar.size .Usize := by
        have hs := PlatformWord.two_pow_32_le_two_pow_usize_numBits
        rw [← PlatformWord.uscalar_usize_max_eq_usize_max, UScalar.max, UScalar.size_def]
        omega
      rw [Usize.wrapping_add_val_eq, show (1#usize).val = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨out', hloop, hout'l, hout'v⟩ := ih out1 (Usize.wrapping_add j 1#usize)
      (by rw [hout1_list, List.length_set, ho]) (by rw [hj1]; omega) (fun i hi => by
        rw [hout1_list]
        by_cases hij : i = j.val
        · subst hij
          rw [getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
          exact ⟨ht4_c, by rw [ht4_v, ht3_v, ht1_v]⟩
        · rw [getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (Ne.symm hij),
              ← getElem!_pos out.val i (by omega)]
          exact hpre i (by rw [hj1] at hi; omega))
    refine ⟨out', ?_, hout'l, hout'v⟩
    unfold host_commitment.merge_evaluations_loop; rw [loop]
    have hbody : host_commitment.merge_evaluations_loop.body inst nodes a b out j =
        ok (ControlFlow.cont (out1, Usize.wrapping_add j 1#usize)) := by
      unfold host_commitment.merge_evaluations_loop.body
      simp only [ite_eq_left hlt, hj2_eq, hidx_a, hidx_n, ht1_eq, hidx_b, ht3_eq, ht4_eq, hout1_eq, lift, bind_ok]
    simp only [hbody, bind_ok]; exact hloop


end PTOP.R2L.Glue
