import R2LGlueS2Coeffs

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

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

private theorem canonical_qm31_of_canon (q : aspis_core.field.QM31) (hq : PVQM31.CanonQM31 q) :
    aspis_core.field.wide_exact.canonical_qm31 q = ok q := by
  have hrem : ∀ m : aspis_core.field.M31, PVQM31.CanonM31 m →
      aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call () m = ok m := by
    intro m hm
    unfold aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
    have hp : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
    have hpv : (2147483647#u32).val = 2147483647 := by decide
    rw [hp]
    obtain ⟨y, hy, hyv⟩ := I2.spec_to_ok29 (U32.rem_spec (by omega : (2147483647#u32).val ≠ 0) (x := m))
    rw [hy]; simp only [bind_ok]; congr 1
    apply UScalar.eq_of_val_eq
    rw [hyv, hpv]; exact Nat.mod_eq_of_lt hm
  unfold aspis_core.field.wide_exact.canonical_qm31
  rw [hrem q.c0.a hq.1.1]; simp only [bind_ok]
  rw [hrem q.c0.b hq.1.2]; simp only [bind_ok]
  rw [hrem q.c1.a hq.2.1]; simp only [bind_ok]
  rw [hrem q.c1.b hq.2.2]; simp only [bind_ok]

theorem write_base_ok (platform : I1.PlatformWord64)
    (out0 : Array aspis_core.field.wide_exact.WideExact 1024#usize)
    (v : Array aspis_core.field.M31 1024#usize)
    (hv : ∀ r, r < 1024 → CanonM31 v.val[r]!) :
    ∃ out, prover.write_base out0 v = ok out ∧
      ∀ r, r < 1024 → (out.val[r]!).c0.c0.a = v.val[r]! := by
  have h1024v : (1024#usize).val = 1024 := rfl
  have hv_len : v.val.length = 1024 := by simpa [h1024v] using v.property
  have hloop : ∀ (k : Nat) (acc : Array aspis_core.field.wide_exact.WideExact 1024#usize) (row : Usize),
      row.val + k = 1024 →
      (∀ r, r < row.val → (acc.val[r]!).c0.c0.a = v.val[r]!) →
      ∃ out, prover.write_base_loop acc v row = ok out ∧
        ∀ r, r < 1024 → (out.val[r]!).c0.c0.a = v.val[r]! := by
    intro k
    induction k with
    | zero =>
      intro acc row hrow hpre
      have hnot : ¬ (row < 1024#usize) := by change ¬ (row.val < (1024#usize).val); omega
      refine ⟨acc, ?_, fun r hr => hpre r (by omega)⟩
      unfold prover.write_base_loop; rw [loop]
      unfold prover.write_base_loop.body
      simp [hnot, bind_ok]
    | succ m ih =>
      intro acc row hrow hpre
      have hlt : row < 1024#usize := by change row.val < (1024#usize).val; omega
      have hidx : Array.index_usize v row = ok v.val[row.val]! := by
        obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Array.index_usize_spec v row (by change row.val < v.val.length; omega))
        rw [hx, hxv, getElem!_pos v.val row.val (by omega)]
      have hm1 : aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31 v.val[row.val]! = ok v.val[row.val]! := by
        unfold aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        have hp : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
        have hpv : (2147483647#u32).val = 2147483647 := by decide
        rw [hp]
        obtain ⟨y, hy, hyv⟩ := I2.spec_to_ok29 (U32.rem_spec (by omega : (2147483647#u32).val ≠ 0) (x := v.val[row.val]!))
        rw [hy]; simp only [bind_ok]; congr 1
        apply UScalar.eq_of_val_eq; rw [hyv, hpv]; exact Nat.mod_eq_of_lt (hv row.val (by omega))
      have hcm : aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 v.val[row.val]! =
          ok { a := v.val[row.val]!, b := aspis_core.field.M31.ZERO } := by
        unfold aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
          aspis_core.field.CM31.from_m31
        rw [hm1]; simp only [bind_ok]
      let q : aspis_core.field.QM31 :=
        { c0 := { a := v.val[row.val]!, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO }
      have hq_eq : aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 v.val[row.val]! = ok q := by
        unfold aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
          aspis_core.field.QM31.from_cm31
        rw [hcm]; simp only [bind_ok]; rfl
      have hq_c : PVQM31.CanonQM31 q := by
        have h0c : PVQM31.CanonM31 aspis_core.field.M31.ZERO := by
          unfold PVQM31.CanonM31 aspis_core.field.M31.ZERO AspisV8R15.ExactTowerBase.P; decide
        have h0cm : PVQM31.CanonCM31 aspis_core.field.CM31.ZERO := by
          refine ⟨?_, ?_⟩ <;> (unfold PVQM31.CanonM31 aspis_core.field.CM31.ZERO AspisV8R15.ExactTowerBase.P; decide)
        exact ⟨⟨hv row.val (by omega), h0c⟩, h0cm⟩
      have hq_a : q.c0.a = v.val[row.val]! := rfl
      have hwe : aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 v.val[row.val]! =
          ok { c0 := q, c1 := aspis_core.field.QM31.ZERO } := by
        unfold aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
          aspis_core.field.wide_exact.WideExact.from_qm31
        rw [hq_eq]; simp only [bind_ok, canonical_qm31_of_canon q hq_c]
      have hacc_len : acc.val.length = 1024 := by simpa [h1024v] using acc.property
      obtain ⟨acc1, hupd, hupd_v⟩ := I2.spec_to_ok29 (Array.update_spec acc row
        { c0 := q, c1 := aspis_core.field.QM31.ZERO } (by change row.val < acc.val.length; omega))
      have hacc1_list : acc1.val = acc.val.set row.val { c0 := q, c1 := aspis_core.field.QM31.ZERO } := by
        rw [hupd_v, Array.set_val_eq]
      have hr1 : (Usize.wrapping_add row 1#usize).val = row.val + 1 := usize_add1_eval platform row (by omega)
      obtain ⟨out, hrec, hout_v⟩ := ih acc1 (Usize.wrapping_add row 1#usize) (by rw [hr1]; omega) (fun r hr => by
        rw [hacc1_list]
        by_cases hre : r = row.val
        · subst hre
          rw [getElem!_pos (acc.val.set row.val _) row.val (by rw [List.length_set]; omega), List.getElem_set_self]
        · rw [getElem!_pos (acc.val.set row.val _) r (by rw [List.length_set]; omega),
              List.getElem_set_ne (Ne.symm hre), ← getElem!_pos acc.val r (by omega)]
          exact hpre r (by rw [hr1] at hr; omega))
      refine ⟨out, ?_, hout_v⟩
      unfold prover.write_base_loop; rw [loop]
      have hbody : prover.write_base_loop.body v acc row = ok (ControlFlow.cont (acc1, Usize.wrapping_add row 1#usize)) := by
        unfold prover.write_base_loop.body
        simp only [ite_eq_left hlt, hidx, hwe, hupd, lift, bind_ok]
      simp only [hbody, bind_ok]; exact hrec
  exact hloop 1024 out0 0#usize (by simp) (fun r hr => by simp at hr)

theorem write_extension_ok (platform : I1.PlatformWord64)
    (out0 : Array aspis_core.field.wide_exact.WideExact 1024#usize)
    (v : Array aspis_core.field.QM31 1024#usize)
    (hv : ∀ r, r < 1024 → PVQM31.CanonQM31 v.val[r]!) :
    ∃ out, prover.write_extension out0 v = ok out ∧
      ∀ r, r < 1024 → (out.val[r]!).c0 = v.val[r]! := by
  have h1024v : (1024#usize).val = 1024 := rfl
  have hv_len : v.val.length = 1024 := by simpa [h1024v] using v.property
  have hloop : ∀ (k : Nat) (acc : Array aspis_core.field.wide_exact.WideExact 1024#usize) (row : Usize),
      row.val + k = 1024 →
      (∀ r, r < row.val → (acc.val[r]!).c0 = v.val[r]!) →
      ∃ out, prover.write_extension_loop acc v row = ok out ∧
        ∀ r, r < 1024 → (out.val[r]!).c0 = v.val[r]! := by
    intro k
    induction k with
    | zero =>
      intro acc row hrow hpre
      have hnot : ¬ (row < 1024#usize) := by change ¬ (row.val < (1024#usize).val); omega
      refine ⟨acc, ?_, fun r hr => hpre r (by omega)⟩
      unfold prover.write_extension_loop; rw [loop]
      unfold prover.write_extension_loop.body
      simp [hnot, bind_ok]
    | succ m ih =>
      intro acc row hrow hpre
      have hlt : row < 1024#usize := by change row.val < (1024#usize).val; omega
      have hidx : Array.index_usize v row = ok v.val[row.val]! := by
        obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Array.index_usize_spec v row (by change row.val < v.val.length; omega))
        rw [hx, hxv, getElem!_pos v.val row.val (by omega)]
      have hwe : aspis_core.field.wide_exact.WideExact.from_qm31 v.val[row.val]! =
          ok { c0 := v.val[row.val]!, c1 := aspis_core.field.QM31.ZERO } := by
        unfold aspis_core.field.wide_exact.WideExact.from_qm31
        rw [canonical_qm31_of_canon _ (hv row.val (by omega))]; simp only [bind_ok]
      have hacc_len : acc.val.length = 1024 := by simpa [h1024v] using acc.property
      obtain ⟨acc1, hupd, hupd_v⟩ := I2.spec_to_ok29 (Array.update_spec acc row
        { c0 := v.val[row.val]!, c1 := aspis_core.field.QM31.ZERO } (by change row.val < acc.val.length; omega))
      have hacc1_list : acc1.val = acc.val.set row.val { c0 := v.val[row.val]!, c1 := aspis_core.field.QM31.ZERO } := by
        rw [hupd_v, Array.set_val_eq]
      have hr1 : (Usize.wrapping_add row 1#usize).val = row.val + 1 := usize_add1_eval platform row (by omega)
      obtain ⟨out, hrec, hout_v⟩ := ih acc1 (Usize.wrapping_add row 1#usize) (by rw [hr1]; omega) (fun r hr => by
        rw [hacc1_list]
        by_cases hre : r = row.val
        · subst hre
          rw [getElem!_pos (acc.val.set row.val _) row.val (by rw [List.length_set]; omega), List.getElem_set_self]
        · rw [getElem!_pos (acc.val.set row.val _) r (by rw [List.length_set]; omega),
              List.getElem_set_ne (Ne.symm hre), ← getElem!_pos acc.val r (by omega)]
          exact hpre r (by rw [hr1] at hr; omega))
      refine ⟨out, ?_, hout_v⟩
      unfold prover.write_extension_loop; rw [loop]
      have hbody : prover.write_extension_loop.body v acc row = ok (ControlFlow.cont (acc1, Usize.wrapping_add row 1#usize)) := by
        unfold prover.write_extension_loop.body
        simp only [ite_eq_left hlt, hidx, hwe, hupd, lift, bind_ok]
      simp only [hbody, bind_ok]; exact hrec
  exact hloop 1024 out0 0#usize (by simp) (fun r hr => by simp at hr)

theorem base_coefficients_ok (platform : I1.PlatformWord64)
    (coeffs : Array aspis_core.field.wide_exact.WideExact 1024#usize) :
    ∃ out, host_commitment.base_coefficients coeffs = ok out ∧
      ∀ i, i < 1024 → out.val[i]! = (coeffs.val[i]!).c0.c0.a := by
  have h1024v : (1024#usize).val = 1024 := rfl
  have hclen : coeffs.val.length = 1024 := by simpa [h1024v] using coeffs.property
  have hloop : ∀ (k : Nat) (acc : Array aspis_core.field.M31 1024#usize) (i : Usize),
      i.val + k = 1024 →
      (∀ r, r < i.val → acc.val[r]! = (coeffs.val[r]!).c0.c0.a) →
      ∃ out, host_commitment.base_coefficients_loop coeffs acc i = ok out ∧
        ∀ r, r < 1024 → out.val[r]! = (coeffs.val[r]!).c0.c0.a := by
    intro k
    induction k with
    | zero =>
      intro acc i hi hpre
      have hnot : ¬ (i < 1024#usize) := by change ¬ (i.val < (1024#usize).val); omega
      refine ⟨acc, ?_, fun r hr => hpre r (by omega)⟩
      unfold host_commitment.base_coefficients_loop; rw [loop]
      unfold host_commitment.base_coefficients_loop.body
      simp [hnot, bind_ok]
    | succ m ih =>
      intro acc i hi hpre
      have hlt : i < 1024#usize := by change i.val < (1024#usize).val; omega
      have hidx : Array.index_usize coeffs i = ok coeffs.val[i.val]! := by
        obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Array.index_usize_spec coeffs i (by change i.val < coeffs.val.length; omega))
        rw [hx, hxv, getElem!_pos coeffs.val i.val (by omega)]
      have hlimb0 : (do
          let a ← aspis_core.field.wide_exact.WideExact.to_limbs coeffs.val[i.val]!
          Array.index_usize a 0#usize) = ok (coeffs.val[i.val]!).c0.c0.a := by
        unfold aspis_core.field.wide_exact.WideExact.to_limbs Array.index_usize
        simp [bind_ok]
      have hacc_len : acc.val.length = 1024 := by simpa [h1024v] using acc.property
      obtain ⟨acc1, hupd, hupd_v⟩ := I2.spec_to_ok29 (Array.update_spec acc i (coeffs.val[i.val]!).c0.c0.a
        (by change i.val < acc.val.length; omega))
      have hacc1_list : acc1.val = acc.val.set i.val (coeffs.val[i.val]!).c0.c0.a := by
        rw [hupd_v, Array.set_val_eq]
      have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := usize_add1_eval platform i (by omega)
      obtain ⟨out, hrec, hout_v⟩ := ih acc1 (Usize.wrapping_add i 1#usize) (by rw [hi1]; omega) (fun r hr => by
        rw [hacc1_list]
        by_cases hri : r = i.val
        · subst hri
          rw [getElem!_pos (acc.val.set i.val _) i.val (by rw [List.length_set]; omega), List.getElem_set_self]
        · rw [getElem!_pos (acc.val.set i.val _) r (by rw [List.length_set]; omega),
              List.getElem_set_ne (Ne.symm hri), ← getElem!_pos acc.val r (by omega)]
          exact hpre r (by rw [hi1] at hr; omega))
      refine ⟨out, ?_, hout_v⟩
      unfold host_commitment.base_coefficients_loop; rw [loop]
      have hbody : host_commitment.base_coefficients_loop.body coeffs acc i =
          ok (ControlFlow.cont (acc1, Usize.wrapping_add i 1#usize)) := by
        unfold host_commitment.base_coefficients_loop.body
        simp only [ite_eq_left hlt, hidx, aspis_core.field.wide_exact.WideExact.to_limbs, bind_ok]
        have h0 : Array.index_usize (Array.make 8#usize [
            (coeffs.val[i.val]!).c0.c0.a, (coeffs.val[i.val]!).c0.c0.b,
            (coeffs.val[i.val]!).c0.c1.a, (coeffs.val[i.val]!).c0.c1.b,
            (coeffs.val[i.val]!).c1.c0.a, (coeffs.val[i.val]!).c1.c0.b,
            (coeffs.val[i.val]!).c1.c1.a, (coeffs.val[i.val]!).c1.c1.b]) 0#usize =
            ok (coeffs.val[i.val]!).c0.c0.a := by
          unfold Array.index_usize; simp
        rw [h0]; simp only [bind_ok, hupd, lift]
      simp only [hbody, bind_ok]; exact hrec
  exact hloop 1024 (Array.repeat 1024#usize aspis_core.field.M31.ZERO) 0#usize (by simp) (fun r hr => by simp at hr)

theorem secure_coefficients_ok (platform : I1.PlatformWord64)
    (coeffs : Array aspis_core.field.wide_exact.WideExact 1024#usize) :
    ∃ out, host_commitment.secure_coefficients coeffs = ok out ∧
      ∀ i, i < 1024 → out.val[i]! = (coeffs.val[i]!).c0 := by
  have h1024v : (1024#usize).val = 1024 := rfl
  have hclen : coeffs.val.length = 1024 := by simpa [h1024v] using coeffs.property
  have hloop : ∀ (k : Nat) (acc : Array aspis_core.field.QM31 1024#usize) (i : Usize),
      i.val + k = 1024 →
      (∀ r, r < i.val → acc.val[r]! = (coeffs.val[r]!).c0) →
      ∃ out, host_commitment.secure_coefficients_loop coeffs acc i = ok out ∧
        ∀ r, r < 1024 → out.val[r]! = (coeffs.val[r]!).c0 := by
    intro k
    induction k with
    | zero =>
      intro acc i hi hpre
      have hnot : ¬ (i < 1024#usize) := by change ¬ (i.val < (1024#usize).val); omega
      refine ⟨acc, ?_, fun r hr => hpre r (by omega)⟩
      unfold host_commitment.secure_coefficients_loop; rw [loop]
      unfold host_commitment.secure_coefficients_loop.body
      simp [hnot, bind_ok]
    | succ m ih =>
      intro acc i hi hpre
      have hlt : i < 1024#usize := by change i.val < (1024#usize).val; omega
      have hidx : Array.index_usize coeffs i = ok coeffs.val[i.val]! := by
        obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Array.index_usize_spec coeffs i (by change i.val < coeffs.val.length; omega))
        rw [hx, hxv, getElem!_pos coeffs.val i.val (by omega)]
      have hacc_len : acc.val.length = 1024 := by simpa [h1024v] using acc.property
      obtain ⟨acc1, hupd, hupd_v⟩ := I2.spec_to_ok29 (Array.update_spec acc i (coeffs.val[i.val]!).c0
        (by change i.val < acc.val.length; omega))
      have hacc1_list : acc1.val = acc.val.set i.val (coeffs.val[i.val]!).c0 := by
        rw [hupd_v, Array.set_val_eq]
      have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := usize_add1_eval platform i (by omega)
      obtain ⟨out, hrec, hout_v⟩ := ih acc1 (Usize.wrapping_add i 1#usize) (by rw [hi1]; omega) (fun r hr => by
        rw [hacc1_list]
        by_cases hri : r = i.val
        · subst hri
          rw [getElem!_pos (acc.val.set i.val _) i.val (by rw [List.length_set]; omega), List.getElem_set_self]
        · rw [getElem!_pos (acc.val.set i.val _) r (by rw [List.length_set]; omega),
              List.getElem_set_ne (Ne.symm hri), ← getElem!_pos acc.val r (by omega)]
          exact hpre r (by rw [hi1] at hr; omega))
      refine ⟨out, ?_, hout_v⟩
      unfold host_commitment.secure_coefficients_loop; rw [loop]
      have hbody : host_commitment.secure_coefficients_loop.body coeffs acc i =
          ok (ControlFlow.cont (acc1, Usize.wrapping_add i 1#usize)) := by
        unfold host_commitment.secure_coefficients_loop.body
        simp only [ite_eq_left hlt, hidx, aspis_core.field.wide_exact.WideExact.impl.c0, hupd, lift, bind_ok]
      simp only [hbody, bind_ok]; exact hrec
  exact hloop 1024 (Array.repeat 1024#usize aspis_core.field.QM31.ZERO) 0#usize (by simp) (fun r hr => by simp at hr)

/-! ## 3. `commitment_lanes .C1` and byte-representation alignment -/

theorem commitment_lanes_c1_val (_platform : I1.PlatformWord64)
    (lanes : alloc.vec.Vec Usize)
    (h : host_commitment.commitment_lanes .C1 = ok (.Ok lanes)) :
    lanes.val = [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize,
      7#usize, 8#usize, 9#usize, 10#usize, 11#usize, 12#usize, 13#usize,
      14#usize, 15#usize, 16#usize, 17#usize, 18#usize, 19#usize,
      20#usize, 21#usize, 22#usize, 23#usize, 24#usize, 25#usize, 28#usize] := by
  have h27v : (27#usize).val = 27 := rfl
  unfold host_commitment.commitment_lanes at h
  obtain ⟨r, hfill, h⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok] at h
    have hv_len : v.val.length = 27 := by
      rw [heap_filled_ok_len _ _ _ (by rfl) _ hfill, h27v]
    have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyUsize (alloc.vec.Vec.deref_mut v).1
        (Array.to_slice (Array.make 27#usize [
          0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize,
          7#usize, 8#usize, 9#usize, 10#usize, 11#usize, 12#usize, 13#usize,
          14#usize, 15#usize, 16#usize, 17#usize, 18#usize, 19#usize,
          20#usize, 21#usize, 22#usize, 23#usize, 24#usize, 25#usize, 28#usize])) =
        ok (Array.to_slice (Array.make 27#usize [
          0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize,
          7#usize, 8#usize, 9#usize, 10#usize, 11#usize, 12#usize, 13#usize,
          14#usize, 15#usize, 16#usize, 17#usize, 18#usize, 19#usize,
          20#usize, 21#usize, 22#usize, 23#usize, 24#usize, 25#usize, 28#usize])) := by
      have hlen : (alloc.vec.Vec.deref_mut v).1.len = (Array.to_slice (Array.make 27#usize [
          0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize,
          7#usize, 8#usize, 9#usize, 10#usize, 11#usize, 12#usize, 13#usize,
          14#usize, 15#usize, 16#usize, 17#usize, 18#usize, 19#usize,
          20#usize, 21#usize, 22#usize, 23#usize, 24#usize, 25#usize, 28#usize])).len := by
        apply UScalar.eq_of_val_eq
        have hl1 : (alloc.vec.Vec.deref_mut v).1.len.val = 27 := by
          change v.slice.val.length = 27; exact hv_len
        have hl2 : (Array.to_slice (Array.make 27#usize [
          0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize,
          7#usize, 8#usize, 9#usize, 10#usize, 11#usize, 12#usize, 13#usize,
          14#usize, 15#usize, 16#usize, 17#usize, 18#usize, 19#usize,
          20#usize, 21#usize, 22#usize, 23#usize, 24#usize, 25#usize, 28#usize])).len.val = 27 := by
          simp [Slice.len, Slice.length, Array.to_slice, Array.make]
        omega
      simp only [core.slice.Slice.copy_from_slice, hlen, ite_true]
    obtain ⟨s2, hcp, h⟩ := I1.bind_returns _ _ _ h
    have hs2_eq := Result.ok_injective (hcp.symm.trans hcopy)
    have hl_eq : (alloc.vec.Vec.deref_mut v).2 s2 = lanes := by
      have h1 : core.result.Result.Ok ((alloc.vec.Vec.deref_mut v).2 s2) =
          core.result.Result.Ok lanes := Result.ok_injective h
      cases h1; rfl
    rw [← hl_eq, hs2_eq]
    rfl

end PTOP.R2L.Glue
