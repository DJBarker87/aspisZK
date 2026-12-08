import PlatformWord
import R2LS8WeightsMat

/-!
# Stage 8 `host_commitment.EncodingDomain.evaluate` Exact Value Spec (`R2LS8FoldedEval`)

Proves `encoding_domain_evaluate_spec`: `EncodingDomain.evaluate` on `WideExact` coefficients
of length `256` computes `PTOP.ProtocolRecords.lineEval (n := 256) qVals (domainNode i)` at every
domain index `i < 2^18`.
-/

noncomputable section
namespace PTOP.R2L.S8

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PTOP.R2L PTOP.R2L.C PTOP.R2L.X8 PTOP.QuickPin3
open FieldInstance54

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited aspis_core.field.M31 := ⟨aspis_core.field.M31.ZERO⟩
local instance : Inhabited (alloc.vec.Vec aspis_core.field.M31) := ⟨alloc.vec.Vec.new _⟩

/-- Pure value invariant on `backend.domain : host_commitment.EncodingDomain`:
levels `0..8` have lengths `2^(18-depth)`, canonical `M31` entries, level 0 equals `domainNode`,
and each next level satisfies the circle doubling relation `x_{d+1}[j/2] = 2 * x_d[j]^2 - 1`.
Satisfied by the constant `host_commitment.EncodingDomain.new ()`. -/
structure DomainLevelsValues (d : host_commitment.EncodingDomain)
    (domainNode : Nat → FieldInstance54.WideE) : Prop where
  ok : DomainLevelsOk d
  canon : ∀ (depth : Nat) (hd : depth < 9) (i : Nat) (hi : i < 2 ^ (18 - depth)),
    CanonM31 (d.levels.val[depth]!).val[i]!
  level0 : ∀ (i : Nat) (hi : i < 2 ^ 18),
    algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 (d.levels.val[0]!).val[i]!) =
      domainNode i
  doubling : ∀ (depth : Nat) (hd : depth < 8) (i : Nat) (hi : i < 2 ^ (18 - depth)),
    let x := algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 (d.levels.val[depth]!).val[i]!)
    let xNext := algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 (d.levels.val[depth + 1]!).val[i / 2]!)
    xNext = 2 * x * x - 1

private theorem wide_from_m31_spec (m : aspis_core.field.M31) (hm : CanonM31 m) :
    ∃ y, aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 m = ok y ∧
      CanonWide y ∧
      absWide y = algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 m) := by
  have hp_val : aspis_core.field.P.val = AspisV8R15.ExactTowerBase.P := by
    simp [aspis_core.field.P, AspisV8R15.ExactTowerBase.P]
  have hm_lt : m.val < aspis_core.field.P.val := by rw [hp_val]; exact hm
  have hp_ne : (aspis_core.field.P.val != 0) = true := by rw [hp_val]; decide
  have hrem : m % aspis_core.field.P = ok m := by
    simp only [HMod.hMod, UScalar.rem, hp_ne, ↓reduceIte]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val, BitVec.toNat_umod]
    exact Nat.mod_eq_of_lt hm_lt
  let q : aspis_core.field.QM31 :=
    { c0 := { a := m, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO }
  have hq_c : CanonQM31 q := by
    have hz : CanonM31 aspis_core.field.M31.ZERO := by
      simp [CanonM31, aspis_core.field.M31.ZERO, AspisV8R15.ExactTowerBase.P]
    exact ⟨⟨hm, hz⟩, ⟨by simp [q, CanonM31, aspis_core.field.CM31.ZERO, AspisV8R15.ExactTowerBase.P],
      by simp [q, CanonM31, aspis_core.field.CM31.ZERO, AspisV8R15.ExactTowerBase.P]⟩⟩
  obtain ⟨y, hy, cy, ey⟩ := wide_from_qm31_spec q hq_c
  refine ⟨y, ?_, cy, ?_⟩
  · unfold aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
      aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
      aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
      aspis_core.field.QM31.from_cm31 aspis_core.field.CM31.from_m31
    simp only [hrem, bind_ok]
    exact hy
  · rw [ey]
    have hq_eq : absQ q = algebraMap FieldInstance54.M31 FieldInstance54.QM31 (absM31 m) := by
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
        simp [q, absQ, absQM31, absCM31, absM31, aspis_core.field.CM31.ZERO,
          aspis_core.field.M31.ZERO, Algebra.algebraMap_eq_smul_one]
    rw [hq_eq, ← IsScalarTower.algebraMap_apply]

private theorem lineBasis_two_mul_w (j : Nat) (x : FieldInstance54.WideE) :
    PTOP.ProtocolRecords.lineBasis (2 * j) x =
      PTOP.ProtocolRecords.lineBasis j (2 * x * x - 1) := by
  by_cases hj : j = 0
  · subst hj; unfold PTOP.ProtocolRecords.lineBasis; simp
  · have h2j : 2 * j ≠ 0 := by omega
    conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
    simp [h2j, Nat.mul_div_right _ (by omega : 0 < 2)]

private theorem lineBasis_two_mul_add_one_w (j : Nat) (x : FieldInstance54.WideE) :
    PTOP.ProtocolRecords.lineBasis (2 * j + 1) x =
      x * PTOP.ProtocolRecords.lineBasis j (2 * x * x - 1) := by
  have h2j : 2 * j + 1 ≠ 0 := by omega
  have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
  simp [h2j, hmod, hdiv]

private theorem lineEval_split {m : Nat} (f : Fin (2 * m) → FieldInstance54.WideE)
    (x : FieldInstance54.WideE) :
    PTOP.ProtocolRecords.lineEval (n := 2 * m) f x =
      PTOP.ProtocolRecords.lineEval (n := m) (fun j => f ⟨2 * j.val, by omega⟩) (2 * x * x - 1) +
      x * PTOP.ProtocolRecords.lineEval (n := m) (fun j => f ⟨2 * j.val + 1, by omega⟩) (2 * x * x - 1) := by
  let e : _root_.Equiv (Fin m ⊕ Fin m) (Fin (2 * m)) := {
    toFun := fun z => match z with
      | .inl j => ⟨2 * j.val, by omega⟩
      | .inr j => ⟨2 * j.val + 1, by omega⟩
    invFun := fun i =>
      if h : i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩
      else .inr ⟨i.val / 2, by omega⟩
    left_inv := by
      rintro (j | j)
      · simp [Nat.mul_div_right _ (by omega : 0 < 2)]
      · have h1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * j.val + 1) / 2 = j.val := by omega
        simp [h1, h2]
    right_inv := by
      intro i
      by_cases h : i.val % 2 = 0
      · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega
      · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega
  }
  unfold PTOP.ProtocolRecords.lineEval
  rw [← Fintype.sum_equiv e (fun z => f (e z) * PTOP.ProtocolRecords.lineBasis (e z).val x) _ (fun _ => rfl),
      Fintype.sum_sum_type, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl; intro j _
    dsimp [e]; rw [lineBasis_two_mul_w]
  · apply Finset.sum_congr rfl; intro j _
    dsimp [e]; rw [lineBasis_two_mul_add_one_w]; ring

private theorem split_coefficients_loop_spec (platform : I1.PlatformWord64)
    (coeffs : Slice aspis_core.field.wide_exact.WideExact) (hclen : coeffs.val.length ≤ 256) :
    ∀ (rem : Nat) (even odd : Slice aspis_core.field.wide_exact.WideExact) (j : Usize),
      2 * even.val.length = coeffs.val.length →
      odd.val.length = even.val.length →
      j.val + rem = even.val.length →
      (∀ idx : Nat, idx < j.val →
        even.val[idx]! = coeffs.val[2 * idx]! ∧ odd.val[idx]! = coeffs.val[2 * idx + 1]!) →
      ∃ e' o', host_commitment.split_coefficients_loop coeffs even odd j = ok (e', o') ∧
        e'.val.length = even.val.length ∧ o'.val.length = odd.val.length ∧
        (∀ idx : Nat, idx < even.val.length →
          e'.val[idx]! = coeffs.val[2 * idx]! ∧ o'.val[idx]! = coeffs.val[2 * idx + 1]!) := by
  intro rem
  induction rem with
  | zero =>
    intro even odd j h2e hoe hjr hinv
    have hnot : ¬ (j < Slice.len even) := by
      intro h; change j.val < even.val.length at h; omega
    have hbody : host_commitment.split_coefficients_loop.body coeffs even odd j = ok (.done (even, odd)) := by
      unfold host_commitment.split_coefficients_loop.body; simp only [hnot, ↓reduceIte]
    unfold host_commitment.split_coefficients_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    exact ⟨even, odd, rfl, rfl, rfl, fun idx hidx => hinv idx (by omega)⟩
  | succ rem ih =>
    intro even odd j h2e hoe hjr hinv
    have h2v : (2#usize).val = 2 := rfl
    have hj_lt : j.val < even.val.length := by omega
    have hlt : j < Slice.len even := by change j.val < even.val.length; exact hj_lt
    have hi1 : (Usize.wrapping_mul 2#usize j).val = 2 * j.val := by
      rw [PlatformWord.usize_wrapping_mul_val 2#usize j (by rw [h2v]; omega), h2v]
    have hi3 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize).val = 2 * j.val + 1 := by
      rw [usize_wrapping_add_one_x8 platform _ (by omega), hi1]
    have ht : Slice.index_usize coeffs (Usize.wrapping_mul 2#usize j) = ok coeffs.val[2 * j.val]! := by
      have hl : (Usize.wrapping_mul 2#usize j).val < coeffs.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec coeffs (Usize.wrapping_mul 2#usize j) (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos coeffs.val _ hl, hi1]
    have ht1 : Slice.index_usize coeffs (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize) =
        ok coeffs.val[2 * j.val + 1]! := by
      have hl : (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize).val < coeffs.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec coeffs (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize) (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos coeffs.val _ hl, hi3]
    have hs : Slice.update even j coeffs.val[2 * j.val]! = ok (even.set j coeffs.val[2 * j.val]!) := by
      unfold Slice.update; simp [show j.val < even.val.length from hj_lt]; rfl
    have hs1 : Slice.update odd j coeffs.val[2 * j.val + 1]! = ok (odd.set j coeffs.val[2 * j.val + 1]!) := by
      unfold Slice.update; simp [show j.val < odd.val.length by omega]; rfl
    have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_wrapping_add_one_x8 platform j (by omega)
    have hbody : host_commitment.split_coefficients_loop.body coeffs even odd j =
        ok (.cont (even.set j coeffs.val[2 * j.val]!, odd.set j coeffs.val[2 * j.val + 1]!,
          Usize.wrapping_add j 1#usize)) := by
      unfold host_commitment.split_coefficients_loop.body
      simp only [hlt, ↓reduceIte, ht, hs, ht1, hs1, lift, bind_tc_eq, bind_ok]
    unfold host_commitment.split_coefficients_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    have he_val : (even.set j coeffs.val[2 * j.val]!).val = even.val.set j.val coeffs.val[2 * j.val]! := by
      simp [Slice.set, Slice.setAtNat]
    have ho_val : (odd.set j coeffs.val[2 * j.val + 1]!).val = odd.val.set j.val coeffs.val[2 * j.val + 1]! := by
      simp [Slice.set, Slice.setAtNat]
    have he_len : (even.set j coeffs.val[2 * j.val]!).val.length = even.val.length := by
      rw [he_val, List.length_set]
    have ho_len : (odd.set j coeffs.val[2 * j.val + 1]!).val.length = odd.val.length := by
      rw [ho_val, List.length_set]
    obtain ⟨e', o', hloop, he'l, ho'l, hinv'⟩ :=
      ih (even.set j coeffs.val[2 * j.val]!) (odd.set j coeffs.val[2 * j.val + 1]!)
        (Usize.wrapping_add j 1#usize) (by omega) (by omega) (by omega)
        (by
          intro idx hidx
          rw [hj1] at hidx
          by_cases heq : idx = j.val
          · subst heq
            constructor
            · rw [he_val, getElem!_pos _ _ (by rw [List.length_set]; exact hj_lt),
                  List.getElem_set_self (by rw [List.length_set]; exact hj_lt)]
            · rw [ho_val, getElem!_pos _ _ (by rw [List.length_set]; omega),
                  List.getElem_set_self (by rw [List.length_set]; omega)]
          · constructor
            · rw [he_val, getElem!_pos _ _ (by rw [List.length_set]; omega),
                  List.getElem_set_ne (by omega), ← getElem!_pos even.val idx (by omega)]
              exact (hinv idx (by omega)).1
            · rw [ho_val, getElem!_pos _ _ (by rw [List.length_set]; omega),
                  List.getElem_set_ne (by omega), ← getElem!_pos odd.val idx (by omega)]
              exact (hinv idx (by omega)).2)
    exact ⟨e', o', hloop, by omega, by omega, fun idx hidx => hinv' idx (by omega)⟩

private theorem merge_evaluations_loop_spec (platform : I1.PlatformWord64)
    (nodes : Slice aspis_core.field.M31)
    (a b : Slice aspis_core.field.wide_exact.WideExact)
    (hnlen : nodes.val.length ≤ 2 ^ 18)
    (halen : nodes.val.length = 2 * a.val.length)
    (hblen : nodes.val.length = 2 * b.val.length)
    (hnc : ∀ idx : Nat, idx < nodes.val.length → CanonM31 nodes.val[idx]!)
    (hac : ∀ idx : Nat, idx < a.val.length → CanonWide a.val[idx]!)
    (hbc : ∀ idx : Nat, idx < b.val.length → CanonWide b.val[idx]!) :
    ∀ (rem : Nat) (out : Slice aspis_core.field.wide_exact.WideExact) (j : Usize),
      out.val.length = nodes.val.length →
      j.val + rem = nodes.val.length →
      (∀ idx : Nat, idx < j.val →
        CanonWide out.val[idx]! ∧
        absWide out.val[idx]! =
          absWide a.val[idx / 2]! +
            algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 nodes.val[idx]!) *
              absWide b.val[idx / 2]!) →
      ∃ out', host_commitment.merge_evaluations_loop
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        nodes a b out j = ok out' ∧
        out'.val.length = nodes.val.length ∧
        (∀ idx : Nat, idx < nodes.val.length →
          CanonWide out'.val[idx]! ∧
          absWide out'.val[idx]! =
            absWide a.val[idx / 2]! +
              algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 nodes.val[idx]!) *
                absWide b.val[idx / 2]!) := by
  intro rem
  induction rem with
  | zero =>
    intro out j houtlen hjr hinv
    have hnot : ¬ (j < Slice.len nodes) := by
      intro h; change j.val < nodes.val.length at h; omega
    have hbody : host_commitment.merge_evaluations_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        nodes a b out j = ok (.done out) := by
      unfold host_commitment.merge_evaluations_loop.body; simp only [hnot, ↓reduceIte]
    unfold host_commitment.merge_evaluations_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    exact ⟨out, rfl, houtlen, fun idx hidx => hinv idx (by omega)⟩
  | succ rem ih =>
    intro out j houtlen hjr hinv
    have h2v : (2#usize).val = 2 := rfl
    have hj_lt : j.val < nodes.val.length := by omega
    have hlt : j < Slice.len nodes := by change j.val < nodes.val.length; exact hj_lt
    obtain ⟨i1, hi1, hi1_val⟩ := UScalar.div_spec j (y := 2#usize) (by rw [h2v]; omega)
    have hi1_eq : i1.val = j.val / 2 := by simpa [h2v] using hi1_val
    have ht : Slice.index_usize a i1 = ok a.val[j.val / 2]! := by
      have hl : i1.val < a.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec a i1 (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos a.val _ hl, hi1_eq]
    have hm : Slice.index_usize nodes j = ok nodes.val[j.val]! := by
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec nodes j (by simpa [Slice.length] using hj_lt))
      rw [hx, hval, ← getElem!_pos nodes.val _ hj_lt]
    obtain ⟨t1, ht1, ct1, et1⟩ := wide_from_m31_spec nodes.val[j.val]! (hnc j.val hj_lt)
    have ht2 : Slice.index_usize b i1 = ok b.val[j.val / 2]! := by
      have hl : i1.val < b.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec b i1 (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos b.val _ hl, hi1_eq]
    obtain ⟨t3, ht3, ct3, et3⟩ := wide_mul_spec t1 b.val[j.val / 2]! ct1 (hbc (j.val / 2) (by omega))
    obtain ⟨t4, ht4, ct4, et4⟩ := wide_add_spec a.val[j.val / 2]! t3 (hac (j.val / 2) (by omega)) ct3
    have hs : Slice.update out j t4 = ok (out.set j t4) := by
      unfold Slice.update; simp [show j.val < out.val.length by omega]; rfl
    have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_wrapping_add_one_x8 platform j (by omega)
    have hbody : host_commitment.merge_evaluations_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        nodes a b out j = ok (.cont (out.set j t4, Usize.wrapping_add j 1#usize)) := by
      unfold host_commitment.merge_evaluations_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.mul
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.add
      simp only [hlt, ↓reduceIte, hi1, ht, hm, ht1, ht2, ht3, ht4, hs, lift, bind_tc_eq, bind_ok]
    unfold host_commitment.merge_evaluations_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    have hout_val : (out.set j t4).val = out.val.set j.val t4 := by
      simp [Slice.set, Slice.setAtNat]
    apply ih (out.set j t4) (Usize.wrapping_add j 1#usize) (by rw [hout_val, List.length_set, houtlen]) (by omega)
    intro idx hidx
    rw [hj1] at hidx
    by_cases heq : idx = j.val
    · subst heq
      rw [hout_val, getElem!_pos _ _ (by rw [List.length_set, houtlen]; exact hj_lt),
          List.getElem_set_self (by rw [List.length_set, houtlen]; exact hj_lt)]
      exact ⟨ct4, by rw [et4, et3, et1]⟩
    · rw [hout_val, getElem!_pos _ _ (by rw [List.length_set, houtlen]; omega),
          List.getElem_set_ne (by omega), ← getElem!_pos out.val idx (by omega)]
      exact hinv idx (by omega)

private theorem encoding_domain_evaluate_ind_spec (platform : I1.PlatformWord64)
    (domain : host_commitment.EncodingDomain)
    (domainNode : Nat → FieldInstance54.WideE)
    (hdom : DomainLevelsValues domain domainNode)
    (htry : ∀ (n : Usize), n.val ≤ 262144 →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = []) :
    ∀ (k : Nat), k ≤ 8 →
      ∀ (coeffs : Slice aspis_core.field.wide_exact.WideExact) (depth : Usize),
        depth.val + k = 8 →
        coeffs.val.length = 2 ^ k →
        (∀ j : Fin (2 ^ k), CanonWide coeffs.val[j.val]!) →
        ∃ val, host_commitment.EncodingDomain.evaluate
          aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
          domain coeffs depth = ok (.Ok val) ∧
          val.val.length = 2 ^ (18 - depth.val) ∧
          (∀ i : Nat, i < 2 ^ (18 - depth.val) →
            CanonWide val.val[i]! ∧
            absWide val.val[i]! =
              PTOP.ProtocolRecords.lineEval (n := 2 ^ k)
                (fun j => absWide coeffs.val[j.val]!)
                (algebraMap FieldInstance54.M31 FieldInstance54.WideE
                  (absM31 (domain.levels.val[depth.val]!).val[i]!))) := by
  intro k
  induction k with
  | zero =>
    intro _ coeffs depth hdepth hclen hcc
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have hd_lt : depth.val < domain.levels.val.length := by have := hdom.ok.hlen; omega
    let v := domain.levels.val[depth.val]!
    have hv_len : v.val.length = 2 ^ (18 - depth.val) := by
      have h := hdom.ok.level_len depth.val (by omega)
      simpa [v, getElem!_pos domain.levels.val depth.val hd_lt] using h
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec aspis_core.field.M31))
        domain.levels depth = ok v := by
      have hd_lt' : depth.val < domain.levels.slice.val.length := hd_lt
      have hv_eq : v = domain.levels.slice.val[depth.val]'hd_lt' := by
        dsimp only [v]; exact getElem!_pos domain.levels.val depth.val hd_lt
      rw [hv_eq]
      simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, Slice.index_usize, List.getElem?_eq_getElem hd_lt']
    have hlen_eq1 : Slice.len coeffs = 1#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hclen, h1v])
    have ht0 : Slice.index_usize coeffs 0#usize = ok coeffs.val[0]! := by
      have hl : (0#usize).val < coeffs.val.length := by rw [h0v, hclen]; decide
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec coeffs 0#usize (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos coeffs.val _ hl, h0v]
    have hcount_le : (alloc.vec.Vec.len v).val ≤ 262144 := by
      change v.val.length ≤ 262144; rw [hv_len]; have : 18 - depth.val = 10 := by omega
      rw [this]; decide
    obtain ⟨val, hval, hval_rep⟩ := heap_filled_val_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy (fun _ => rfl)
      (alloc.vec.Vec.len v) coeffs.val[0]! (htry _ hcount_le)
    refine ⟨val, ?_, ?_, ?_⟩
    · rw [host_commitment.EncodingDomain.evaluate]
      simp only [hv_idx, hlen_eq1, ↓reduceIte, ht0, bind_ok]
      exact hval
    · rw [hval_rep, List.length_replicate]; exact hv_len
    · intro i hi
      rw [hval_rep, getElem!_pos _ _ (by rw [List.length_replicate]; exact (by change i < v.val.length; rw [hv_len]; exact hi)),
          List.getElem_replicate]
      refine ⟨hcc ⟨0, by decide⟩, ?_⟩
      unfold PTOP.ProtocolRecords.lineEval
      simp [PTOP.ProtocolRecords.lineBasis]
  | succ m ih =>
    intro hle coeffs depth hdepth hclen hcc
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have hd_lt : depth.val < domain.levels.val.length := by have := hdom.ok.hlen; omega
    let v := domain.levels.val[depth.val]!
    have hv_len : v.val.length = 2 ^ (18 - depth.val) := by
      have h := hdom.ok.level_len depth.val (by omega)
      simpa [v, getElem!_pos domain.levels.val depth.val hd_lt] using h
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec aspis_core.field.M31))
        domain.levels depth = ok v := by
      have hd_lt' : depth.val < domain.levels.slice.val.length := hd_lt
      have hv_eq : v = domain.levels.slice.val[depth.val]'hd_lt' := by
        dsimp only [v]; exact getElem!_pos domain.levels.val depth.val hd_lt
      rw [hv_eq]
      simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, Slice.index_usize, List.getElem?_eq_getElem hd_lt']
    have hne1 : Slice.len coeffs ≠ 1#usize := by
      intro h; have hv := congrArg UScalar.val h
      change coeffs.val.length = (1#usize).val at hv
      rw [hclen, h1v, Nat.pow_succ] at hv
      have := Nat.one_le_two_pow (n := m)
      omega
    obtain ⟨i2, hi2, hi2_val⟩ := UScalar.div_spec (Slice.len coeffs) (y := 2#usize) (by rw [h2v]; omega)
    have hi2_eq : i2.val = 2 ^ m := by
      have h1 : i2.val = coeffs.val.length / 2 := by simpa [h2v] using hi2_val
      rw [hclen, Nat.pow_succ] at h1; omega
    have h2m_le : 2 ^ m ≤ 262144 := by
      have : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨val, hfill_val, hval_rep⟩ := heap_filled_val_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy (fun _ => rfl)
      i2 aspis_core.field.wide_exact.WideExact.ZERO (htry i2 (by omega))
    have hval_len : val.val.length = 2 ^ m := by rw [hval_rep, List.length_replicate, hi2_eq]
    obtain ⟨val1, hfill_val1, hval1_rep⟩ := heap_filled_val_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy (fun _ => rfl)
      (alloc.vec.Vec.len val) aspis_core.field.wide_exact.WideExact.ZERO
      (htry _ (by change val.val.length ≤ 262144; omega))
    have hval1_len : val1.val.length = 2 ^ m := by rw [hval1_rep, List.length_replicate]; exact hval_len
    have hclen_le : coeffs.val.length ≤ 256 := by
      rw [hclen]; have : 2 ^ (m + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega); omega
    obtain ⟨s2, s3, hsplit, hs2_len, hs3_len, hsplit_val⟩ :=
      split_coefficients_loop_spec platform coeffs hclen_le (2 ^ m) val.slice val1.slice 0#usize
        (by change 2 * val.val.length = coeffs.val.length; rw [hval_len, hclen, Nat.pow_succ]; omega)
        (by change val1.val.length = val.val.length; rw [hval1_len, hval_len])
        (by change (0#usize).val + 2 ^ m = val.val.length; rw [h0v, hval_len]; omega)
        (fun _ h => by omega)
    have hd1v : (Usize.wrapping_add depth 1#usize).val = depth.val + 1 :=
      usize_wrapping_add_one_x8 platform depth (by omega)
    let val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact := { slice := s2 }
    let val4 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact := { slice := s3 }
    have hderef_val : ∀ {α : Type} (u : alloc.vec.Vec α), (alloc.vec.Vec.deref u).val = u.val := by
      intro α u; simp [alloc.vec.Vec.deref]
    have hs2_val_len : (alloc.vec.Vec.deref val2).val.length = 2 ^ m := by
      rw [hderef_val]; change s2.val.length = 2 ^ m; rw [hs2_len]; exact hval_len
    have hs3_val_len : (alloc.vec.Vec.deref val4).val.length = 2 ^ m := by
      rw [hderef_val]; change s3.val.length = 2 ^ m; rw [hs3_len]; exact hval1_len
    obtain ⟨val3, hev1, hval3_len, hval3_spec⟩ :=
      ih (by omega) (alloc.vec.Vec.deref val2) (Usize.wrapping_add depth 1#usize) (by omega) hs2_val_len
        (fun j => by
          rw [hderef_val]; change CanonWide s2.val[j.val]!
          rw [(hsplit_val j.val (by change j.val < val.val.length; omega)).1]
          exact hcc ⟨2 * j.val, by rw [Nat.pow_succ]; omega⟩)
    obtain ⟨val5, hev2, hval5_len, hval5_spec⟩ :=
      ih (by omega) (alloc.vec.Vec.deref val4) (Usize.wrapping_add depth 1#usize) (by omega) hs3_val_len
        (fun j => by
          rw [hderef_val]; change CanonWide s3.val[j.val]!
          rw [(hsplit_val j.val (by change j.val < val.val.length; omega)).2]
          exact hcc ⟨2 * j.val + 1, by rw [Nat.pow_succ]; omega⟩)
    have hv_le : (alloc.vec.Vec.len v).val ≤ 262144 := by
      change v.val.length ≤ 262144; rw [hv_len]
      have : 2 ^ (18 - depth.val) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨val6, hfill_val6, hval6_rep⟩ := heap_filled_val_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy (fun _ => rfl)
      (alloc.vec.Vec.len v) aspis_core.field.wide_exact.WideExact.ZERO (htry _ hv_le)
    have hval6_len : val6.val.length = v.val.length := by rw [hval6_rep, List.length_replicate]; rfl
    have h2pow : 2 ^ (18 - depth.val) = 2 * 2 ^ (18 - (depth.val + 1)) := by
      have : 18 - depth.val = (18 - (depth.val + 1)) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    obtain ⟨s10, hmerge, hs10_len, hs10_spec⟩ :=
      merge_evaluations_loop_spec platform (alloc.vec.Vec.deref v)
        (alloc.vec.Vec.deref val3) (alloc.vec.Vec.deref val5)
        (by rw [hderef_val]; exact hv_le)
        (by rw [hderef_val, hderef_val, hv_len, hval3_len, hd1v, h2pow])
        (by rw [hderef_val, hderef_val, hv_len, hval5_len, hd1v, h2pow])
        (fun idx hidx => by
          rw [hderef_val] at hidx ⊢
          exact hdom.canon depth.val (by omega) idx (by omega))
        (fun idx hidx => by
          rw [hderef_val] at hidx ⊢
          exact (hval3_spec idx (by omega)).1)
        (fun idx hidx => by
          rw [hderef_val] at hidx ⊢
          exact (hval5_spec idx (by omega)).1)
        v.val.length val6.slice 0#usize
        (by rw [hderef_val]; exact hval6_len)
        (by rw [hderef_val]; omega)
        (fun _ h => by omega)
    refine ⟨{ slice := s10 }, ?_, ?_, ?_⟩
    · rw [host_commitment.EncodingDomain.evaluate]
      have hderef_bind : ∀ {T R : Type} (u : alloc.vec.Vec T)
          (f : Slice T → (Slice T → alloc.vec.Vec T) → Result R),
          (do let (s, back) ← lift (alloc.vec.Vec.deref_mut u); f s back) =
          f u.slice (fun s => { slice := s }) := by
        intro T R u f; simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_eq, bind_ok]; rfl
      have hpair_bind : ∀ {A B R : Type} {m : Result (A × B)} {a : A} {b : B}
          (_ : m = ok (a, b)) (f : A → B → Result R),
          (do let (x, y) ← m; f x y) = f a b := by
        intro A B R m a b hm f; rw [hm]; simp only [bind_tc_eq, bind_ok]; rfl
      have hlift_bind : ∀ {A R : Type} (x : A) (f : A → Result R),
          (do let y ← lift x; f y) = f x := by
        intro A R x f; simp only [lift, bind_tc_eq, bind_ok]
      dsimp only [val2, val4] at hev1 hev2
      simp only [hv_idx, hne1, ↓reduceIte, hi2,
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.ZERO,
        hfill_val, hfill_val1,
        core.result.Result.Insts.CoreOpsTry.branch,
        host_commitment.split_coefficients, host_commitment.merge_evaluations, bind_ok]
      rw [hderef_bind, hderef_bind, hpair_bind hsplit, hlift_bind]
      simp only [hev1, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [hlift_bind]
      simp only [hev2, hfill_val6, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [hderef_bind]
      simp only [hmerge, bind_ok]
    · change s10.val.length = 2 ^ (18 - depth.val)
      rw [hs10_len, hderef_val]; exact hv_len
    · intro i hi
      have hsp := hs10_spec i (by rw [hderef_val]; omega)
      refine ⟨hsp.1, ?_⟩
      change absWide s10.val[i]! = _
      rw [hsp.2, hderef_val, hderef_val, hderef_val]
      have hi2_lt : i / 2 < 2 ^ (18 - (Usize.wrapping_add depth 1#usize).val) := by rw [hd1v]; omega
      rw [(hval3_spec (i / 2) hi2_lt).2, (hval5_spec (i / 2) hi2_lt).2, hd1v]
      have hdbl := hdom.doubling depth.val (by omega) i hi
      dsimp only at hdbl
      rw [hdbl]
      have hpow_eq : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      let f : Fin (2 * 2 ^ m) → FieldInstance54.WideE :=
        fun j => absWide coeffs.val[j.val]!
      have hsplit_eq := lineEval_split f
        (algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 (domain.levels.val[depth.val]!).val[i]!))
      have hev_fn : (fun j : Fin (2 ^ m) => absWide (alloc.vec.Vec.deref val2).val[j.val]!) =
          (fun j : Fin (2 ^ m) => f ⟨2 * j.val, by omega⟩) := by
        funext j; rw [hderef_val]; change absWide s2.val[j.val]! = _
        rw [(hsplit_val j.val (by change j.val < val.val.length; omega)).1]
      have hodd_fn : (fun j : Fin (2 ^ m) => absWide (alloc.vec.Vec.deref val4).val[j.val]!) =
          (fun j : Fin (2 ^ m) => f ⟨2 * j.val + 1, by omega⟩) := by
        funext j; rw [hderef_val]; change absWide s3.val[j.val]! = _
        rw [(hsplit_val j.val (by change j.val < val.val.length; omega)).2]
      rw [hev_fn, hodd_fn]
      change PTOP.ProtocolRecords.lineEval (fun j => f ⟨2 * j.val, by omega⟩) _ + _ = _
      rw [← hsplit_eq]
      unfold PTOP.ProtocolRecords.lineEval
      have heq_sum : ∑ j : Fin (2 * 2 ^ m), f j * PTOP.ProtocolRecords.lineBasis j.val
            (algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 (domain.levels.val[depth.val]!).val[i]!)) =
          ∑ j : Fin (2 ^ (m + 1)), absWide coeffs.val[j.val]! * PTOP.ProtocolRecords.lineBasis j.val
            (algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 (domain.levels.val[depth.val]!).val[i]!)) := by
        refine Fintype.sum_equiv (finCongr hpow_eq.symm) _ _ (fun j => ?_)
        rfl
      exact heq_sum

/-- Main Stage 8 domain evaluation value theorem: `EncodingDomain.evaluate` on `q1` (length 256)
returns `ok (.Ok val2)` of length `2^18` where every entry `i` equals `lineEval qVals (domainNode i)`. -/
theorem encoding_domain_evaluate_spec (platform : I1.PlatformWord64)
    (domain : host_commitment.EncodingDomain)
    (domainNode : Nat → FieldInstance54.WideE)
    (hdom : DomainLevelsValues domain domainNode)
    (q1 : Slice aspis_core.field.wide_exact.WideExact)
    (hq1_len : q1.val.length = 256)
    (qVals : Fin 256 → FieldInstance54.WideE)
    (hq1_c : ∀ j : Fin 256, CanonWide q1.val[j.val]!)
    (hq1_e : ∀ j : Fin 256, absWide q1.val[j.val]! = qVals j)
    (htry : ∀ (n : Usize), n.val ≤ 262144 →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = []) :
    ∃ val2, host_commitment.EncodingDomain.evaluate
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
      domain q1 0#usize = ok (.Ok val2) ∧
      val2.val.length = 2 ^ 18 ∧
      (∀ i : Fin (2 ^ 18),
        CanonWide val2.val[i.val]! ∧
        absWide val2.val[i.val]! = PTOP.ProtocolRecords.lineEval (n := 256) qVals (domainNode i.val)) := by
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨val2, hval2, hlen, hspec⟩ :=
    encoding_domain_evaluate_ind_spec platform domain domainNode hdom htry
      8 (le_refl 8) q1 0#usize (by omega) hq1_len hq1_c
  refine ⟨val2, hval2, by simpa [h0v] using hlen, fun i => ?_⟩
  obtain ⟨hc, he⟩ := hspec i.val (by simpa [h0v] using i.isLt)
  refine ⟨hc, ?_⟩
  rw [he, h0v, hdom.level0 i.val i.isLt]
  have hfn : (fun j : Fin (2 ^ 8) => absWide q1.val[j.val]!) = qVals := by
    funext j; exact hq1_e j
  rw [hfn]

#print axioms encoding_domain_evaluate_spec

end PTOP.R2L.S8
end
