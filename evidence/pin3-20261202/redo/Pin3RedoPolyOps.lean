import Pin3FoldFinishRound
import Pin3FoldLineValuesLane
import I3InterpolationExact
import I3BoundaryExact
import I3EvaluationExact

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Redo
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.M31 := ⟨aspis_core.field.M31.ZERO⟩

private lemma canonM31_zero : Pin3Fold.CanonM31 aspis_core.field.M31.ZERO := by
  unfold Pin3Fold.CanonM31 aspis_core.field.M31.ZERO M31P; decide

private lemma canonM31_one : Pin3Fold.CanonM31 aspis_core.field.M31.ONE := by
  unfold Pin3Fold.CanonM31 aspis_core.field.M31.ONE M31P; decide

private lemma usize_wrapping_sub_val (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
  have ha : a.val < 2 ^ UScalarTy.Usize.numBits := a.hBounds
  have hb : b.val < 2 ^ UScalarTy.Usize.numBits := b.hBounds
  have h1 : a.val + (2 ^ UScalarTy.Usize.numBits - b.val) = (a.val - b.val) + 2 ^ UScalarTy.Usize.numBits := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma array_index_ok {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    ∃ x, Array.index_usize a i = ok x ∧ x = a.val[i.val]! := by
  have hlen : i.val < a.length := by rw [Array.length, a.property]; exact hi
  refine ⟨a.val[i.val]!, ?_, rfl⟩
  exact I2.array_index_known12 a i a.val[i.val]! hlen (Array.getElem!_Nat_eq a i.val)

private lemma array_update_ok {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) :
    ∃ a', Array.update a i v = ok a' ∧
      ∀ j < n.val, a'.val[j]! = if j = i.val then v else a.val[j]! := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  have hlen' : i.val < a.length := hlen
  have hupd : ∃ a', Array.update a i v = ok a' ∧ a'.val = a.val.set i.val v := by
    simp [Array.update, List.getElem?_eq_getElem hlen]
  obtain ⟨a', ha', hval⟩ := hupd
  refine ⟨a', ha', ?_⟩
  intro j hj
  rw [hval]
  have hj' : j < a.val.length := by rw [a.property]; exact hj
  by_cases hji : j = i.val
  · subst hji
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji),
      List.getElem?_eq_getElem hj', hji]

private lemma array_repeat_getElem! {α : Type} [Inhabited α] (n : Usize) (x : α) (j : Nat)
    (hj : j < n.val) :
    (Array.repeat n x).val[j]! = x := by
  have hval : (Array.repeat n x).val = List.replicate n.val x := by
    simp [Array.repeat, List.replicate]
  rw [hval]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, hj]

/-! ### 1. Totality of `host_sumcheck.interpolate` -/

private theorem basis_cell_total
    (basis : Array aspis_core.field.M31 28#usize)
    (cbasis : ∀ j < 28, Pin3Fold.CanonM31 basis.val[j]!)
    (k : Usize) (hk : k.val < 28) (root : U32) (hroot : Pin3Fold.CanonM31 root) :
    ∃ out, host_sumcheck.basis_cell basis k root = ok out ∧ Pin3Fold.CanonM31 out := by
  unfold host_sumcheck.basis_cell
  have h28 : (28#usize).val = 28 := rfl
  have hshifted : ∃ s, (if k = 0#usize then ok aspis_core.field.M31.ZERO
      else do let i ← lift (Usize.wrapping_sub k 1#usize); Array.index_usize basis i) = ok s ∧
      Pin3Fold.CanonM31 s := by
    by_cases hk0 : k = 0#usize
    · simp only [hk0, ↓reduceIte]
      exact ⟨aspis_core.field.M31.ZERO, rfl, canonM31_zero⟩
    · simp only [hk0, ↓reduceIte, lift, bind_ok]
      have hkpos : 0 < k.val := by
        by_contra h
        exact hk0 (UScalar.eq_of_val_eq (by simp; omega))
      have hsub : (Usize.wrapping_sub k 1#usize).val = k.val - 1 :=
        usize_wrapping_sub_val k 1#usize (by simp; omega)
      obtain ⟨s, hs, hseq⟩ := array_index_ok basis (Usize.wrapping_sub k 1#usize) (by rw [h28, hsub]; omega)
      exact ⟨s, hs, by rw [hseq, hsub]; exact cbasis (k.val - 1) (by omega)⟩
  obtain ⟨s, hs, cs⟩ := hshifted
  rw [hs, bind_ok]
  obtain ⟨m, hm, hmeq⟩ := array_index_ok basis k (by rw [h28]; exact hk)
  rw [hm, bind_ok]
  have cm : Pin3Fold.CanonM31 m := by rw [hmeq]; exact cbasis k.val hk
  obtain ⟨m1, hm1, cm1, _⟩ := m31_mul_spec m root cm hroot
  rw [hm1, bind_ok]
  obtain ⟨res, hres, cres, _⟩ := m31_sub_spec s m1 cs cm1
  exact ⟨res, hres, cres⟩

private theorem multiply_by_root_loop_total
    (root : U32) (hroot : Pin3Fold.CanonM31 root) :
    ∀ (n : Nat) (basis : Array aspis_core.field.M31 28#usize) (k : Usize),
      k.val = n → k.val ≤ 28 →
      (∀ j < 28, Pin3Fold.CanonM31 basis.val[j]!) →
      ∃ out, host_sumcheck.multiply_by_root_loop basis root k = ok out ∧
        ∀ j < 28, Pin3Fold.CanonM31 out.val[j]! := by
  intro n
  induction n with
  | zero =>
    intro basis k hkn _ cbasis
    unfold host_sumcheck.multiply_by_root_loop
    refine ⟨basis, ?_, cbasis⟩
    apply loop_done_step
    unfold host_sumcheck.multiply_by_root_loop.body
    have hng : ¬ (k > 0#usize) := by
      change ¬ (0 < k.val); omega
    simp only [hng, ↓reduceIte]
  | succ m ih =>
    intro basis k hkn hkle cbasis
    have h28 : (28#usize).val = 28 := rfl
    have hgt : k > 0#usize := by change 0 < k.val; omega
    have hk1val : (Usize.wrapping_sub k 1#usize).val = m := by
      rw [usize_wrapping_sub_val k 1#usize (by simp; omega)]
      simp; omega
    obtain ⟨next, hnext, cnext⟩ :=
      basis_cell_total basis cbasis (Usize.wrapping_sub k 1#usize) (by omega) root hroot
    obtain ⟨a, ha, haeq⟩ := array_update_ok basis (Usize.wrapping_sub k 1#usize) next (by rw [h28, hk1val]; omega)
    have ca : ∀ j < 28, Pin3Fold.CanonM31 a.val[j]! := by
      intro j hj
      rw [haeq j (by rw [h28]; exact hj)]
      split_ifs
      · exact cnext
      · exact cbasis j hj
    have hstep : host_sumcheck.multiply_by_root_loop.body root basis k =
        ok (.cont (a, Usize.wrapping_sub k 1#usize)) := by
      unfold host_sumcheck.multiply_by_root_loop.body
      simp only [hgt, ↓reduceIte, lift, bind_ok, hnext, ha]
    obtain ⟨out, hout, cout⟩ := ih a (Usize.wrapping_sub k 1#usize) hk1val (by omega) ca
    exact ⟨out, loop_cont_step _ _ _ _ hstep hout, cout⟩

private theorem lagrange_basis_loop_total (i : Usize) (hi : i.val < 28) :
    ∀ (rem : Nat) (basis : Array aspis_core.field.M31 28#usize) (degree : Usize)
      (den : aspis_core.field.M31) (j : Usize),
      j.val + rem = 28 →
      degree.val ≤ (if i.val < j.val then j.val - 1 else j.val) →
      (∀ t < 28, Pin3Fold.CanonM31 basis.val[t]!) →
      Pin3Fold.CanonM31 den →
      ∃ res, host_sumcheck.lagrange_basis_loop basis i degree den j = ok res ∧
        Pin3Fold.CanonM31 res.1 ∧ ∀ t < 28, Pin3Fold.CanonM31 res.2.val[t]! := by
  intro rem
  induction rem with
  | zero =>
    intro basis degree den j hrem _ cbasis cden
    unfold host_sumcheck.lagrange_basis_loop
    refine ⟨(den, basis), ?_, cden, cbasis⟩
    apply loop_done_step
    unfold host_sumcheck.lagrange_basis_loop.body
    have hnl : ¬ (j < 28#usize) := by change ¬ (j.val < 28); omega
    simp only [hnl, ↓reduceIte]
  | succ m ih =>
    intro basis degree den j hrem hdeg cbasis cden
    have hlt : j < 28#usize := by change j.val < 28; omega
    have hj1val : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_wrapping_add_val j 1#usize (by simp; omega)
    by_cases hij : i = j
    · have hne : (i != j) = false := by simp [hij]
      have hstep : host_sumcheck.lagrange_basis_loop.body i basis degree den j =
          ok (.cont (basis, degree, den, Usize.wrapping_add j 1#usize)) := by
        unfold host_sumcheck.lagrange_basis_loop.body
        simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true, ite_false, bind_ok, lift]
        rfl
      have hdeg' : degree.val ≤ (if i.val < (Usize.wrapping_add j 1#usize).val
          then (Usize.wrapping_add j 1#usize).val - 1 else (Usize.wrapping_add j 1#usize).val) := by
        rw [hj1val]
        have hival : i.val = j.val := congrArg UScalar.val hij
        split_ifs at hdeg ⊢ <;> omega
      obtain ⟨res, hres, cres1, cres2⟩ :=
        ih basis degree den (Usize.wrapping_add j 1#usize) (by omega) hdeg' cbasis cden
      exact ⟨res, loop_cont_step _ _ _ _ hstep hres, cres1, cres2⟩
    · have hne : (i != j) = true := by simp [hij]
      have hne_val : i.val ≠ j.val := fun h => hij (UScalar.eq_of_val_eq h)
      have hdeg26 : degree.val ≤ 26 := by
        split_ifs at hdeg <;> omega
      have hj_u32 : (UScalar.cast .U32 j).val = j.val := by
        rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
      have hi_u32 : (UScalar.cast .U32 i).val = i.val := by
        rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
      have hkval : (Usize.wrapping_add degree 2#usize).val = degree.val + 2 :=
        usize_wrapping_add_val degree 2#usize (by change degree.val + 2 < 4294967296; omega)
      have hdeg1val : (Usize.wrapping_add degree 1#usize).val = degree.val + 1 :=
        usize_wrapping_add_val degree 1#usize (by change degree.val + 1 < 4294967296; omega)
      have hM31P : M31P = 2147483647 := rfl
      obtain ⟨basis2, hbasis2, cbasis2⟩ :=
        multiply_by_root_loop_total (UScalar.cast .U32 j) (by change _ < M31P; rw [hj_u32, hM31P]; omega)
          (degree.val + 2) basis (Usize.wrapping_add degree 2#usize) hkval (by omega) cbasis
      obtain ⟨mm, hmm, cmm, _⟩ :=
        m31_sub_spec (UScalar.cast .U32 i) (UScalar.cast .U32 j)
          (by change _ < M31P; rw [hi_u32, hM31P]; omega)
          (by change _ < M31P; rw [hj_u32, hM31P]; omega)
      obtain ⟨den2, hden2, cden2, _⟩ := m31_mul_spec den mm cden cmm
      have hstep : host_sumcheck.lagrange_basis_loop.body i basis degree den j =
          ok (.cont (basis2, Usize.wrapping_add degree 1#usize, den2, Usize.wrapping_add j 1#usize)) := by
        unfold host_sumcheck.lagrange_basis_loop.body
        simp only [hlt, ↓reduceIte, hne, host_sumcheck.multiply_by_root, lift, bind_ok]
        rw [hbasis2, bind_ok, hmm, bind_ok, hden2, bind_ok, bind_ok]
        rfl
      have hdeg' : (Usize.wrapping_add degree 1#usize).val ≤
          (if i.val < (Usize.wrapping_add j 1#usize).val
            then (Usize.wrapping_add j 1#usize).val - 1 else (Usize.wrapping_add j 1#usize).val) := by
        rw [hdeg1val, hj1val]
        split_ifs at hdeg ⊢ <;> omega
      obtain ⟨res, hres, cres1, cres2⟩ :=
        ih basis2 (Usize.wrapping_add degree 1#usize) den2 (Usize.wrapping_add j 1#usize)
          (by omega) hdeg' cbasis2 cden2
      exact ⟨res, loop_cont_step _ _ _ _ hstep hres, cres1, cres2⟩

private theorem accumulate_scaled_loop_total
    (basis : Array aspis_core.field.M31 28#usize) (scale : aspis_core.field.QM31)
    (cbasis : ∀ j < 28, Pin3Fold.CanonM31 basis.val[j]!)
    (cscale : Pin3Fold.CanonQM31 scale) :
    ∀ (rem : Nat) (out : Array aspis_core.field.QM31 28#usize) (k : Usize),
      k.val + rem = 28 →
      (∀ j < 28, Pin3Fold.CanonQM31 out.val[j]!) →
      ∃ res, host_sumcheck.accumulate_scaled_loop out basis scale k = ok res ∧
        ∀ j < 28, Pin3Fold.CanonQM31 res.val[j]! := by
  intro rem
  induction rem with
  | zero =>
    intro out k hrem cout
    unfold host_sumcheck.accumulate_scaled_loop
    refine ⟨out, ?_, cout⟩
    apply loop_done_step
    unfold host_sumcheck.accumulate_scaled_loop.body
    have hnl : ¬ (k < 28#usize) := by change ¬ (k.val < 28); omega
    simp only [hnl, ↓reduceIte]
  | succ m ih =>
    intro out k hrem cout
    have h28 : (28#usize).val = 28 := rfl
    have hlt : k < 28#usize := by change k.val < 28; omega
    obtain ⟨q, hq, hqeq⟩ := array_index_ok out k (by rw [h28]; omega)
    obtain ⟨mm, hmm, hmmeq⟩ := array_index_ok basis k (by rw [h28]; omega)
    have cq : Pin3Fold.CanonQM31 q := by rw [hqeq]; exact cout k.val (by omega)
    have cmm : Pin3Fold.CanonM31 mm := by rw [hmmeq]; exact cbasis k.val (by omega)
    obtain ⟨q1, hq1, cq1, _⟩ := qm31_mul_m31_spec scale mm cscale cmm
    obtain ⟨q2, hq2, cq2, _⟩ := qm31_add_spec q q1 cq cq1
    obtain ⟨a, ha, haeq⟩ := array_update_ok out k q2 (by rw [h28]; omega)
    have ca : ∀ j < 28, Pin3Fold.CanonQM31 a.val[j]! := by
      intro j hj
      rw [haeq j (by rw [h28]; exact hj)]
      split_ifs
      · exact cq2
      · exact cout j hj
    have hk1val : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      usize_wrapping_add_val k 1#usize (by simp; omega)
    have hstep : host_sumcheck.accumulate_scaled_loop.body basis scale out k =
        ok (.cont (a, Usize.wrapping_add k 1#usize)) := by
      unfold host_sumcheck.accumulate_scaled_loop.body
      simp only [hlt, ↓reduceIte, hq, hmm, hq1, hq2, ha, lift, bind_ok]
    obtain ⟨res, hres, cres⟩ := ih a (Usize.wrapping_add k 1#usize) (by omega) ca
    exact ⟨res, loop_cont_step _ _ _ _ hstep hres, cres⟩

private theorem interpolate_loop_total (platform : I1.PlatformWord64)
    (values : Array aspis_core.field.QM31 28#usize)
    (cvals : ∀ j < 28, Pin3Fold.CanonQM31 values.val[j]!) :
    ∀ (rem : Nat) (out : Array aspis_core.field.QM31 28#usize) (i : Usize),
      i.val + rem = 28 →
      (∀ j < 28, Pin3Fold.CanonQM31 out.val[j]!) →
      ∃ res, host_sumcheck.interpolate_loop values out i = ok res ∧
        ∀ j < 28, Pin3Fold.CanonQM31 res.val[j]! := by
  intro rem
  induction rem with
  | zero =>
    intro out i hrem cout
    unfold host_sumcheck.interpolate_loop
    refine ⟨out, ?_, cout⟩
    apply loop_done_step
    unfold host_sumcheck.interpolate_loop.body
    have hnl : ¬ (i < 28#usize) := by change ¬ (i.val < 28); omega
    simp only [hnl, ↓reduceIte]
  | succ m ih =>
    intro out i hrem cout
    have h28 : (28#usize).val = 28 := rfl
    have hlt : i < 28#usize := by change i.val < 28; omega
    obtain ⟨basis1, hbasis1, hbasis1eq⟩ :=
      array_update_ok (Array.repeat 28#usize aspis_core.field.M31.ZERO) 0#usize aspis_core.field.M31.ONE (by decide)
    have cbasis1 : ∀ t < 28, Pin3Fold.CanonM31 basis1.val[t]! := by
      intro t ht
      rw [hbasis1eq t (by rw [h28]; exact ht)]
      split_ifs
      · exact canonM31_one
      · rw [array_repeat_getElem! 28#usize aspis_core.field.M31.ZERO t (by rw [h28]; exact ht)]
        exact canonM31_zero
    obtain ⟨⟨den, basis2⟩, hlag, cden, cbasis2⟩ :=
      lagrange_basis_loop_total i (by omega) 28 basis1 0#usize aspis_core.field.M31.ONE 0#usize
        (by decide) (by split_ifs <;> simp) cbasis1 canonM31_one
    have hlag' : host_sumcheck.lagrange_basis basis1 i = ok (den, basis2) := hlag
    obtain ⟨_, _, _, _, hnd⟩ := I3.lagrange_basis_refines platform i basis1 basis2 den (by omega) hbasis1 hlag'
    obtain ⟨q, hq, hqeq⟩ := array_index_ok values i (by rw [h28]; omega)
    have cq : Pin3Fold.CanonQM31 q := by rw [hqeq]; exact cvals i.val (by omega)
    obtain ⟨invd, hinvd, cinvd, _⟩ := PVQM31.m31_inv_refines den cden hnd
    obtain ⟨scale, hscale, cscale, _⟩ := qm31_mul_m31_spec q invd cq cinvd
    obtain ⟨out1, hout1, cout1⟩ :=
      accumulate_scaled_loop_total basis2 scale cbasis2 cscale 28 out 0#usize (by decide) cout
    have hi1val : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize (by simp; omega)
    have hstep : host_sumcheck.interpolate_loop.body values out i =
        ok (.cont (out1, Usize.wrapping_add i 1#usize)) := by
      unfold host_sumcheck.interpolate_loop.body
      simp only [hlt, ↓reduceIte, hbasis1, hlag', bind_tc_eq, bind_ok]
      refine Eq.trans (b := do
        let q ← Array.index_usize values i
        let m ← aspis_core.field.M31.inv den
        let scale ← aspis_core.field.QM31.mul_m31 q m
        let out1 ← host_sumcheck.accumulate_scaled out basis2 scale
        let i1 ← lift (Usize.wrapping_add i 1#usize)
        ok (ControlFlow.cont (out1, i1))) rfl ?_
      simp only [hq, hinvd, hscale, host_sumcheck.accumulate_scaled, hout1, lift, bind_tc_eq, bind_ok]
    obtain ⟨res, hres, cres⟩ := ih out1 (Usize.wrapping_add i 1#usize) (by omega) cout1
    exact ⟨res, loop_cont_step _ _ _ _ hstep hres, cres⟩

theorem interpolate_total (platform : I1.PlatformWord64)
    (values : Array aspis_core.field.QM31 28#usize)
    (cvals : ∀ j < 28, Pin3Fold.CanonQM31 values.val[j]!) :
    ∃ coeffs, host_sumcheck.interpolate values = ok coeffs ∧
      ∀ j < 28, Pin3Fold.CanonQM31 coeffs.val[j]! := by
  unfold host_sumcheck.interpolate
  apply interpolate_loop_total platform values cvals 28 _ 0#usize (by decide)
  intro j hj
  rw [array_repeat_getElem! 28#usize aspis_core.field.QM31.ZERO j (by exact hj)]
  exact qm31_zero_canon

/-! ### 2. Totality of `state_only_boundary_sum` -/

private theorem boundary_sum_loop_total (s : Slice aspis_core.field.QM31) :
    ∀ (rem : Nat) (idx : Nat) (limbs : Array U64 4#usize) (bound : Nat),
      idx + rem = s.length →
      (∀ l < 4, limbs.val[l]!.val ≤ bound) →
      bound + rem * (2 ^ 32 - 1) < (2 * M31P) * (2 * M31P) →
      ∃ out, aspis_core.state_only_sumcheck.state_only_boundary_sum_loop { slice := s, i := idx } limbs = ok out ∧
        ∀ l < 4, out.val[l]!.val < (2 * M31P) * (2 * M31P) := by
  intro rem
  induction rem with
  | zero =>
    intro idx limbs bound hrem hbd hlt
    unfold aspis_core.state_only_sumcheck.state_only_boundary_sum_loop
    refine ⟨limbs, ?_, fun l hl => by have := hbd l hl; omega⟩
    apply loop_done_step
    unfold aspis_core.state_only_sumcheck.state_only_boundary_sum_loop.body
    have hge : ¬ (idx < s.length) := by omega
    simp [core.slice.iter.IteratorSliceIter.next, hge]
  | succ m ih =>
    intro idx limbs bound hrem hbd hlt
    have h4 : (4#usize).val = 4 := rfl
    have hidx : idx < s.length := by omega
    have hlen : idx < s.val.length := hidx
    let coeff := s.val[idx]
    have hnext : core.slice.iter.IteratorSliceIter.next { slice := s, i := idx } =
        ok (some coeff, { slice := s, i := idx + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      simp [hidx, List.getElem?_eq_getElem hlen, coeff]
    obtain ⟨v0, hv0, hv0eq⟩ := array_index_ok limbs 0#usize (by decide)
    let s0 := U64.wrapping_add v0 (core.convert.num.FromU64U32.from coeff.c0.a)
    obtain ⟨limbs1, hl1, hl1eq⟩ := array_update_ok limbs 0#usize s0 (by decide)
    obtain ⟨v1, hv1, hv1eq⟩ := array_index_ok limbs1 1#usize (by decide)
    let s1 := U64.wrapping_add v1 (core.convert.num.FromU64U32.from coeff.c0.b)
    obtain ⟨limbs2, hl2, hl2eq⟩ := array_update_ok limbs1 1#usize s1 (by decide)
    obtain ⟨v2, hv2, hv2eq⟩ := array_index_ok limbs2 2#usize (by decide)
    let s2 := U64.wrapping_add v2 (core.convert.num.FromU64U32.from coeff.c1.a)
    obtain ⟨limbs3, hl3, hl3eq⟩ := array_update_ok limbs2 2#usize s2 (by decide)
    obtain ⟨v3, hv3, hv3eq⟩ := array_index_ok limbs3 3#usize (by decide)
    let s3 := U64.wrapping_add v3 (core.convert.num.FromU64U32.from coeff.c1.b)
    obtain ⟨limbs4, hl4, hl4eq⟩ := array_update_ok limbs3 3#usize s3 (by decide)
    have hstep : aspis_core.state_only_sumcheck.state_only_boundary_sum_loop.body { slice := s, i := idx } limbs =
        ok (.cont ({ slice := s, i := idx + 1 }, limbs4)) := by
      unfold aspis_core.state_only_sumcheck.state_only_boundary_sum_loop.body
      simp only [hnext, bind_tc_eq, bind_ok]
      refine Eq.trans (b := do
        let i1 ← lift (core.convert.num.FromU64U32.from coeff.c0.a)
        let i2 ← Array.index_usize limbs 0#usize
        let i3 ← lift (U64.wrapping_add i2 i1)
        let limbs1 ← Array.update limbs 0#usize i3
        let i5 ← lift (core.convert.num.FromU64U32.from coeff.c0.b)
        let i6 ← Array.index_usize limbs1 1#usize
        let i7 ← lift (U64.wrapping_add i6 i5)
        let limbs2 ← Array.update limbs1 1#usize i7
        let i9 ← lift (core.convert.num.FromU64U32.from coeff.c1.a)
        let i10 ← Array.index_usize limbs2 2#usize
        let i11 ← lift (U64.wrapping_add i10 i9)
        let limbs3 ← Array.update limbs2 2#usize i11
        let i13 ← lift (core.convert.num.FromU64U32.from coeff.c1.b)
        let i14 ← Array.index_usize limbs3 3#usize
        let i15 ← lift (U64.wrapping_add i14 i13)
        let a ← Array.update limbs3 3#usize i15
        ok (ControlFlow.cont ({ slice := s, i := idx + 1 }, a))) rfl ?_
      dsimp only [s0, s1, s2, s3] at hl1 hl2 hl3 hl4
      simp only [lift, hv0, hl1, hv1, hl2, hv2, hl3, hv3, hl4, bind_tc_eq, bind_ok]
    have hfrom : ∀ u : U32, (core.convert.num.FromU64U32.from u).val ≤ 2 ^ 32 - 1 := by
      intro u
      have hu := u.bv.isLt
      change u.val < 2 ^ 32 at hu
      have hcast : (core.convert.num.FromU64U32.from u).val = u.val := by
        change (BitVec.setWidth 64 u.bv).toNat = u.bv.toNat
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      omega
    have hwadd : ∀ (x : U64) (u : U32), x.val ≤ bound →
        (U64.wrapping_add x (core.convert.num.FromU64U32.from u)).val ≤ bound + (2 ^ 32 - 1) := by
      intro x u hx
      have hfu := hfrom u
      have hM31P : M31P = 2147483647 := rfl
      rw [hM31P] at hlt
      have hge1 : 1 * (2 ^ 32 - 1) ≤ (m + 1) * (2 ^ 32 - 1) := Nat.mul_le_mul_right _ (by omega)
      rw [U64.wrapping_add_val_eq, UScalar.size_def]
      simp only [UScalarTy.numBits]
      have hlt64 : x.val + (core.convert.num.FromU64U32.from u).val < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64]; omega
    have hbd4 : ∀ l < 4, limbs4.val[l]!.val ≤ bound + (2 ^ 32 - 1) := by
      intro l hl
      have hv1' : v1.val ≤ bound := by
        rw [hv1eq, show (1#usize).val = 1 from rfl, hl1eq 1 (by decide), show (0#usize).val = 0 from rfl]
        simp only [Nat.one_ne_zero, ↓reduceIte]; exact hbd 1 (by decide)
      have hv2' : v2.val ≤ bound := by
        rw [hv2eq, show (2#usize).val = 2 from rfl, hl2eq 2 (by decide), show (1#usize).val = 1 from rfl]
        simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        rw [hl1eq 2 (by decide), show (0#usize).val = 0 from rfl]
        simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte]; exact hbd 2 (by decide)
      have hv3' : v3.val ≤ bound := by
        rw [hv3eq, show (3#usize).val = 3 from rfl, hl3eq 3 (by decide), show (2#usize).val = 2 from rfl]
        simp only [show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        rw [hl2eq 3 (by decide), show (1#usize).val = 1 from rfl]
        simp only [show (3 : Nat) ≠ 1 by decide, ↓reduceIte]
        rw [hl1eq 3 (by decide), show (0#usize).val = 0 from rfl]
        simp only [show (3 : Nat) ≠ 0 by decide, ↓reduceIte]; exact hbd 3 (by decide)
      rw [hl4eq l (by rw [h4]; exact hl)]
      split_ifs with h3
      · exact hwadd v3 coeff.c1.b hv3'
      · rw [hl3eq l (by rw [h4]; exact hl)]
        split_ifs with h2
        · exact hwadd v2 coeff.c1.a hv2'
        · rw [hl2eq l (by rw [h4]; exact hl)]
          split_ifs with h1
          · exact hwadd v1 coeff.c0.b hv1'
          · rw [hl1eq l (by rw [h4]; exact hl)]
            split_ifs with h0
            · exact hwadd v0 coeff.c0.a (by rw [hv0eq]; exact hbd 0 (by decide))
            · simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
                show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl] at h0 h1 h2 h3
              omega
    obtain ⟨out, hout, cout⟩ := ih (idx + 1) limbs4 (bound + (2 ^ 32 - 1)) (by omega) hbd4 (by
      have : (m + 1) * (2 ^ 32 - 1) = (2 ^ 32 - 1) + m * (2 ^ 32 - 1) := by ring
      omega)
    exact ⟨out, loop_cont_step _ _ _ _ hstep hout, cout⟩

theorem boundary_sum_total (poly : Array aspis_core.field.QM31 28#usize) :
    ∃ out, aspis_core.state_only_sumcheck.state_only_boundary_sum poly = ok out := by
  unfold aspis_core.state_only_sumcheck.state_only_boundary_sum
  obtain ⟨first, hfirst, _⟩ := array_index_ok poly 0#usize (by decide)
  rw [hfirst, bind_ok]
  simp only [lift, bind_ok]
  have hslice : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice aspis_core.field.QM31)) poly { start := 1#usize } =
      ok (Slice.drop poly.to_slice 1#usize) := by
    simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, Array.to_slice, poly.property]
  rw [hslice, bind_ok]
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  have hslen : (Slice.drop poly.to_slice 1#usize).length = 27 := by
    simp [Slice.drop, Array.to_slice, Slice.from_val, Slice.length, poly.property]
  have hmul2 : ∀ u : U32, (U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from u)).val ≤ 2 * (2 ^ 32 - 1) := by
    intro u
    have hu := u.bv.isLt
    change u.val < 2 ^ 32 at hu
    have hcast : (core.convert.num.FromU64U32.from u).val = u.val := by
      change (BitVec.setWidth 64 u.bv).toNat = u.bv.toNat
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [U64.wrapping_mul_val_eq, UScalar.size_def, hcast]
    simp only [UScalarTy.numBits, show (2#u64).val = 2 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hbd0 : ∀ l < 4, (Array.make 4#usize [
      U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c0.a),
      U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c0.b),
      U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c1.a),
      U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c1.b)
    ]).val[l]!.val ≤ 2 * (2 ^ 32 - 1) := by
    intro l hl
    interval_cases l
    · exact hmul2 first.c0.a
    · exact hmul2 first.c0.b
    · exact hmul2 first.c1.a
    · exact hmul2 first.c1.b
  obtain ⟨limbs, hloop, hlimbs⟩ :=
    boundary_sum_loop_total (Slice.drop poly.to_slice 1#usize) 27 0 _ (2 * (2 ^ 32 - 1))
      (by omega) hbd0 (by unfold M31P; omega)
  rw [hloop, bind_ok]
  obtain ⟨v0, hv0, hv0eq⟩ := array_index_ok limbs 0#usize (by decide)
  obtain ⟨v1, hv1, hv1eq⟩ := array_index_ok limbs 1#usize (by decide)
  obtain ⟨v2, hv2, hv2eq⟩ := array_index_ok limbs 2#usize (by decide)
  obtain ⟨v3, hv3, hv3eq⟩ := array_index_ok limbs 3#usize (by decide)
  obtain ⟨m0, hm0, _, _⟩ := reduce_u64_spec v0 (by rw [hv0eq]; exact hlimbs 0 (by decide))
  obtain ⟨m1, hm1, _, _⟩ := reduce_u64_spec v1 (by rw [hv1eq]; exact hlimbs 1 (by decide))
  obtain ⟨m2, hm2, _, _⟩ := reduce_u64_spec v2 (by rw [hv2eq]; exact hlimbs 2 (by decide))
  obtain ⟨m3, hm3, _, _⟩ := reduce_u64_spec v3 (by rw [hv3eq]; exact hlimbs 3 (by decide))
  rw [hv0, bind_ok]
  have hm0' : aspis_core.field.M31.reduce_u64 v0 = ok m0 := by unfold aspis_core.field.M31.reduce_u64; rw [hm0, bind_ok]
  have hm1' : aspis_core.field.M31.reduce_u64 v1 = ok m1 := by unfold aspis_core.field.M31.reduce_u64; rw [hm1, bind_ok]
  have hm2' : aspis_core.field.M31.reduce_u64 v2 = ok m2 := by unfold aspis_core.field.M31.reduce_u64; rw [hm2, bind_ok]
  have hm3' : aspis_core.field.M31.reduce_u64 v3 = ok m3 := by unfold aspis_core.field.M31.reduce_u64; rw [hm3, bind_ok]
  rw [hm0', bind_ok, hv1, bind_ok, hm1', bind_ok]
  simp only [aspis_core.field.CM31.new, bind_ok]
  rw [hv2, bind_ok, hm2', bind_ok, hv3, bind_ok, hm3', bind_ok]
  exact ⟨_, rfl⟩

/-! ### 3. Totality of `evaluate_state_only_polynomial` -/

private lemma canonQM31_to_sumProducts (q : aspis_core.field.QM31) (hq : Pin3Fold.CanonQM31 q) :
    I3SumProducts.CanonicalQM31 q :=
  hq

private theorem evaluate_block_total
    (poly : Array aspis_core.field.QM31 28#usize)
    (powers : Array aspis_core.field.QM31 3#usize)
    (cpoly : ∀ j < 28, Pin3Fold.CanonQM31 poly.val[j]!)
    (cpow : ∀ j < 3, Pin3Fold.CanonQM31 powers.val[j]!)
    (k : Usize) (hk : k.val < 7) :
    ∃ out,
      aspis_core.state_only_sumcheck.evaluate_state_only_polynomial.closure.Insts.CoreOpsFunctionFnTupleUsizeQM31.call
        (poly, powers) k = ok out ∧ Pin3Fold.CanonQM31 out := by
  unfold aspis_core.state_only_sumcheck.evaluate_state_only_polynomial.closure.Insts.CoreOpsFunctionFnTupleUsizeQM31.call
  simp only [lift, bind_ok]
  have h28 : (28#usize).val = 28 := rfl
  let s := Usize.wrapping_mul 4#usize k
  have hs : s.val = 4 * k.val := usize_wrapping_mul_val 4#usize k (by change 4 * k.val < 4294967296; omega)
  have hs1 : (Usize.wrapping_add s 1#usize).val = 4 * k.val + 1 := by
    rw [usize_wrapping_add_val s 1#usize (by rw [hs, show (1#usize).val = 1 from rfl]; omega), hs]; rfl
  have hs2 : (Usize.wrapping_add s 2#usize).val = 4 * k.val + 2 := by
    rw [usize_wrapping_add_val s 2#usize (by rw [hs, show (2#usize).val = 2 from rfl]; omega), hs]; rfl
  have hs3 : (Usize.wrapping_add s 3#usize).val = 4 * k.val + 3 := by
    rw [usize_wrapping_add_val s 3#usize (by rw [hs, show (3#usize).val = 3 from rfl]; omega), hs]; rfl
  obtain ⟨q0, hq0, hq0eq⟩ := array_index_ok poly s (by rw [h28, hs]; omega)
  obtain ⟨q1, hq1, hq1eq⟩ := array_index_ok poly (Usize.wrapping_add s 1#usize) (by rw [h28, hs1]; omega)
  obtain ⟨q2, hq2, hq2eq⟩ := array_index_ok poly (Usize.wrapping_add s 2#usize) (by rw [h28, hs2]; omega)
  obtain ⟨q3, hq3, hq3eq⟩ := array_index_ok poly (Usize.wrapping_add s 3#usize) (by rw [h28, hs3]; omega)
  have cq0 : Pin3Fold.CanonQM31 q0 := by rw [hq0eq, hs]; exact cpoly _ (by omega)
  have cq1 : Pin3Fold.CanonQM31 q1 := by rw [hq1eq, hs1]; exact cpoly _ (by omega)
  have cq2 : Pin3Fold.CanonQM31 q2 := by rw [hq2eq, hs2]; exact cpoly _ (by omega)
  have cq3 : Pin3Fold.CanonQM31 q3 := by rw [hq3eq, hs3]; exact cpoly _ (by omega)
  have hLeft : I3SumProducts.CanonicalQM31Array powers := by
    intro i hi
    have hi3 : i < 3 := by change i < (3#usize).val at hi; exact hi
    have hlen : i < powers.val.length := by rw [powers.property]; exact hi3
    have h := cpow i hi3
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen] at h
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact canonQM31_to_sumProducts _ h
  have hRight : I3SumProducts.CanonicalQM31Array (Array.make 3#usize [q1, q2, q3]) := by
    intro i hi
    have hi3 : i < 3 := by change i < (3#usize).val at hi; exact hi
    interval_cases i
    · exact canonQM31_to_sumProducts _ cq1
    · exact canonQM31_to_sumProducts _ cq2
    · exact canonQM31_to_sumProducts _ cq3
  obtain ⟨q4, hq4, cq4, _⟩ := I3SumProducts.extracted_qm31_sum_products3_corresponds powers (Array.make 3#usize [q1, q2, q3]) hLeft hRight
  have cq4' : Pin3Fold.CanonQM31 q4 := cq4
  obtain ⟨res, hres, cres, _⟩ := qm31_add_spec q0 q4 cq0 cq4'
  refine ⟨res, ?_, cres⟩
  refine Eq.trans (b := do
    let q ← Array.index_usize poly s
    let q1 ← Array.index_usize poly (Usize.wrapping_add s 1#usize)
    let q2 ← Array.index_usize poly (Usize.wrapping_add s 2#usize)
    let q3 ← Array.index_usize poly (Usize.wrapping_add s 3#usize)
    let q4 ← aspis_core.field.qm31_sum_products3 powers (Array.make 3#usize [q1, q2, q3])
    aspis_core.field.QM31.add q q4) rfl ?_
  rw [hq0, bind_ok, hq1, bind_ok, hq2, bind_ok, hq3, bind_ok, hq4, bind_ok]
  exact hres

private theorem evaluate_loop_total
    (poly : Array aspis_core.field.QM31 28#usize)
    (powers : Array aspis_core.field.QM31 3#usize)
    (prep : aspis_core.field.PreparedQm31Multiplier) (v : Pin3Fold.QM31Exact)
    (cpoly : ∀ j < 28, Pin3Fold.CanonQM31 poly.val[j]!)
    (cpow : ∀ j < 3, Pin3Fold.CanonQM31 powers.val[j]!)
    (hprep : I3.PreparedQ prep v) :
    ∀ (n : Nat) (acc : aspis_core.field.QM31) (block : Usize),
      block.val = n → block.val ≤ 6 → Pin3Fold.CanonQM31 acc →
      ∃ out, aspis_core.state_only_sumcheck.evaluate_state_only_polynomial_loop powers prep poly acc block = ok out := by
  intro n
  induction n with
  | zero =>
    intro acc block hbn _ _
    unfold aspis_core.state_only_sumcheck.evaluate_state_only_polynomial_loop
    refine ⟨acc, ?_⟩
    apply loop_done_step
    unfold aspis_core.state_only_sumcheck.evaluate_state_only_polynomial_loop.body
    have hng : ¬ (block > 0#usize) := by change ¬ (0 < block.val); omega
    simp only [hng, ↓reduceIte]
  | succ m ih =>
    intro acc block hbn hble cacc
    have hgt : block > 0#usize := by change 0 < block.val; omega
    have hb1val : (Usize.wrapping_sub block 1#usize).val = m := by
      rw [usize_wrapping_sub_val block 1#usize (by simp; omega)]
      simp; omega
    obtain ⟨q, hq, cq, _⟩ := I3.prepared_qm31_mul prep v hprep acc cacc
    obtain ⟨q1, hq1, cq1⟩ :=
      evaluate_block_total poly powers cpoly cpow (Usize.wrapping_sub block 1#usize) (by omega)
    obtain ⟨acc1, hacc1, cacc1, _⟩ := qm31_add_spec q q1 cq cq1
    have hstep : aspis_core.state_only_sumcheck.evaluate_state_only_polynomial_loop.body
        powers prep poly acc block = ok (.cont (acc1, Usize.wrapping_sub block 1#usize)) := by
      unfold aspis_core.state_only_sumcheck.evaluate_state_only_polynomial_loop.body
      simp only [hgt, ↓reduceIte, lift, bind_ok, hq, hq1, hacc1]
    obtain ⟨out, hout⟩ := ih acc1 (Usize.wrapping_sub block 1#usize) hb1val (by omega) cacc1
    exact ⟨out, loop_cont_step _ _ _ _ hstep hout⟩

theorem evaluate_polynomial_total
    (poly : Array aspis_core.field.QM31 28#usize) (chal : aspis_core.field.QM31)
    (cpoly : ∀ j < 28, Pin3Fold.CanonQM31 poly.val[j]!)
    (cchal : Pin3Fold.CanonQM31 chal) :
    ∃ out, aspis_core.state_only_sumcheck.evaluate_state_only_polynomial poly chal = ok out := by
  unfold aspis_core.state_only_sumcheck.evaluate_state_only_polynomial
  obtain ⟨x2, hx2, cx2, _⟩ := PVQM31.qm31_square_refines chal cchal
  obtain ⟨x3, hx3, cx3, _⟩ := PVQM31.qm31_mul_refines chal x2 cchal cx2
  obtain ⟨x4, hx4, cx4, _⟩ := PVQM31.qm31_square_refines x2 cx2
  obtain ⟨prep, hprep, hprepQ⟩ := I3.prepare_qm31 x4 cx4
  have cpow : ∀ j < 3, Pin3Fold.CanonQM31 (Array.make 3#usize [chal, x2, x3]).val[j]! := by
    intro j hj
    interval_cases j
    · exact cchal
    · exact cx2
    · exact cx3
  obtain ⟨acc0, hacc0, cacc0⟩ := evaluate_block_total poly _ cpoly cpow 6#usize (by decide)
  obtain ⟨out, hout⟩ := evaluate_loop_total poly _ prep (Pin3Fold.absQM31 x4) cpoly cpow hprepQ 6 acc0 6#usize rfl (by decide) cacc0
  rw [hx2, bind_ok, hx3, bind_ok, hx4, bind_ok, hprep, bind_ok, hacc0, bind_ok]
  exact ⟨out, hout⟩

/-! ### 4. Discharge of `Pin3Fold.PolyOpsSpec` -/

theorem poly_ops_spec (platform : I1.PlatformWord64) : Pin3Fold.PolyOpsSpec := by
  refine ⟨?_⟩
  intro values P hdeg cvals hsample
  have hmem_vals : ∀ x ∈ values.val, PVQM31.CanonQM31 x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj28 : j < 28 := by have hl : values.val.length = 28 := values.property; omega
    have h := cvals j hj28
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h
    exact h
  obtain ⟨coeffs, hcoeffs, ccoeffs⟩ := interpolate_total platform values cvals
  have hmem_coeffs : ∀ x ∈ coeffs.val, PVQM31.CanonQM31 x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj28 : j < 28 := by have hl : coeffs.val.length = 28 := coeffs.property; omega
    have h := ccoeffs j hj28
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h
    exact h
  have hqpoly : I3.qpoly coeffs = P := by
    apply I3.interpolate_exact platform values coeffs hmem_vals hcoeffs P hdeg
    intro i
    have hlen : i.val < values.val.length := by have hl : values.val.length = 28 := values.property; omega
    have h := hsample i.val i.isLt
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen] at h
    rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    exact h
  obtain ⟨boundary, hboundary⟩ := boundary_sum_total coeffs
  obtain ⟨cbnd, ebnd⟩ := I3.boundary_sum_exact coeffs boundary hboundary
  rw [hqpoly] at ebnd
  refine ⟨coeffs, boundary, hcoeffs, ccoeffs, hboundary, cbnd, ebnd, ?_⟩
  intro chal cchal
  obtain ⟨evalOut, heval⟩ := evaluate_polynomial_total coeffs chal ccoeffs cchal
  obtain ⟨ceval, eeval⟩ := I3.evaluate_polynomial_exact platform coeffs chal evalOut hmem_coeffs cchal heval
  rw [hqpoly] at eeval
  exact ⟨evalOut, heval, ceval, eeval⟩

#print axioms poly_ops_spec
end Pin3Redo
