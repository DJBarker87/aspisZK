import Reserve37l
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Positional form of the `from_fn` return principle: a cell-wise predicate `Q i` of the produced vector, given a state
invariant. -/
theorem vector_ofFnM_index37 {α C : Type} (n : Nat) (fm : Fin n → StateT C Result α) (Q : Nat → α → Prop)
    (Inv : C → Prop)
    (step : ∀ (i : Fin n) c x c', Inv c → (fm i).run c = ok (x, c') → Q i.val x ∧ Inv c')
    (c : C) (v : Vector α n) (c' : C) (hc : Inv c) (h : (Vector.ofFnM fm).run c = ok (v, c')) :
    (∀ i y, v.toList[i]? = some y → Q i y) ∧ Inv c' := by
  induction n generalizing c c' with
  | zero =>
    simp only [Vector.ofFnM_zero, StateT.run_pure, pure_tc_eq] at h
    have he := Result.ok_injective h
    cases he
    exact ⟨by simp, hc⟩
  | succ n ih =>
    simp only [Vector.ofFnM_succ, StateT.run_bind, bind_tc_eq] at h
    obtain ⟨⟨vs, c1⟩, hv, h⟩ := I1.bind_returns _ _ _ h
    have hv' := ih (fun i => fm i.castSucc) (fun i c x c' hc he => step i.castSucc c x c' hc he) c vs c1 hc hv
    obtain ⟨⟨x, c2⟩, hx, h⟩ := I1.bind_returns _ _ _ h
    have hx' := step (Fin.last n) c1 x c2 hv'.2 hx
    simp only [StateT.run_pure, pure_tc_eq] at h
    have he := Result.ok_injective h
    cases he
    refine ⟨?_, hx'.2⟩
    intro i y hy
    simp only [Vector.toList_push] at hy
    have hlen : vs.toList.length = n := by simp
    by_cases hi : i < n
    · rw [List.getElem?_append_left (by omega)] at hy
      exact hv'.1 i y hy
    · have hin : i = n := by
        by_contra hne
        have : n + 1 ≤ i := by omega
        rw [List.getElem?_eq_none (by simp; omega)] at hy
        simp at hy
      subst hin
      rw [List.getElem?_append_right (by omega)] at hy
      simp [hlen] at hy
      rw [← hy]
      exact hx'.1

/-- The padding / `g` conversions of `prove_masked_with_attempt`: `from_fn` over the closure that indexes a vector returns an
array whose list is that vector's list (state: the vector itself, unchanged). -/
theorem from_fn_vec_index37 {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (v : alloc.vec.Vec aspis_core.field.QM31) (a : Array aspis_core.field.QM31 1024#usize)
    (h : core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st) v = ok a) :
    ∀ (i : Nat) (y : aspis_core.field.QM31), a.val[i]? = some y → v.val[i]? = some y := by
  unfold core.array.from_fn at h
  obtain ⟨⟨vec, c'⟩, hv, h⟩ := I1.bind_returns _ _ _ h
  have hvec := vector_ofFnM_index37 1024
    (fun i g => (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st).call_mut g
      (UScalar.ofNatCore i.val (by scalar_tac)))
    (fun (i : Nat) (y : aspis_core.field.QM31) => v.val[i]? = some y) (fun c => c = v)
    (by
      intro i c x c' hc he
      subst hc
      simp only [prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,
        prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut] at he
      obtain ⟨q, hq, he⟩ := I1.bind_returns _ _ _ he
      have e := Result.ok_injective he
      have e1 := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := e1
      subst e2 e3
      have hr := I2.vec_index_read _ _ _ (by simpa using hq)
      refine ⟨?_, rfl⟩
      have hidx : ∀ (hh : i.val < 2 ^ UScalarTy.Usize.numBits),
          (UScalar.ofNatCore i.val hh : Usize).val = i.val := by intro hh; simp
      rw [hidx] at hr
      obtain ⟨hlt, hq'⟩ := hr
      rw [List.getElem?_eq_getElem hlt]
      congr 1
      rw [hq']
      try rfl
      simp [getElem!_pos, hlt])
    v vec c' rfl hv
  have he := Result.ok_injective h
  rw [← he]
  intro i y hy
  exact hvec.1 i y (by simpa only [Array.from_val] using hy)

/-- The `h1_padding` conversion of `prove_masked_with_attempt`: `from_fn` over the closure that indexes a vector returns an
array whose list is that vector's list (state: the vector itself, unchanged). -/
theorem from_fn_vec_index37b {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (v : alloc.vec.Vec aspis_core.field.QM31) (a : Array aspis_core.field.QM31 1024#usize)
    (h : core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st) v = ok a) :
    ∀ (i : Nat) (y : aspis_core.field.QM31), a.val[i]? = some y → v.val[i]? = some y := by
  unfold core.array.from_fn at h
  obtain ⟨⟨vec, c'⟩, hv, h⟩ := I1.bind_returns _ _ _ h
  have hvec := vector_ofFnM_index37 1024
    (fun i g => (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st).call_mut g
      (UScalar.ofNatCore i.val (by scalar_tac)))
    (fun (i : Nat) (y : aspis_core.field.QM31) => v.val[i]? = some y) (fun c => c = v)
    (by
      intro i c x c' hc he
      subst hc
      simp only [prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,
        prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut] at he
      obtain ⟨q, hq, he⟩ := I1.bind_returns _ _ _ he
      have e := Result.ok_injective he
      have e1 := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := e1
      subst e2 e3
      have hr := I2.vec_index_read _ _ _ (by simpa using hq)
      refine ⟨?_, rfl⟩
      have hidx : ∀ (hh : i.val < 2 ^ UScalarTy.Usize.numBits),
          (UScalar.ofNatCore i.val hh : Usize).val = i.val := by intro hh; simp
      rw [hidx] at hr
      obtain ⟨hlt, hq'⟩ := hr
      rw [List.getElem?_eq_getElem hlt]
      congr 1
      rw [hq']
      try rfl
      simp [getElem!_pos, hlt])
    v vec c' rfl hv
  have he := Result.ok_injective h
  rw [← he]
  intro i y hy
  exact hvec.1 i y (by simpa only [Array.from_val] using hy)

/-- The `d` conversion of `prove_masked_with_attempt` (`closure_2`): `from_fn` over the closure that indexes a vector
returns an array whose list is that vector's list (state: the vector itself, unchanged). -/
theorem from_fn_vec_index37c {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (v : alloc.vec.Vec aspis_core.field.QM31) (a : Array aspis_core.field.QM31 1024#usize)
    (h : core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st) v = ok a) :
    ∀ (i : Nat) (y : aspis_core.field.QM31), a.val[i]? = some y → v.val[i]? = some y := by
  unfold core.array.from_fn at h
  obtain ⟨⟨vec, c'⟩, hv, h⟩ := I1.bind_returns _ _ _ h
  have hvec := vector_ofFnM_index37 1024
    (fun i g => (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st).call_mut g
      (UScalar.ofNatCore i.val (by scalar_tac)))
    (fun (i : Nat) (y : aspis_core.field.QM31) => v.val[i]? = some y) (fun c => c = v)
    (by
      intro i c x c' hc he
      subst hc
      simp only [prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,
        prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut] at he
      obtain ⟨q, hq, he⟩ := I1.bind_returns _ _ _ he
      have e := Result.ok_injective he
      have e1 := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := e1
      subst e2 e3
      have hr := I2.vec_index_read _ _ _ (by simpa using hq)
      refine ⟨?_, rfl⟩
      have hidx : ∀ (hh : i.val < 2 ^ UScalarTy.Usize.numBits),
          (UScalar.ofNatCore i.val hh : Usize).val = i.val := by intro hh; simp
      rw [hidx] at hr
      obtain ⟨hlt, hq'⟩ := hr
      rw [List.getElem?_eq_getElem hlt]
      congr 1
      rw [hq']
      try rfl
      simp [getElem!_pos, hlt])
    v vec c' rfl hv
  have he := Result.ok_injective h
  rw [← he]
  intro i y hy
  exact hvec.1 i y (by simpa only [Array.from_val] using hy)

end I3
