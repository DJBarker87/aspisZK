import I3SelectedMaskReadback
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
namespace I3SumProducts
abbrev RustM31 := aspis_core.field.M31
abbrev RustCM31 := aspis_core.field.CM31
abbrev RustQM31 := aspis_core.field.QM31
abbrev m31Modulus : Nat := 2147483647
abbrev u64Cardinality : Nat := 2^64
abbrev CanonicalRawM31 (n : Nat) : Prop := n<2147483647
abbrev CanonicalCM31 := CanonCM31
abbrev CanonicalQM31 := CanonQM31
private abbrev m31_add_corresponds := m31_add_refines
private abbrev m31_sub_corresponds := m31_sub_refines
private abbrev m31_double_corresponds := m31_double_refines
private abbrev m31_reduce_u64_corresponds := m31_reduce_u64_refines
private abbrev cm31_add_corresponds := cm31_add_refines
private abbrev cm31_sub_corresponds := cm31_sub_refines
private theorem mul_by_r_corresponds (x : RustCM31) (hx : CanonicalCM31 x) :
    ∃ out, aspis_core.field.mul_by_r x=ok out ∧ CanonicalCM31 out ∧
      absCM31 out=qm31R*absCM31 x := by
  obtain ⟨out,he,hc,hd⟩ := cm31_mul_by_r_refines x hx
  exact ⟨out,he,hc,by simpa only [mul_comm] using hd⟩
private theorem list_get_eq_getElemBang
    {T : Type} [Inhabited T]
    (values : List T) (index : Nat) (hIndex : index < values.length) :
    values[index] = values[index]! := by
  symm
  apply List.getElem!_of_getElem?
  simp [hIndex]

private theorem generated_array_index_run
    {T : Type} [Inhabited T] {N : Std.Usize}
    (values : Array T N) (index : Std.Usize) (hIndex : index.val < N.val) :
    Array.index_usize values index = ok values.val[index.val]! := by
  have h := I2.array_index_known12 values index values[index.val]!
    (by simpa only [Array.length,Array.property] using hIndex) rfl
  simpa only [Array.getElem!_Nat_eq] using h

private theorem generated_array_index_exists
    {T : Type} [Inhabited T] {N : Std.Usize}
    (values : Array T N) (index : Std.Usize) (hIndex : index.val < N.val) :
    ∃ value : T,
      Array.index_usize values index = ok value ∧
      value = values.val[index.val]! := by
  exact ⟨values.val[index.val]!,generated_array_index_run values index hIndex,rfl⟩

def rowCell (row : Array Std.U64 3#usize) (channel : Nat) : Std.U64 :=
  row.val[channel]!

def matrixCell
    (sums : Array (Array Std.U64 3#usize) 3#usize)
    (component channel : Nat) : Std.U64 :=
  rowCell sums.val[component]! channel

def reconstructCMExact (row : Array Std.U64 3#usize) : CM31Exact :=
  ⟨((rowCell row 0).val : M31Exact) -
      ((rowCell row 1).val : M31Exact),
    ((rowCell row 2).val : M31Exact) -
      ((rowCell row 0).val : M31Exact) -
      ((rowCell row 1).val : M31Exact)⟩

def reconstructQMExact
    (sums : Array (Array Std.U64 3#usize) 3#usize) : QM31Exact :=
  let m0 := reconstructCMExact sums.val[(0#usize).val]!
  let m1 := reconstructCMExact sums.val[(1#usize).val]!
  let m2 := reconstructCMExact sums.val[(2#usize).val]!
  ⟨m0 + qm31R * m1, m2 - m0 - m1⟩

private theorem extracted_reconstruct_closure_corresponds
    (channels : Array Std.U64 3#usize) :
    ∃ out : RustCM31,
      ProverAspis.aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call
          () channels = ok out ∧
      CanonicalCM31 out ∧
      absCM31 out = reconstructCMExact channels := by
  have h0 := generated_array_index_run channels 0#usize (by norm_num)
  have h1 := generated_array_index_run channels 1#usize (by norm_num)
  have h2 := generated_array_index_run channels 2#usize (by norm_num)
  have hget0 : channels.val[0] = rowCell channels 0 := by
    exact list_get_eq_getElemBang channels.val 0 (by simp)
  have hget1 : channels.val[1] = rowCell channels 1 := by
    exact list_get_eq_getElemBang channels.val 1 (by simp)
  have hget2 : channels.val[2] = rowCell channels 2 := by
    exact list_get_eq_getElemBang channels.val 2 (by simp)
  rcases m31_reduce_u64_corresponds (rowCell channels 0) with
    ⟨m0, hm0, hm0Can, hm0Exact⟩
  rcases m31_reduce_u64_corresponds (rowCell channels 1) with
    ⟨m1, hm1, hm1Can, hm1Exact⟩
  rcases m31_reduce_u64_corresponds (rowCell channels 2) with
    ⟨m2, hm2, hm2Can, hm2Exact⟩
  rcases m31_sub_corresponds m0 m1 hm0Can hm1Can with
    ⟨real, hreal, hrealCan, hrealExact⟩
  rcases m31_sub_corresponds m2 m0 hm2Can hm0Can with
    ⟨imag0, himag0, himag0Can, himag0Exact⟩
  rcases m31_sub_corresponds imag0 m1 himag0Can hm1Can with
    ⟨imag, himag, himagCan, himagExact⟩
  simp only [absM31] at hm0Exact hm1Exact hm2Exact hrealExact himag0Exact himagExact
  refine ⟨⟨real, imag⟩, ?_, ⟨hrealCan, himagCan⟩, ?_⟩
  · simp [ProverAspis.aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call,
      h0, h1, h2, hget0, hget1, hget2,
      hm0, hm1, hm2, hreal, himag0, himag]
  · apply QuadraticAlgebra.ext
    · change ((real.val : Nat) : M31Exact) =
        ((rowCell channels 0).val : M31Exact) -
          ((rowCell channels 1).val : M31Exact)
      rw [hrealExact, hm0Exact, hm1Exact]
    · calc
        (absCM31 ⟨real, imag⟩).im =
            ((imag.val : Nat) : M31Exact) := rfl
        _ = ((imag0.val : Nat) : M31Exact) -
              ((m1.val : Nat) : M31Exact) := himagExact
        _ = (((m2.val : Nat) : M31Exact) -
              ((m0.val : Nat) : M31Exact)) -
              ((m1.val : Nat) : M31Exact) := by rw [himag0Exact]
        _ = (reconstructCMExact channels).im := by
          change _ = ((rowCell channels 2).val : M31Exact) -
            ((rowCell channels 0).val : M31Exact) -
            ((rowCell channels 1).val : M31Exact)
          rw [hm0Exact, hm1Exact, hm2Exact]

/-- Direct correspondence for the generated nine-channel reconstruction.
It performs each of the nine generated reductions and the generated
CM31/QM31 Karatsuba reconstruction. -/
theorem extracted_qm31_from_karatsuba_channel_sums_corresponds
    (sums : Array (Array Std.U64 3#usize) 3#usize) :
    ∃ out : RustQM31,
      ProverAspis.aspis_core.field.qm31_from_karatsuba_channel_sums
          sums = ok out ∧
      CanonicalQM31 out ∧
      absQM31 out = reconstructQMExact sums := by
  rcases generated_array_index_exists sums 0#usize (by norm_num) with
    ⟨row0, hrow0, hrow0Val⟩
  rcases generated_array_index_exists sums 1#usize (by norm_num) with
    ⟨row1, hrow1, hrow1Val⟩
  rcases generated_array_index_exists sums 2#usize (by norm_num) with
    ⟨row2, hrow2, hrow2Val⟩
  rcases extracted_reconstruct_closure_corresponds row0 with
    ⟨m0, hm0, hm0Can, hm0Exact⟩
  rcases extracted_reconstruct_closure_corresponds row1 with
    ⟨m1, hm1, hm1Can, hm1Exact⟩
  rcases extracted_reconstruct_closure_corresponds row2 with
    ⟨m2, hm2, hm2Can, hm2Exact⟩
  rcases mul_by_r_corresponds m1 hm1Can with
    ⟨rm1, hrm1, hrm1Can, hrm1Exact⟩
  rcases cm31_add_corresponds m0 rm1 hm0Can hrm1Can with
    ⟨low, hlow, hlowCan, hlowExact⟩
  rcases cm31_sub_corresponds m2 m0 hm2Can hm0Can with
    ⟨high0, hhigh0, hhigh0Can, hhigh0Exact⟩
  rcases cm31_sub_corresponds high0 m1 hhigh0Can hm1Can with
    ⟨high, hhigh, hhighCan, hhighExact⟩
  refine ⟨⟨low, high⟩, ?_, ⟨hlowCan, hhighCan⟩, ?_⟩
  · unfold ProverAspis.aspis_core.field.qm31_from_karatsuba_channel_sums
    rw [hrow0]
    simp only [bind_ok]
    rw [hm0]
    simp only [bind_ok]
    rw [hrow1]
    simp only [bind_ok]
    rw [hm1]
    simp only [bind_ok]
    rw [hrow2]
    simp only [bind_ok]
    rw [hm2]
    simp only [bind_ok]
    rw [hrm1]
    simp only [bind_ok]
    rw [hlow]
    simp only [bind_ok]
    rw [hhigh0]
    simp only [bind_ok]
    rw [hhigh]
    simp only [bind_ok]
  · apply QuadraticAlgebra.ext
    · calc
        (absQM31 ⟨low, high⟩).re = absCM31 low := rfl
        _ = absCM31 m0 + absCM31 rm1 := hlowExact
        _ = absCM31 m0 + qm31R * absCM31 m1 := by rw [hrm1Exact]
        _ = (reconstructQMExact sums).re := by
          change _ = reconstructCMExact sums.val[(0#usize).val]! +
            qm31R * reconstructCMExact sums.val[(1#usize).val]!
          rw [hm0Exact, hm1Exact, hrow0Val, hrow1Val]
    · calc
        (absQM31 ⟨low, high⟩).im = absCM31 high := rfl
        _ = absCM31 high0 - absCM31 m1 := hhighExact
        _ = (absCM31 m2 - absCM31 m0) - absCM31 m1 := by
          rw [hhigh0Exact]
        _ = (reconstructQMExact sums).im := by
          change _ = reconstructCMExact sums.val[(2#usize).val]! -
            reconstructCMExact sums.val[(0#usize).val]! -
            reconstructCMExact sums.val[(1#usize).val]!
          rw [hm0Exact, hm1Exact, hm2Exact, hrow0Val, hrow1Val, hrow2Val]

#print axioms extracted_qm31_from_karatsuba_channel_sums_corresponds
end I3SumProducts
