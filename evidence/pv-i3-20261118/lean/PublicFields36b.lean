import PublicFields36a
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

theorem fields_canon36 (out : alloc.vec.Vec U8) (s : Slice aspis_core.field.M31)
    (res : core.result.Result Unit aspis_core.state_only_prefix.r0.Error) (out' : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes.fields out s = ok (res, out'))
    (hres : res = core.result.Result.Ok ()) : ∀ q ∈ s.val, CanonM31 q := by
  unfold r0.Public.public_bytes.fields at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  exact fields_loop_canon36 s out res out' h hres

theorem array_index_eq36 {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (h : Array.index_usize a i = ok x) : ∃ hi : i.val < a.val.length, x = a.val[i.val] := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y he
    have hi : a.val[i.val]? = some y := by simpa only [Array.getElem?_Usize_eq] using he
    obtain ⟨hl, hy⟩ := List.getElem?_eq_some_iff.mp hi
    have heq := Result.ok_injective h
    exact ⟨hl, by rw [← heq]; exact hy.symm⟩

/-- The emitted `public_bytes::frontier` returning `Ok ()` means all twenty digests of the input are canonical. -/
theorem frontier_canon36 (out : alloc.vec.Vec U8) (values : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (res : core.result.Result Unit aspis_core.state_only_prefix.r0.Error) (out' : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes.frontier out values = ok (res, out'))
    (hres : res = core.result.Result.Ok ()) : ∀ a ∈ values.val, ∀ q ∈ a.val, CanonM31 q := by
  subst hres
  unfold r0.Public.public_bytes.frontier at h
  bn a0 ha0
  bn s0 hs0
  obtain ⟨⟨r0, o0⟩, hr0, h⟩ := I1.bind_returns _ _ _ h
  tryc r0 v0
  have e0 := array_index_eq36 _ _ _ ha0
  obtain ⟨l0, e0⟩ := e0
  have c0 : ∀ q ∈ a0.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr0 rfl
    have es := Result.ok_injective hs0
    subst es
    simpa using this
  bn a1 ha1
  bn s1 hs1
  obtain ⟨⟨r1, o1⟩, hr1, h⟩ := I1.bind_returns _ _ _ h
  tryc r1 v1
  have e1 := array_index_eq36 _ _ _ ha1
  obtain ⟨l1, e1⟩ := e1
  have c1 : ∀ q ∈ a1.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr1 rfl
    have es := Result.ok_injective hs1
    subst es
    simpa using this
  bn a2 ha2
  bn s2 hs2
  obtain ⟨⟨r2, o2⟩, hr2, h⟩ := I1.bind_returns _ _ _ h
  tryc r2 v2
  have e2 := array_index_eq36 _ _ _ ha2
  obtain ⟨l2, e2⟩ := e2
  have c2 : ∀ q ∈ a2.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr2 rfl
    have es := Result.ok_injective hs2
    subst es
    simpa using this
  bn a3 ha3
  bn s3 hs3
  obtain ⟨⟨r3, o3⟩, hr3, h⟩ := I1.bind_returns _ _ _ h
  tryc r3 v3
  have e3 := array_index_eq36 _ _ _ ha3
  obtain ⟨l3, e3⟩ := e3
  have c3 : ∀ q ∈ a3.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr3 rfl
    have es := Result.ok_injective hs3
    subst es
    simpa using this
  bn a4 ha4
  bn s4 hs4
  obtain ⟨⟨r4, o4⟩, hr4, h⟩ := I1.bind_returns _ _ _ h
  tryc r4 v4
  have e4 := array_index_eq36 _ _ _ ha4
  obtain ⟨l4, e4⟩ := e4
  have c4 : ∀ q ∈ a4.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr4 rfl
    have es := Result.ok_injective hs4
    subst es
    simpa using this
  bn a5 ha5
  bn s5 hs5
  obtain ⟨⟨r5, o5⟩, hr5, h⟩ := I1.bind_returns _ _ _ h
  tryc r5 v5
  have e5 := array_index_eq36 _ _ _ ha5
  obtain ⟨l5, e5⟩ := e5
  have c5 : ∀ q ∈ a5.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr5 rfl
    have es := Result.ok_injective hs5
    subst es
    simpa using this
  bn a6 ha6
  bn s6 hs6
  obtain ⟨⟨r6, o6⟩, hr6, h⟩ := I1.bind_returns _ _ _ h
  tryc r6 v6
  have e6 := array_index_eq36 _ _ _ ha6
  obtain ⟨l6, e6⟩ := e6
  have c6 : ∀ q ∈ a6.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr6 rfl
    have es := Result.ok_injective hs6
    subst es
    simpa using this
  bn a7 ha7
  bn s7 hs7
  obtain ⟨⟨r7, o7⟩, hr7, h⟩ := I1.bind_returns _ _ _ h
  tryc r7 v7
  have e7 := array_index_eq36 _ _ _ ha7
  obtain ⟨l7, e7⟩ := e7
  have c7 : ∀ q ∈ a7.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr7 rfl
    have es := Result.ok_injective hs7
    subst es
    simpa using this
  bn a8 ha8
  bn s8 hs8
  obtain ⟨⟨r8, o8⟩, hr8, h⟩ := I1.bind_returns _ _ _ h
  tryc r8 v8
  have e8 := array_index_eq36 _ _ _ ha8
  obtain ⟨l8, e8⟩ := e8
  have c8 : ∀ q ∈ a8.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr8 rfl
    have es := Result.ok_injective hs8
    subst es
    simpa using this
  bn a9 ha9
  bn s9 hs9
  obtain ⟨⟨r9, o9⟩, hr9, h⟩ := I1.bind_returns _ _ _ h
  tryc r9 v9
  have e9 := array_index_eq36 _ _ _ ha9
  obtain ⟨l9, e9⟩ := e9
  have c9 : ∀ q ∈ a9.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr9 rfl
    have es := Result.ok_injective hs9
    subst es
    simpa using this
  bn a10 ha10
  bn s10 hs10
  obtain ⟨⟨r10, o10⟩, hr10, h⟩ := I1.bind_returns _ _ _ h
  tryc r10 v10
  have e10 := array_index_eq36 _ _ _ ha10
  obtain ⟨l10, e10⟩ := e10
  have c10 : ∀ q ∈ a10.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr10 rfl
    have es := Result.ok_injective hs10
    subst es
    simpa using this
  bn a11 ha11
  bn s11 hs11
  obtain ⟨⟨r11, o11⟩, hr11, h⟩ := I1.bind_returns _ _ _ h
  tryc r11 v11
  have e11 := array_index_eq36 _ _ _ ha11
  obtain ⟨l11, e11⟩ := e11
  have c11 : ∀ q ∈ a11.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr11 rfl
    have es := Result.ok_injective hs11
    subst es
    simpa using this
  bn a12 ha12
  bn s12 hs12
  obtain ⟨⟨r12, o12⟩, hr12, h⟩ := I1.bind_returns _ _ _ h
  tryc r12 v12
  have e12 := array_index_eq36 _ _ _ ha12
  obtain ⟨l12, e12⟩ := e12
  have c12 : ∀ q ∈ a12.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr12 rfl
    have es := Result.ok_injective hs12
    subst es
    simpa using this
  bn a13 ha13
  bn s13 hs13
  obtain ⟨⟨r13, o13⟩, hr13, h⟩ := I1.bind_returns _ _ _ h
  tryc r13 v13
  have e13 := array_index_eq36 _ _ _ ha13
  obtain ⟨l13, e13⟩ := e13
  have c13 : ∀ q ∈ a13.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr13 rfl
    have es := Result.ok_injective hs13
    subst es
    simpa using this
  bn a14 ha14
  bn s14 hs14
  obtain ⟨⟨r14, o14⟩, hr14, h⟩ := I1.bind_returns _ _ _ h
  tryc r14 v14
  have e14 := array_index_eq36 _ _ _ ha14
  obtain ⟨l14, e14⟩ := e14
  have c14 : ∀ q ∈ a14.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr14 rfl
    have es := Result.ok_injective hs14
    subst es
    simpa using this
  bn a15 ha15
  bn s15 hs15
  obtain ⟨⟨r15, o15⟩, hr15, h⟩ := I1.bind_returns _ _ _ h
  tryc r15 v15
  have e15 := array_index_eq36 _ _ _ ha15
  obtain ⟨l15, e15⟩ := e15
  have c15 : ∀ q ∈ a15.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr15 rfl
    have es := Result.ok_injective hs15
    subst es
    simpa using this
  bn a16 ha16
  bn s16 hs16
  obtain ⟨⟨r16, o16⟩, hr16, h⟩ := I1.bind_returns _ _ _ h
  tryc r16 v16
  have e16 := array_index_eq36 _ _ _ ha16
  obtain ⟨l16, e16⟩ := e16
  have c16 : ∀ q ∈ a16.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr16 rfl
    have es := Result.ok_injective hs16
    subst es
    simpa using this
  bn a17 ha17
  bn s17 hs17
  obtain ⟨⟨r17, o17⟩, hr17, h⟩ := I1.bind_returns _ _ _ h
  tryc r17 v17
  have e17 := array_index_eq36 _ _ _ ha17
  obtain ⟨l17, e17⟩ := e17
  have c17 : ∀ q ∈ a17.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr17 rfl
    have es := Result.ok_injective hs17
    subst es
    simpa using this
  bn a18 ha18
  bn s18 hs18
  obtain ⟨⟨r18, o18⟩, hr18, h⟩ := I1.bind_returns _ _ _ h
  tryc r18 v18
  have e18 := array_index_eq36 _ _ _ ha18
  obtain ⟨l18, e18⟩ := e18
  have c18 : ∀ q ∈ a18.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr18 rfl
    have es := Result.ok_injective hs18
    subst es
    simpa using this
  bn a19 ha19
  bn s19 hs19
  obtain ⟨⟨r19, o19⟩, hr19, h⟩ := I1.bind_returns _ _ _ h
  tryc r19 v19
  have e19 := array_index_eq36 _ _ _ ha19
  obtain ⟨l19, e19⟩ := e19
  have c19 : ∀ q ∈ a19.val, CanonM31 q := by
    have := fields_canon36 _ _ _ _ hr19 rfl
    have es := Result.ok_injective hs19
    subst es
    simpa using this
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hl : values.val.length = 20 := values.property
  have hj20 : j < 20 := by omega
  intro q hq
  interval_cases j
  · exact c0 q (by rw [e0]; simpa using hq)
  · exact c1 q (by rw [e1]; simpa using hq)
  · exact c2 q (by rw [e2]; simpa using hq)
  · exact c3 q (by rw [e3]; simpa using hq)
  · exact c4 q (by rw [e4]; simpa using hq)
  · exact c5 q (by rw [e5]; simpa using hq)
  · exact c6 q (by rw [e6]; simpa using hq)
  · exact c7 q (by rw [e7]; simpa using hq)
  · exact c8 q (by rw [e8]; simpa using hq)
  · exact c9 q (by rw [e9]; simpa using hq)
  · exact c10 q (by rw [e10]; simpa using hq)
  · exact c11 q (by rw [e11]; simpa using hq)
  · exact c12 q (by rw [e12]; simpa using hq)
  · exact c13 q (by rw [e13]; simpa using hq)
  · exact c14 q (by rw [e14]; simpa using hq)
  · exact c15 q (by rw [e15]; simpa using hq)
  · exact c16 q (by rw [e16]; simpa using hq)
  · exact c17 q (by rw [e17]; simpa using hq)
  · exact c18 q (by rw [e18]; simpa using hq)
  · exact c19 q (by rw [e19]; simpa using hq)

#print axioms fields_canon36
#print axioms frontier_canon36
end I3
