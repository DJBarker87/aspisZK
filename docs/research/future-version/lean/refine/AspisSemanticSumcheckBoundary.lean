import AspisSemanticSumcheckValue
import AspisM31DotStepRefine
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.r1_semantic

/-- Each channel admits all 32-bit source words. At most 29 words occur,
including the extra constant coefficient. No 64-bit addition wraps. -/
theorem boundary_channel_add (s : U64) (x : U32) (k : Nat)
    (hk : k < 29) (hs : s.val ≤ k*4294967295) :
    (U64.wrapping_add s (UScalar.cast .U64 x)).val = s.val+x.val ∧
    (U64.wrapping_add s (UScalar.cast .U64 x)).val ≤ (k+1)*4294967295 := by
  have hx : x.val ≤ 4294967295 := by have := x.hSize; scalar_tac
  have he : (U64.wrapping_add s (UScalar.cast .U64 x)).val = s.val+x.val := by
    rw [u64_add_no_wrap,U32.cast_U64_val_eq]
    rw [U32.cast_U64_val_eq]
    have hb : k*4294967295 ≤ 28*4294967295 := Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨he,by rw [he,Nat.add_mul]; omega⟩

/-- Four-channel source step and its symbolic field sum. -/
theorem semantic_boundary_step
    (a : Array aspis_core.field.QM31 28#usize) (s0 s1 s2 s3 : U64) (i : Usize)
    (hi : i.val < 28) (hs : ∀ s ∈ [s0,s1,s2,s3], s.val ≤ (i.val+1)*4294967295) :
    ∃ t0 t1 t2 t3 : U64,
      semantic_boundary_loop.body a (Array.make 4#usize [s0,s1,s2,s3]) i =
        .ok (.cont (Array.make 4#usize [t0,t1,t2,t3],Usize.wrapping_add i 1#usize)) ∧
      (∀ t ∈ [t0,t1,t2,t3], t.val ≤ (i.val+2)*4294967295) ∧
      rawQ t0 t1 t2 t3 = rawQ s0 s1 s2 s3 + absQM31 (arrayAt a ⟨i.val,by scalar_tac⟩) := by
  let x := arrayAt a ⟨i.val,by scalar_tac⟩
  let t0 := U64.wrapping_add s0 (UScalar.cast .U64 x.c0.a)
  let t1 := U64.wrapping_add s1 (UScalar.cast .U64 x.c0.b)
  let t2 := U64.wrapping_add s2 (UScalar.cast .U64 x.c1.a)
  let t3 := U64.wrapping_add s3 (UScalar.cast .U64 x.c1.b)
  obtain ⟨v0,b0⟩ := boundary_channel_add s0 x.c0.a (i.val+1) (by omega) (hs _ (by simp))
  obtain ⟨v1,b1⟩ := boundary_channel_add s1 x.c0.b (i.val+1) (by omega) (hs _ (by simp))
  obtain ⟨v2,b2⟩ := boundary_channel_add s2 x.c1.a (i.val+1) (by omega) (hs _ (by simp))
  obtain ⟨v3,b3⟩ := boundary_channel_add s3 x.c1.b (i.val+1) (by omega) (hs _ (by simp))
  refine ⟨t0,t1,t2,t3,?_,?_,?_⟩
  · simp only [semantic_boundary_loop.body,show i < 28#usize by scalar_tac,↓reduceIte,
      array_index_at a i (by scalar_tac),bind_ok]
    simp [Array.index_usize,Array.update,bind_lift,t0,t1,t2,t3,x]
    rfl
  · simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Nat.add_assoc] using
      (show ∀ t ∈ [t0,t1,t2,t3], t.val ≤ (i.val+1+1)*4294967295 from by
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; exact ⟨b0,b1,b2,b3⟩)
  · change rawQ t0 t1 t2 t3 = rawQ s0 s1 s2 s3 + absQM31 x
    ext <;> simp [rawQ,absQM31,absCM31,absM31,t0,t1,t2,t3,v0,v1,v2,v3,Nat.cast_add]

/-- Loop invariant: the four raw channels encode the remaining polynomial
sum, with one extra constant term carried in the initial channels. -/
theorem semantic_boundary_loop_refines
    (a : Array aspis_core.field.QM31 28#usize) (s0 s1 s2 s3 : U64) (i : Usize)
    (hi : i.val ≤ 28) (hs : ∀ s ∈ [s0,s1,s2,s3], s.val ≤ (i.val+1)*4294967295) :
    ∃ t0 t1 t2 t3 : U64,
      semantic_boundary_loop a (Array.make 4#usize [s0,s1,s2,s3]) i =
        .ok (Array.make 4#usize [t0,t1,t2,t3]) ∧
      rawQ t0 t1 t2 t3 = rawQ s0 s1 s2 s3 + ((a.val.drop i.val).map absQM31).sum := by
  by_cases hlt : i.val < 28
  · obtain ⟨v0,v1,v2,v3,hv,bv,ev⟩ := semantic_boundary_step a s0 s1 s2 s3 i hlt hs
    let j := Usize.wrapping_add i 1#usize
    have hj : j.val=i.val+1 := by
      dsimp only [j]; rw [Usize.wrapping_add_val_eq]
      exact Nat.mod_eq_of_lt (by have := (32#usize).hSize; scalar_tac)
    obtain ⟨t0,t1,t2,t3,ht,et⟩ := semantic_boundary_loop_refines a v0 v1 v2 v3 j
      (by omega) (by simpa only [hj,Nat.add_assoc] using bv)
    refine ⟨t0,t1,t2,t3,?_,?_⟩
    · unfold semantic_boundary_loop
      rw [loop.eq_1]
      simp only [uncurry,hv,bind_ok]
      exact ht
    · rw [et,ev,hj]
      have hd : a.val.drop i.val = arrayAt a ⟨i.val,by scalar_tac⟩ :: a.val.drop (i.val+1) := by
        exact List.drop_eq_getElem_cons (by have := a.property; scalar_tac)
      rw [hd,List.map_cons,List.sum_cons,add_assoc]
  · refine ⟨s0,s1,s2,s3,?_,?_⟩
    · unfold semantic_boundary_loop
      rw [loop.eq_1]
      simp [semantic_boundary_loop.body,show ¬ i < 28#usize by scalar_tac]
    · rw [List.drop_eq_nil_iff.mpr (by have := a.property; scalar_tac)]
      simp
termination_by 28-i.val
decreasing_by change 28-j.val < 28-i.val; omega

/-- The actual boundary function returns p(0)+p(1), for all source words.
Canonicality of coefficients is unnecessary for this additive helper. -/
theorem semantic_boundary_refines (a : Array aspis_core.field.QM31 28#usize) :
    ∃ z, semantic_boundary a = .ok z ∧ CanonQM31 z ∧
      absQM31 z = absQM31 (arrayAt a ⟨0,by scalar_tac⟩) + (a.val.map absQM31).sum := by
  let x := arrayAt a ⟨0,by scalar_tac⟩
  let s0 := UScalar.cast .U64 x.c0.a
  let s1 := UScalar.cast .U64 x.c0.b
  let s2 := UScalar.cast .U64 x.c1.a
  let s3 := UScalar.cast .U64 x.c1.b
  have hs : ∀ s ∈ [s0,s1,s2,s3], s.val ≤ ((0#usize).val+1)*4294967295 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    dsimp only [s0,s1,s2,s3]
    simp only [U32.cast_U64_val_eq,show (0#usize).val=0 by scalar_tac,Nat.zero_add,one_mul]
    have h0 := x.c0.a.hSize; have h1 := x.c0.b.hSize
    have h2 := x.c1.a.hSize; have h3 := x.c1.b.hSize
    scalar_tac
  obtain ⟨t0,t1,t2,t3,ht,et⟩ := semantic_boundary_loop_refines a s0 s1 s2 s3 0#usize (by scalar_tac) hs
  obtain ⟨m0,h0,c0,e0⟩ := m31_reduce_u64_refines t0
  obtain ⟨m1,h1,c1,e1⟩ := m31_reduce_u64_refines t1
  obtain ⟨m2,h2,c2,e2⟩ := m31_reduce_u64_refines t2
  obtain ⟨m3,h3,c3,e3⟩ := m31_reduce_u64_refines t3
  refine ⟨⟨⟨m0,m1⟩,⟨m2,m3⟩⟩,?_,⟨⟨c0,c1⟩,⟨c2,c3⟩⟩,?_⟩
  · simp only [semantic_boundary,array_index_at a 0#usize (by scalar_tac),bind_ok,bind_lift]
    change (do let sums ← semantic_boundary_loop a (Array.make 4#usize [s0,s1,s2,s3]) 0#usize
               let i8 ← Array.index_usize sums 0#usize
               let m ← aspis_core.field.M31.reduce_u64 i8
               let i9 ← Array.index_usize sums 1#usize
               let m1 ← aspis_core.field.M31.reduce_u64 i9
               let i10 ← Array.index_usize sums 2#usize
               let m2 ← aspis_core.field.M31.reduce_u64 i10
               let i11 ← Array.index_usize sums 3#usize
               let m3 ← aspis_core.field.M31.reduce_u64 i11
               Result.ok (⟨⟨m,m1⟩,⟨m2,m3⟩⟩ : aspis_core.field.QM31)) = _
    simp [ht,Array.index_usize,h0,h1,h2,h3]
  · have er : absQM31 (⟨⟨m0,m1⟩,⟨m2,m3⟩⟩ : aspis_core.field.QM31)=rawQ t0 t1 t2 t3 := by
      ext <;> simp [rawQ,absQM31,absCM31,e0,e1,e2,e3]
    rw [er,et]
    have es : rawQ s0 s1 s2 s3=absQM31 x := by
      ext <;> simp [rawQ,s0,s1,s2,s3,U32.cast_U64_val_eq,absQM31,absCM31,absM31]
    simp only [es,show (0#usize).val=0 by scalar_tac,List.drop_zero]
    rfl

#print axioms boundary_channel_add
#print axioms semantic_boundary_step
#print axioms semantic_boundary_loop_refines
#print axioms semantic_boundary_refines
end AspisRefine.Semantic
