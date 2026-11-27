import AspisChannelExecute

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Pointwise no-wrap certificate for at most four canonical products.
The bound on s is the loop's arithmetic invariant, not a refinement premise. -/
theorem channel_add_product_value (s : U64) (x y : aspis_core.field.M31)
    (k : Nat) (hk : k < 4) (hs : s.val ≤ k * 4611686009837453316)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    (channelAddProduct s x y).val = s.val + x.val*y.val ∧
    (channelAddProduct s x y).val ≤ (k+1)*4611686009837453316 ∧
    ((channelAddProduct s x y).val : M31Exact) = (s.val : M31Exact) + absM31 x * absM31 y := by
  have hp := canonical_limb_product_bound x.val y.val hx hy
  have hm : (U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y)).val = x.val*y.val := by
    rw [u64_mul_no_wrap, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    omega
  have hv : (channelAddProduct s x y).val = s.val + x.val*y.val := by
    unfold channelAddProduct
    rw [u64_add_no_wrap, hm]
    rw [hm]
    have hsum : k * 4611686009837453316 ≤ 3 * 4611686009837453316 := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨hv, ?_, ?_⟩
  · rw [hv, Nat.add_mul]
    omega
  · rw [hv, Nat.cast_add, Nat.cast_mul]
    rfl

/-- Linear interpretation of the nine unreduced channels in the unchanged tower. -/
def channelQM (a b c d e f g h i : U64) : QM31Exact :=
  ⟨channelCM a b c + channelCM d e f * qm31R,
    channelCM g h i - channelCM a b c - channelCM d e f⟩

theorem qm31_accumulate_channels_refines (s0 s1 s2 s3 s4 s5 s6 s7 s8 : U64) (k : Nat)
    (hk : k < 4) (hs : ∀ s ∈ [s0, s1, s2, s3, s4, s5, s6, s7, s8], s.val ≤ k*4611686009837453316)
    (x y : aspis_core.field.QM31) (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ t0 t1 t2 t3 t4 t5 t6 t7 t8 : U64,
      aspis_core.field.qm31_accumulate_product_channels (matrix3 s0 s1 s2 s3 s4 s5 s6 s7 s8) x y =
        Result.ok (matrix3 t0 t1 t2 t3 t4 t5 t6 t7 t8) ∧
      (∀ t ∈ [t0, t1, t2, t3, t4, t5, t6, t7, t8], t.val ≤ (k+1)*4611686009837453316) ∧
      channelQM t0 t1 t2 t3 t4 t5 t6 t7 t8 = channelQM s0 s1 s2 s3 s4 s5 s6 s7 s8 + absQM31 x * absQM31 y := by
  obtain ⟨xa,hxa,cxa,exa⟩ := m31_add_refines x.c0.a x.c1.a hx.1.1 hx.2.1
  obtain ⟨xb,hxb,cxb,exb⟩ := m31_add_refines x.c0.b x.c1.b hx.1.2 hx.2.2
  obtain ⟨xs0,hxs0,cxs0,exs0⟩ := m31_add_refines x.c0.a x.c0.b hx.1.1 hx.1.2
  obtain ⟨xs1,hxs1,cxs1,exs1⟩ := m31_add_refines x.c1.a x.c1.b hx.2.1 hx.2.2
  obtain ⟨xs2,hxs2,cxs2,exs2⟩ := m31_add_refines xa xb cxa cxb
  obtain ⟨ya,hya,cya,eya⟩ := m31_add_refines y.c0.a y.c1.a hy.1.1 hy.2.1
  obtain ⟨yb,hyb,cyb,eyb⟩ := m31_add_refines y.c0.b y.c1.b hy.1.2 hy.2.2
  obtain ⟨ys0,hys0,cys0,eys0⟩ := m31_add_refines y.c0.a y.c0.b hy.1.1 hy.1.2
  obtain ⟨ys1,hys1,cys1,eys1⟩ := m31_add_refines y.c1.a y.c1.b hy.2.1 hy.2.2
  obtain ⟨ys2,hys2,cys2,eys2⟩ := m31_add_refines ya yb cya cyb
  let t0 := channelAddProduct s0 x.c0.a y.c0.a
  obtain ⟨v0,b0,e0⟩ := channel_add_product_value s0 x.c0.a y.c0.a k hk (hs s0 (by simp)) hx.1.1 hy.1.1
  let t1 := channelAddProduct s1 x.c0.b y.c0.b
  obtain ⟨v1,b1,e1⟩ := channel_add_product_value s1 x.c0.b y.c0.b k hk (hs s1 (by simp)) hx.1.2 hy.1.2
  let t2 := channelAddProduct s2 xs0 ys0
  obtain ⟨v2,b2,e2⟩ := channel_add_product_value s2 xs0 ys0 k hk (hs s2 (by simp)) cxs0 cys0
  let t3 := channelAddProduct s3 x.c1.a y.c1.a
  obtain ⟨v3,b3,e3⟩ := channel_add_product_value s3 x.c1.a y.c1.a k hk (hs s3 (by simp)) hx.2.1 hy.2.1
  let t4 := channelAddProduct s4 x.c1.b y.c1.b
  obtain ⟨v4,b4,e4⟩ := channel_add_product_value s4 x.c1.b y.c1.b k hk (hs s4 (by simp)) hx.2.2 hy.2.2
  let t5 := channelAddProduct s5 xs1 ys1
  obtain ⟨v5,b5,e5⟩ := channel_add_product_value s5 xs1 ys1 k hk (hs s5 (by simp)) cxs1 cys1
  let t6 := channelAddProduct s6 xa ya
  obtain ⟨v6,b6,e6⟩ := channel_add_product_value s6 xa ya k hk (hs s6 (by simp)) cxa cya
  let t7 := channelAddProduct s7 xb yb
  obtain ⟨v7,b7,e7⟩ := channel_add_product_value s7 xb yb k hk (hs s7 (by simp)) cxb cyb
  let t8 := channelAddProduct s8 xs2 ys2
  obtain ⟨v8,b8,e8⟩ := channel_add_product_value s8 xs2 ys2 k hk (hs s8 (by simp)) cxs2 cys2
  refine ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, ?_, ?_, ?_⟩
  · simp only [aspis_core.field.qm31_accumulate_product_channels, aspis_core.field.CM31.add,
      hxa,hxb,hxs0,hxs1,hxs2,hya,hyb,hys0,hys1,hys2,bind_ok]
    exact channel_sweep_exec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp only [absM31] at exa exb exs0 exs1 exs2 eya eyb eys0 eys1 eys2 e0 e1 e2 e3 e4 e5 e6 e7 e8
    simp only [exs2,exs0,exs1,exa,exb,eys2,eys0,eys1,eya,eyb] at e0 e1 e2 e3 e4 e5 e6 e7 e8
    ext <;> simp only [channelQM, channelCM, absQM31,absCM31,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub] <;>
      simp [t0,t1,t2,t3,t4,t5,t6,t7,t8,e0,e1,e2,e3,e4,e5,e6,e7,e8,
        exa,exb,exs0,exs1,exs2,eya,eyb,eys0,eys1,eys2,absM31,qm31R] <;> ring
#print axioms channel_add_product_value
#print axioms qm31_accumulate_channels_refines
end AspisRefine
