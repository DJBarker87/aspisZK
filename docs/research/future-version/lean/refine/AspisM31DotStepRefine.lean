import AspisSmallDotRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def rawQ (a b c d : U64) : QM31Exact :=
  ⟨⟨(a.val:M31Exact),(b.val:M31Exact)⟩,⟨(c.val:M31Exact),(d.val:M31Exact)⟩⟩

theorem qm31_dot_raw_step (weights : Slice aspis_core.field.QM31)
    (values : Slice aspis_core.field.M31) (index : Usize)
    (w : aspis_core.field.QM31) (v : aspis_core.field.M31)
    (hw : Slice.index_usize weights index = Result.ok w)
    (hv : Slice.index_usize values index = Result.ok v)
    (hg : index < Slice.len weights)
    (a b c d : U64) (k : Nat) (hk : k < 4)
    (hb : ∀ s ∈ [a,b,c,d], s.val ≤ k*4611686009837453316)
    (cw : CanonQM31 w) (cv : CanonM31 v) :
    ∃ aa bb cc dd : U64,
      aspis_core.field.qm31_m31_dot_loop0.body weights values
        (Array.make 4#usize [a,b,c,d]) index = Result.ok
        (ControlFlow.cont (Array.make 4#usize [aa,bb,cc,dd],Usize.wrapping_add index 1#usize)) ∧
      (∀ s ∈ [aa,bb,cc,dd], s.val ≤ (k+1)*4611686009837453316) ∧
      rawQ aa bb cc dd = rawQ a b c d + absQM31 w *
        (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v))) := by
  obtain ⟨va,ba,ea⟩ := channel_add_product_value a w.c0.a v k hk (hb a (by simp)) cw.1.1 cv
  obtain ⟨vb,bb,eb⟩ := channel_add_product_value b w.c0.b v k hk (hb b (by simp)) cw.1.2 cv
  obtain ⟨vc,bc,ec⟩ := channel_add_product_value c w.c1.a v k hk (hb c (by simp)) cw.2.1 cv
  obtain ⟨vd,bd,ed⟩ := channel_add_product_value d w.c1.b v k hk (hb d (by simp)) cw.2.2 cv
  refine ⟨channelAddProduct a w.c0.a v, channelAddProduct b w.c0.b v,
    channelAddProduct c w.c1.a v, channelAddProduct d w.c1.b v, ?_, ?_, ?_⟩
  · simp [aspis_core.field.qm31_m31_dot_loop0.body,hg,hw,hv,bind_lift,
      Array.index_usize,Array.update,channelAddProduct,Array.set]
    rfl
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> assumption
  · simp only [absM31] at ea eb ec ed
    ext <;> simp [rawQ,ea,eb,ec,ed,absQM31,absCM31,absM31]

/-- Final reduction of raw dot-product limbs, with no input range restriction. -/
theorem qm31_dot_finish (a b c d : U64) :
    ∃ z, (do
      let m ← aspis_core.field.M31.reduce_u64 a
      let m1 ← aspis_core.field.M31.reduce_u64 b
      let c0 ← aspis_core.field.CM31.new m m1
      let m2 ← aspis_core.field.M31.reduce_u64 c
      let m3 ← aspis_core.field.M31.reduce_u64 d
      let c1 ← aspis_core.field.CM31.new m2 m3
      Result.ok ({c0:=c0,c1:=c1} : aspis_core.field.QM31)) = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = rawQ a b c d := by
  obtain ⟨r,hr,cr,er⟩ := m31_reduce_u64_refines a
  obtain ⟨s,hs,cs,es⟩ := m31_reduce_u64_refines b
  obtain ⟨t,ht,ct,et⟩ := m31_reduce_u64_refines c
  obtain ⟨u,hu,cu,eu⟩ := m31_reduce_u64_refines d
  refine ⟨⟨⟨r,s⟩,⟨t,u⟩⟩, ?_, ⟨⟨cr,cs⟩,⟨ct,cu⟩⟩, ?_⟩
  · simp [hr,hs,ht,hu,aspis_core.field.CM31.new]
  · ext <;> simp [absQM31,absCM31,rawQ,er,es,et,eu]

#print axioms qm31_dot_raw_step
#print axioms qm31_dot_finish
end AspisRefine
