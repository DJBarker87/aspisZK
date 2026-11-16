import AspisQM31InverseRefine
import AspisPreparedInvariantRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Linear interpretation of unreduced CM31 Karatsuba channels. -/
def channelCM (a b c : U64) : CM31Exact :=
  ⟨(a.val : M31Exact) - (b.val : M31Exact),
    (c.val : M31Exact) - (a.val : M31Exact) - (b.val : M31Exact)⟩

/-- The third fixed channel index is in bounds, independently of usize width. -/
theorem array_three_third {α : Type} (a b c : α) :
    Array.index_usize (Array.make 3#usize [a,b,c]) 2#usize = Result.ok c := by
  simp [Array.index_usize]

theorem channel_cm_reconstruct_refines (a b c : U64) :
    ∃ z, aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call
      () (Array.make 3#usize [a,b,c]) = Result.ok z ∧ CanonCM31 z ∧
      absCM31 z = channelCM a b c := by
  obtain ⟨m0, h0, c0, e0⟩ := m31_reduce_u64_refines a
  obtain ⟨m1, h1, c1, e1⟩ := m31_reduce_u64_refines b
  obtain ⟨m2, h2, c2, e2⟩ := m31_reduce_u64_refines c
  obtain ⟨r, hr, cr, er⟩ := m31_sub_refines m0 m1 c0 c1
  obtain ⟨t, ht, ct, et⟩ := m31_sub_refines m2 m0 c2 c0
  obtain ⟨s, hs, cs, es⟩ := m31_sub_refines t m1 ct c1
  refine ⟨⟨r,s⟩, ?_, ⟨cr,cs⟩, ?_⟩
  · simp only [aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call,
      array_three_first,array_three_second,array_three_third,h0,h1,h2,hr,ht,hs,bind_ok]
  · ext <;> simp [absCM31, channelCM, er, es, et, e0, e1, e2]

theorem channel_qm_reconstruct_refines (a b c d e f g h i : U64) :
    ∃ z, aspis_core.field.qm31_from_karatsuba_channel_sums
      (Array.make 3#usize [Array.make 3#usize [a,b,c], Array.make 3#usize [d,e,f],
        Array.make 3#usize [g,h,i]]) = Result.ok z ∧ CanonQM31 z ∧
      absQM31 z = (⟨channelCM a b c + channelCM d e f * qm31R,
        channelCM g h i - channelCM a b c - channelCM d e f⟩ : QM31Exact) := by
  obtain ⟨m0,h0,c0,e0⟩ := channel_cm_reconstruct_refines a b c
  obtain ⟨m1,h1,c1,e1⟩ := channel_cm_reconstruct_refines d e f
  obtain ⟨m2,h2,c2,e2⟩ := channel_cm_reconstruct_refines g h i
  obtain ⟨r,hr,cr,er⟩ := cm31_mul_by_r_refines m1 c1
  obtain ⟨s,hs,cs,es⟩ := cm31_add_refines m0 r c0 cr
  obtain ⟨t,ht,ct,et⟩ := cm31_sub_refines m2 m0 c2 c0
  obtain ⟨u,hu,cu,eu⟩ := cm31_sub_refines t m1 ct c1
  refine ⟨⟨s,u⟩, ?_, ⟨cs,cu⟩, ?_⟩
  · simp only [aspis_core.field.qm31_from_karatsuba_channel_sums,
      array_three_first,array_three_second,array_three_third,h0,h1,h2,hr,hs,ht,hu,bind_ok]
  · simp [absQM31, es,eu,et,er,e0,e1,e2]

#print axioms array_three_third
#print axioms channel_cm_reconstruct_refines
#print axioms channel_qm_reconstruct_refines
end AspisRefine
