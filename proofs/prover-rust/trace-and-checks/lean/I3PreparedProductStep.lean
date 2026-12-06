import I3PreparedProductModel
import I3StdPrepareMap
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase I3SumProducts
set_option backward.isDefEq.respectTransparency false

theorem prepared_product_step
    (left : ThreePrepared) (index : Usize) (p : aspis_core.field.PreparedQm31Multiplier)
    (v : QM31Exact) (hp : PreparedQ p v) (hidx : Array.index_usize left index=ok p)
    (q : aspis_core.field.QM31) (cq : CanonQM31 q) (sum : aspis_core.field.CM31) (m0 m1 m2 : U32)
    (hs : aspis_core.field.CM31.add q.c0 q.c1=ok sum)
    (h0 : aspis_core.field.M31.add q.c0.a q.c0.b=ok m0)
    (h1 : aspis_core.field.M31.add q.c1.a q.c1.b=ok m1)
    (h2 : aspis_core.field.M31.add sum.a sum.b=ok m2)
    (before out : Array (Array U64 3#usize) 3#usize) (n : Nat) (hn : n ≤ 2)
    (hb : ∀ r, r < 3 → ∀ c, c < 3 → (matrixCell before r c).val ≤ n*channelProductBound)
    (success : aspis_core.field.qm31_sum_products3_prepared_loop0_loop0
      {start:=0#usize,«end»:=3#usize} left before index (generatedComponentMatrix q sum m0 m1 m2)=ok out) :
    ∀ r, r < 3 → ∀ c, c < 3 → (matrixCell out r c).val ≤ (n+1)*channelProductBound ∧
      ((matrixCell out r c).val : M31Exact)=((matrixCell before r c).val : M31Exact)+
        exactCMChannel (exactQMComponent v r) c*exactInputChannel q r c := by
  have hpr : PreparedQ ⟨generatedComponentMatrix q sum m0 m1 m2⟩ (absQM31 q) :=
    returned_total (prepare_qm31 q cq) (prepare_right_components q sum m0 m1 m2 hs h0 h1 h2)
  obtain ⟨cl,el⟩ := prepared_channels p v hp
  obtain ⟨cr,er⟩ := prepared_channels ⟨generatedComponentMatrix q sum m0 m1 m2⟩ (absQM31 q) hpr
  dsimp only at cr er
  have prodBound : ∀ r, r < 3 → ∀ c, c < 3 →
      (channelM31 p.components r c).val*(channelM31 (generatedComponentMatrix q sum m0 m1 m2) r c).val ≤ channelProductBound := by
    intro r hr c hc
    have hl := cl r hr c hc
    have hright := cr r hr c hc
    unfold CanonicalRawM31 at hl hright
    unfold channelProductBound m31Modulus
    have hll : (channelM31 p.components r c).val ≤ 2147483646 := by omega
    have hrr : (channelM31 (generatedComponentMatrix q sum m0 m1 m2) r c).val ≤ 2147483646 := by omega
    exact (Nat.mul_le_mul hll hrr).trans (by decide)
  have safe : ∀ r, r < 3 → ∀ c, c < 3 → (matrixCell before r c).val+
      (channelM31 p.components r c).val*(channelM31 (generatedComponentMatrix q sum m0 m1 m2) r c).val < u64Cardinality := by
    intro r hr c hc
    have hbound := hb r hr c hc
    have hpbound := prodBound r hr c hc
    have hfour := four_channel_products_fit_u64
    nlinarith
  have gen := generated_component_loop_corresponds before p.components (generatedComponentMatrix q sum m0 m1 m2) safe
  obtain ⟨actual,ha,post⟩ := (PVSourcePort.spec_iff_ok _ _).mp gen
  rw [prepared_component_loop_eq left index p hidx] at success
  cases Result.ok_injective (ha.symm.trans success)
  intro r hr c hc
  have ep : (matrixCell out r c).val=(matrixCell before r c).val+
      (channelM31 p.components r c).val*(channelM31 (generatedComponentMatrix q sum m0 m1 m2) r c).val := by
    simpa only [if_pos hr] using post r hr c hc
  refine ⟨?_,?_⟩
  · rw [ep]
    have hbound := hb r hr c hc
    have hpbound := prodBound r hr c hc
    nlinarith
  · rw [ep,Nat.cast_add,Nat.cast_mul,el r hr c hc,er r hr c hc]
    rfl

#print axioms prepared_product_step
end I3
