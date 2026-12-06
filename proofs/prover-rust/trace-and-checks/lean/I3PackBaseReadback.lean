import I3PackBaseRaw
import I3PackPadding
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem qm31_pack_four (values : Slice aspis_core.field.QM31) (out : aspis_core.field.QM31)
    (hl : values.val.length=4) (cv : ∀ q ∈ values.val, CanonQM31 q)
    (success : aspis_core.field.qm31_pack_base4 values=ok out) :
    CanonQM31 out ∧ absQM31 out=towerPack4 (absQM31 values.val[0]!) (absQM31 values.val[1]!)
      (absQM31 values.val[2]!) (absQM31 values.val[3]!) := by
  have el : Slice.len values=4#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len,hl]
  unfold aspis_core.field.qm31_pack_base4 at success
  simp only [el,massert,le_refl,ite_true,bind_ok] at success
  obtain ⟨⟨s,back⟩,hi,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨copied,hcopy,success⟩ := I1.bind_returns _ _ _ success
  have epad := pack_padding_four values hl _ s copied back hi hcopy
  obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c,hc,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨d,hd,success⟩ := I1.bind_returns _ _ _ success
  simp only [aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call,lift,bind_ok] at success
  obtain ⟨m0,h0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c0,hc0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m3,h3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c1,hc1,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  change aspis_core.field.M31.reduce_u64 (packBaseWord a b c d 0)=ok m0 at h0
  change aspis_core.field.M31.reduce_u64 (packBaseWord a b c d 1)=ok m1 at h1
  change aspis_core.field.M31.reduce_u64 (packBaseWord a b c d 2)=ok m2 at h2
  change aspis_core.field.M31.reduce_u64 (packBaseWord a b c d 3)=ok m3 at h3
  let raw : Array U64 4#usize := Array.make 4#usize
    [packBaseWord a b c d 0,packBaseWord a b c d 1,packBaseWord a b c d 2,packBaseWord a b c d 3]
  obtain ⟨co,eo⟩ := dot_finish raw _ _ _ _ m0 m1 m2 m3 c0 c1
    (array4_index_i3 raw 0#usize (by decide)) (array4_index_i3 raw 1#usize (by decide))
    (array4_index_i3 raw 2#usize (by decide)) (array4_index_i3 raw 3#usize (by decide)) h0 h1 h2 h3 hc0 hc1
  have ea : a=values.val[0]! := by
    have e := I2.index_read (back copied) 0#usize a ha
    simpa only [Array.getElem!_Nat_eq,epad,show (0#usize).val=0 from rfl] using e
  have eb : b=values.val[1]! := by
    have e := I2.index_read (back copied) 1#usize b hb
    simpa only [Array.getElem!_Nat_eq,epad,show (1#usize).val=1 from rfl] using e
  have ec : c=values.val[2]! := by
    have e := I2.index_read (back copied) 2#usize c hc
    simpa only [Array.getElem!_Nat_eq,epad,show (2#usize).val=2 from rfl] using e
  have ed : d=values.val[3]! := by
    have e := I2.index_read (back copied) 3#usize d hd
    simpa only [Array.getElem!_Nat_eq,epad,show (3#usize).val=3 from rfl] using e
  have ca : CanonQM31 a := by rw [ea]; exact list_get_preserves _ _ cv 0 (by omega)
  have cb : CanonQM31 b := by rw [eb]; exact list_get_preserves _ _ cv 1 (by omega)
  have cc : CanonQM31 c := by rw [ec]; exact list_get_preserves _ _ cv 2 (by omega)
  have cd : CanonQM31 d := by rw [ed]; exact list_get_preserves _ _ cv 3 (by omega)
  refine ⟨co,?_⟩
  have e : ∀ l : Fin 4, limbProjection l (absQM31 ⟨c0,c1⟩)=
      limbProjection l (towerPack4 (absQM31 a) (absQM31 b) (absQM31 c) (absQM31 d)) := by
    intro l
    rw [eo l]
    have er : raw[l.val]! = (packBaseWord a b c d l.val) := by fin_cases l <;> rfl
    rw [er,packBaseWord_field a b c d ca cb cc cd l]
  rw [←ea,←eb,←ec,←ed]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  ext <;> assumption

#print axioms qm31_pack_four
end I3
