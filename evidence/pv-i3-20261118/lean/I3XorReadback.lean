import I3NativeMLE
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem complement_write (z out : Array aspis_core.field.QM31 10#usize)
    (idx : Usize) (a b : aspis_core.field.QM31)
    (hi : idx.val<10) (hz : ∀ x ∈ z.val, CanonQM31 x)
    (ha : Array.index_usize z idx=ok a)
    (hb : aspis_core.field.QM31.sub aspis_core.field.QM31.ONE a=ok b)
    (hu : Array.update z idx b=ok out) :
    (∀ x ∈ out.val, CanonQM31 x) ∧ ∀ i : Fin 10,
      absQM31 out[i.val]! =if idx.val=i.val then 1-absQM31 z[i.val]! else absQM31 z[i.val]! := by
  have ca := I1.array_index_preserves CanonQM31 z hz idx a ha
  obtain ⟨v,hv,cv,ev⟩ := qm31_sub_refines _ a qm31_one_canon ca
  have he : v=b := Result.ok_injective (hv.symm.trans hb)
  subst v
  refine ⟨array_update_predicate CanonQM31 z out idx b hz cv hu,?_⟩
  intro i
  by_cases hei : idx.val=i.val
  · rw [ite_eq_left hei,←hei,I2.update_read_written z out idx b
      (by simpa only [Array.length,Array.property,show (10#usize).val=10 from rfl] using hi) hu]
    rw [ev,absQM31_one,I2.index_read z idx a ha]
  · rw [ite_eq_right hei,I2.update_read_frame z out idx b i.val hei hu]

theorem xor_readback (z middle out : Array aspis_core.field.QM31 10#usize)
    (a7 b7 a6 b6 : aspis_core.field.QM31)
    (hz : ∀ x ∈ z.val, CanonQM31 x)
    (ha7 : Array.index_usize z 7#usize=ok a7)
    (hb7 : aspis_core.field.QM31.sub aspis_core.field.QM31.ONE a7=ok b7)
    (hu7 : Array.update z 7#usize b7=ok middle)
    (ha6 : Array.index_usize middle 6#usize=ok a6)
    (hb6 : aspis_core.field.QM31.sub aspis_core.field.QM31.ONE a6=ok b6)
    (hu6 : Array.update middle 6#usize b6=ok out) :
    (∀ x ∈ out.val, CanonQM31 x) ∧ ∀ i : Fin 10,
      absQM31 out[i.val]! =if i.val=6 ∨ i.val=7 then 1-absQM31 z[i.val]! else absQM31 z[i.val]! := by
  obtain ⟨cm,h7⟩ := complement_write z middle 7#usize a7 b7 (by decide) hz ha7 hb7 hu7
  obtain ⟨co,h6⟩ := complement_write middle out 6#usize a6 b6 (by decide) cm ha6 hb6 hu6
  refine ⟨co,?_⟩
  intro i
  rw [h6 i]
  by_cases he6 : i.val=6
  · have hn7 : (7#usize).val≠i.val := by change 7≠i.val; omega
    have he6' : (6#usize).val=i.val := by change 6=i.val; omega
    rw [ite_eq_left he6',h7 i,ite_eq_right hn7,ite_eq_left (Or.inl he6)]
  · have hn6 : (6#usize).val≠i.val := by change 6≠i.val; omega
    rw [ite_eq_right hn6,h7 i]
    by_cases he7 : i.val=7
    · have he7' : (7#usize).val=i.val := by change 7=i.val; omega
      rw [ite_eq_left he7',ite_eq_left (Or.inr he7)]
    · have hn7 : (7#usize).val≠i.val := by change 7≠i.val; omega
      rw [ite_eq_right hn7,ite_eq_right (by omega : ¬ (i.val=6 ∨ i.val=7))]

#print axioms complement_write
#print axioms xor_readback
end I3
