import I3NativeMLE
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem returned_total {α : Type} {r : Result α} {P : α → Prop}
    (h : ∃ v, r=ok v ∧ P v) {z : α} (hz : r=ok z) : P z := by
  obtain ⟨v,hv,hp⟩ := h
  have he : v=z := Result.ok_injective (hv.symm.trans hz)
  simpa only [he] using hp

theorem linears_step (platform : I1.PlatformWord64)
    (point : Array aspis_core.field.QM31 10#usize)
    (suffix weighted suffix' weighted' : aspis_core.field.QM31) (k next : Usize)
    (hk : 0<k.val ∧ k.val≤10) (hp : ∀ y ∈ point.val, CanonQM31 y)
    (hs : CanonQM31 suffix) (hw : CanonQM31 weighted)
    (success : aspis_core.state_only_hiding.selected_mask_linears_loop.body point suffix weighted k=
      ok (.cont (suffix',weighted',next))) :
    next.val=k.val-1 ∧ CanonQM31 suffix' ∧ CanonQM31 weighted' ∧
    absQM31 suffix'=absQM31 suffix+absQM31 point[next.val]! ∧
    absQM31 weighted'=if next.val=0 then absQM31 weighted else absQM31 weighted+absQM31 suffix' := by
  unfold aspis_core.state_only_hiding.selected_mask_linears_loop.body at success
  have hgt : k>0#usize := hk.1
  simp only [hgt,↓reduceIte,lift,bind_ok] at success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨sf,hsf,success⟩ := I1.bind_returns _ _ _ success
  have cq := I1.array_index_preserves CanonQM31 point hp _ q hq
  obtain ⟨csf,esf⟩ := returned_total (qm31_add_refines suffix q hs cq) hsf
  have hv : (Usize.wrapping_sub k 1#usize).val=k.val-1 := by
    simpa only [show (1#usize).val=1 from rfl] using
      I2.wrap_sub_small platform k 1#usize (by simp; omega)
  split at success
  · rename_i hcond
    obtain ⟨w,hw',success⟩ := I1.bind_returns _ _ _ success
    cases Result.ok_injective success
    obtain ⟨cw,ew⟩ := returned_total (qm31_add_refines weighted suffix' hw csf) hw'
    have hnword : Usize.wrapping_sub k 1#usize≠0#usize := by
      intro he
      rw [he] at hcond
      simp at hcond
    have hnval : (Usize.wrapping_sub k 1#usize).val≠0 := by
      intro he
      exact hnword (UScalar.eq_of_val_eq he)
    refine ⟨hv,csf,cw,?_,?_⟩
    · rw [esf,I2.index_read point _ q hq]
    · rw [ite_eq_right hnval]
      exact ew
  · rename_i hcond
    cases Result.ok_injective success
    have hzword : Usize.wrapping_sub k 1#usize=0#usize := by
      by_contra hn
      have hb : (Usize.wrapping_sub k 1#usize != 0#usize)=true := by simp [hn]
      exact hcond hb
    have hzval : (Usize.wrapping_sub k 1#usize).val=0 := by rw [hzword]; rfl
    refine ⟨hv,csf,hw,?_,?_⟩
    · rw [esf,I2.index_read point _ q hq]
    · rw [ite_eq_left hzval]

#print axioms returned_total
#print axioms linears_step
end I3
