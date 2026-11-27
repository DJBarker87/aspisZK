import AspisSemBSliceCells
import AspisSemBBinaryWeight
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- Two distinct scratch cells, preserving every other cell and canonicality. -/
theorem semB_scratch_add_two (s : Slice aspis_core.field.QM31) (wi pi : Usize)
    (w h : aspis_core.field.QM31) (bw : wi.val<s.val.length) (bp : pi.val<s.val.length)
    (hne : wi.val≠pi.val) (cs : ∀ j : Fin s.val.length, CanonQM31 s.val[j.val])
    (cw : CanonQM31 w) (ch : CanonQM31 h) :
    ∃ out, (do
      let old ← Slice.index_usize s wi
      let v ← aspis_core.field.QM31.add old w
      let s1 ← Slice.update s wi v
      let old1 ← Slice.index_usize s1 pi
      let v1 ← aspis_core.field.QM31.add old1 h
      Slice.update s1 pi v1)=.ok out ∧
      ∃ hl : out.val.length=s.val.length,
      (∀ j : Fin out.val.length, CanonQM31 out.val[j.val]) ∧
      ∀ j : Fin s.val.length,
        absQM31 (out.val[j.val]'(by rw [hl]; exact j.isLt))=
          absQM31 s.val[j.val]+(if j.val=wi.val then absQM31 w else 0)+
            (if j.val=pi.val then absQM31 h else 0) := by
  obtain ⟨v,hv,cv,ev⟩ := qm31_add_refines s.val[wi.val] w (cs ⟨wi.val,bw⟩) cw
  obtain ⟨s1,hs1,hl1,es1⟩ := semB_slice_update s wi v bw
  have ep : s1.val[pi.val]'(by rw [hl1]; exact bp)=s.val[pi.val] := by
    rw [es1 pi.val bp,if_neg (Ne.symm hne)]
  obtain ⟨v1,hv1,cv1,ev1⟩ := qm31_add_refines s.val[pi.val] h (cs ⟨pi.val,bp⟩) ch
  obtain ⟨out,hout,hl2,eout⟩ := semB_slice_update s1 pi v1 (by rw [hl1]; exact bp)
  refine ⟨out,?_,hl2.trans hl1,?_,?_⟩
  · simp only [semB_slice_index s wi bw,hv,hs1,bind_tc_eq,bind_ok,
      semB_slice_index s1 pi (by rw [hl1]; exact bp),ep,hv1,hout]
  · intro j
    rw [eout j.val (by rw [←hl2]; exact j.isLt)]
    split_ifs with hp
    · exact cv1
    · rw [es1 j.val (by rw [←hl1,←hl2]; exact j.isLt)]
      split_ifs
      · exact cv
      · exact cs ⟨j.val,by rw [←hl1,←hl2]; exact j.isLt⟩
  · intro j
    rw [eout j.val (by rw [hl1]; exact j.isLt)]
    by_cases hp : j.val=pi.val
    · rw [if_pos hp,if_pos hp,if_neg (by omega : j.val≠wi.val),add_zero,ev1]
      simp only [hp]
    · rw [if_neg hp,if_neg hp,add_zero,es1 j.val j.isLt]
      by_cases hw : j.val=wi.val
      · rw [if_pos hw,if_pos hw,ev]
        simp only [hw]
      · rw [if_neg hw,if_neg hw,add_zero]

#check semB_scratch_add_two
#print axioms semB_scratch_add_two
end AspisRefine.Semantic
