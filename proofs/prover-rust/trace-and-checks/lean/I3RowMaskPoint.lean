import I3SuffixLowBit
import I3SuffixBitWords
import I3AccumulateStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- The `j`-th Boolean coordinate (most significant first) of a row index. -/
def rowBit (row j : Nat) : QM31Exact := if (row/2^(9-j))%2=0 then 0 else 1

theorem row_mask_point_loop (platform : I1.PlatformWord64) (row : Usize)
    (out : Array aspis_core.field.QM31 10#usize)
    (h : host_semantic.row_mask_value_loop0 row (Array.repeat 10#usize aspis_core.field.QM31.ZERO) 0#usize 10#u32=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 10 → absQM31 out[j]! =rowBit row.val j := by
  unfold host_semantic.row_mask_value_loop0 at h
  apply I1.loop_return_invariant
    (fun s => host_semantic.row_mask_value_loop0.body row s.1 s.2.1 s.2.2)
    (fun s => s.2.1.val ≤ 10 ∧ s.2.2.val+s.2.1.val=10 ∧ (∀ q ∈ s.1.val, CanonQM31 q) ∧
      ∀ j, j < 10 → absQM31 s.1[j]! =if j < s.2.1.val then rowBit row.val j else 0)
    (fun r => (∀ q ∈ r.val, CanonQM31 q) ∧ ∀ j, j < 10 → absQM31 r[j]! =rowBit row.val j)
    ?_ (Array.repeat 10#usize aspis_core.field.QM31.ZERO,0#usize,10#u32)
    ⟨by change 0 ≤ 10; omega,by change 10+0=10; rfl,I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon,
      by
        intro j hj
        have h0 : j < (0#usize).val → False := by intro hh; change j < 0 at hh; omega
        rw [if_neg h0]
        simp only [Array.getElem!_Nat_eq,Array.repeat_val,show (10#usize).val=10 from rfl,
          List.getElem!_replicate,hj,↓reduceIte,absQM31_zero]⟩
    out h
  rintro ⟨p,i,s⟩ ⟨hi,hs,cp,ep⟩ flow hh
  dsimp only at hi hs cp ep
  unfold host_semantic.row_mask_value_loop0.body at hh
  by_cases hlt : i < 10#usize
  · have hiv : i.val < 10 := hlt
    simp only [hlt,ite_true,lift,bind_ok] at hh
    have hs1 : (U32.wrapping_sub s 1#u32).val=s.val-1 := by
      simpa only [show (1#u32).val=1 from rfl] using u32_wrap_sub_bounded s 1#u32 (by
        change 1 ≤ s.val; omega)
    have hbit := usize_shift_lowbit_value platform row (U32.wrapping_sub s 1#u32) (by omega)
    have hnext : (Usize.wrapping_add i 1#usize).val=i.val+1 := by
      simpa only [show (1#usize).val=1 from rfl] using
        I2.wrap_add_small platform i 1#usize (by simp; omega)
    obtain ⟨p1,hp1,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have hz : (Usize.wrapping_shr row (U32.wrapping_sub s 1#u32) &&& 1#usize)=0#usize ↔
        (row.val/2^(s.val-1))%2=0 := by
      rw [hs1] at hbit
      constructor
      · intro hh0
        have he := congrArg UScalar.val hh0
        simpa only [hbit,show (0#usize).val=0 from rfl] using he
      · intro hh0
        apply UScalar.eq_of_val_eq
        rw [hbit,hh0]
        rfl
    by_cases hb : (row.val/2^(s.val-1))%2=0
    · have hbz := hz.mpr hb
      simp only [hbz,bne_self_eq_false,Bool.false_eq_true,ite_false,bind_ok] at hp1
      cases Result.ok_injective hp1
      refine ⟨by show (Usize.wrapping_add i 1#usize).val ≤ 10; rw [hnext]; omega,?_,?_,?_⟩
      · change (U32.wrapping_sub s 1#u32).val+(Usize.wrapping_add i 1#usize).val=10
        rw [hs1,hnext]; omega
      · exact cp
      · intro j hj
        change absQM31 p[j]! =if j < (Usize.wrapping_add i 1#usize).val then rowBit row.val j else 0
        rw [hnext]
        by_cases hji : j < i.val
        · rw [if_pos (by omega),ep j hj,if_pos hji]
        · by_cases hje : j = i.val
          · subst hje
            have hnb : ¬ i.val < i.val := lt_irrefl _
            rw [ep i.val hj,if_neg hnb,if_pos (by omega)]
            simp only [rowBit,show 9-i.val=s.val-1 by omega,hb,ite_true]
          · rw [ep j hj,if_neg hji,if_neg (by omega)]
    · have hbn : ¬ (Usize.wrapping_shr row (U32.wrapping_sub s 1#u32) &&& 1#usize)=0#usize :=
        fun h0 => hb (hz.mp h0)
      have hbne : ((Usize.wrapping_shr row (U32.wrapping_sub s 1#u32) &&& 1#usize) != 0#usize)=true := by
        simpa only [bne_iff_ne,ne_eq] using hbn
      simp only [hbne,ite_true] at hp1
      refine ⟨by show (Usize.wrapping_add i 1#usize).val ≤ 10; rw [hnext]; omega,?_,?_,?_⟩
      · change (U32.wrapping_sub s 1#u32).val+(Usize.wrapping_add i 1#usize).val=10
        rw [hs1,hnext]; omega
      · exact array_update_predicate CanonQM31 p p1 i _ cp qm31_one_canon hp1
      · intro j hj
        change absQM31 p1[j]! =if j < (Usize.wrapping_add i 1#usize).val then rowBit row.val j else 0
        rw [hnext]
        by_cases hje : j = i.val
        · subst hje
          rw [I2.update_read_written p p1 i _ (by simpa only [Array.length,Array.property,show (10#usize).val=10 from rfl] using hiv) hp1,
            if_pos (by omega),absQM31_one]
          simp only [rowBit,show 9-i.val=s.val-1 by omega,hb,ite_false]
        · rw [I2.update_read_frame p p1 i _ j (Ne.symm hje) hp1,ep j hj]
          by_cases hji : j < i.val
          · rw [if_pos hji,if_pos (by omega)]
          · rw [if_neg hji,if_neg (by omega)]
  · have hnot : ¬ i.val < 10 := hlt
    simp only [hlt,ite_false] at hh
    cases Result.ok_injective hh
    have he : i.val=10 := by omega
    refine ⟨cp,?_⟩
    intro j hj
    rw [ep j hj,if_pos (by omega)]

#print axioms row_mask_point_loop
end I3
