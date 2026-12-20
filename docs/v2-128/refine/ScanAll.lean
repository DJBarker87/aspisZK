import ScanCanonical
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_format
noncomputable section
open scoped Classical

theorem last_four (b r : Slice U8) (n : ℕ) (len : b.val.length = n)
    (tail : r.val = b.val.drop (8*(n/8))) (four : n%8 = 4) :
    wordsOK (bytes b.val) n ↔
      firstWords (bytes b.val) (2*(n/8)) ∧ (chunk r 0).val < p := by
  have last : (chunk r 0).val = Payload.word (bytes b.val) (4*(2*(n/8))) := by
    rw [chunk_val,show 4*(2*(n/8)) = 8*(n/8) by omega]
    simp [tail,Payload.word,bytes]
  rw [wordsOK,bytes_length,len,last]
  constructor
  · rintro ⟨_,ok⟩
    exact ⟨fun i hi => ok i (by omega),ok _ (by omega)⟩
  rintro ⟨full,final⟩
  refine ⟨rfl,fun i hi => ?_⟩
  by_cases h : i < 2*(n/8)
  · exact full i h
  rwa [show i = 2*(n/8) by omega]

/-- The packet predicate counts complete words. A partial word also
requires a separate divisibility check when the length is arbitrary. -/
theorem scan_canonical_all (b : Slice U8) (n : ℕ) (len : b.val.length = n) :
    scan_words_canonical b = Result.ok (decide (n%4 = 0 ∧ wordsOK (bytes b.val) n)) := by
  by_cases aligned : n%8 = 0
  · rw [scan_canonical b n len aligned]
    simp [show n%4 = 0 by omega]
  obtain ⟨j,t,xs,rem,ys,u,bad,m,cx,ev,div,tail,eq,cy,ev',ok⟩ := scan_core b
  obtain ⟨k,r,div',tail',eq'⟩ := scan_tail t 8#usize (by decide)
  have lt := congrArg List.length eq
  simp only [List.length_drop] at lt
  have rest : r.val = b.val.drop (8*(n/8)) := by
    rw [eq',UScalar.ofNatCore_val_eq,eq,List.drop_drop]
    congr 1
    rw [List.length_drop]
    omega
  have size : r.val.length = n%8 := by rw [rest,List.length_drop,len]; omega
  simp only [scan_words_canonical,cx,ev,div,tail,cy,ev',div',tail',bind_ok,bind_lift,
    bne_iff_ne,ne_eq,clean_mask]
  by_cases four : n%8 = 4
  · have sz : Slice.len r = 4#usize := UScalar.val_eq_imp _ _ (size.trans four)
    have test := last_four b r n len rest four
    rw [len] at ok
    rw [test,← ok]
    simp only [sz,↓reduceIte,slice_at r 0#usize (by simp [size,four]),
      slice_at r 1#usize (by simp [size,four]),slice_at r 2#usize (by simp [size,four]),
      slice_at r 3#usize (by simp [size,four]),bind_ok,UScalar.ofNatCore_val_eq,
      ge_iff_le,UScalar.le_equiv,emitted_P_val,show n%4 = 0 by omega,true_and]
    change (if ¬clean m then Result.ok false else
      if p ≤ (chunk r 0).val then Result.ok false else Result.ok true) = _
    by_cases c : clean m <;> by_cases l : (chunk r 0).val < p <;> simp [c,l,not_le.mpr,le_of_not_gt]
  · have ne : Slice.len r ≠ 4#usize := fun e =>
      four (size.symm.trans (congrArg UScalar.val e))
    have short : n%4 ≠ 0 := by omega
    simp [ne,short,core.slice.Slice.is_empty,Slice.length,size,aligned]

#print axioms last_four
#print axioms scan_canonical_all
end
end V2.Refine
