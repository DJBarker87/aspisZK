import ScanParts
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

theorem scan_core (b : Slice U8) :
    ∃ j t xs rem ys u bad m,
      core.slice.Slice.chunks_exact b 32#usize = Result.ok ⟨xs,rem⟩ ∧
      scan_words_canonical_loop0 ⟨xs,rem⟩ 0#u64 = Result.ok bad ∧
      Slice.len b / 32#usize = Result.ok j ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        b {start := Usize.wrapping_mul j 32#usize} = Result.ok t ∧
      t.val = b.val.drop (32*(b.val.length/32)) ∧
      core.slice.Slice.chunks_exact t 8#usize = Result.ok ⟨ys,u⟩ ∧
      scan_words_canonical_loop1 ⟨ys,u⟩ bad = Result.ok m ∧
      (clean m ↔ firstWords (bytes b.val) (2*(b.val.length/8))) := by
  obtain ⟨j,t,div,tail,eq⟩ := scan_tail b 32#usize (by decide)
  obtain ⟨xs,rem,cx,sx,hx⟩ := full_words b 32#usize 8 (b.val.length/32)
    (by decide) rfl (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨bad,ev,good⟩ := scan32_loop xs rem 0#u64 sx
  obtain ⟨ys,u,cy,sy,hy⟩ := full_words t 8#usize 2 (t.val.length/8)
    (by decide) rfl (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨m,ev',good'⟩ := scan8_loop ys u bad sy
  have z : clean 0#u64 := ⟨rfl,rfl⟩
  refine ⟨j,t,xs,rem,ys,u,bad,m,cx,ev,div,tail,eq,cy,ev',?_⟩
  simp only [UScalar.ofNatCore_val_eq] at hx hy
  rw [good',good,hx,hy,show (clean 0#u64) = True from eq_true z,true_and,scan_parts b t eq]

open scoped Classical
theorem scan_canonical (b : Slice U8) (n : ℕ) (len : b.val.length = n) (aligned : n%8 = 0) :
    scan_words_canonical b = Result.ok (decide (wordsOK (bytes b.val) n)) := by
  obtain ⟨j,t,xs,rem,ys,u,bad,m,cx,ev,div,tail,eq,cy,ev',ok⟩ := scan_core b
  obtain ⟨k,r,div',tail',eq'⟩ := scan_tail t 8#usize (by decide)
  have lt := congrArg List.length eq
  simp only [List.length_drop] at lt
  have empty : r.val.length = 0 := by
    rw [eq',List.length_drop,UScalar.ofNatCore_val_eq]
    omega
  have ne : Slice.len r ≠ 4#usize := fun e => by
    have : r.val.length = 4 := congrArg UScalar.val e
    omega
  have test : clean m ↔ wordsOK (bytes b.val) n := by
    rw [ok,wordsOK,bytes_length,len,show 2*(n/8) = n/4 by omega]
    simp [firstWords]
  simp only [scan_words_canonical,cx,ev,div,tail,cy,ev',div',tail',bind_ok,bind_lift,
    bne_iff_ne,ne_eq,clean_mask,test,ne,↓reduceIte,core.slice.Slice.is_empty,Slice.length,empty]
  by_cases can : wordsOK (bytes b.val) n <;> simp [can]

#print axioms scan_core
#print axioms scan_canonical
end
end V2.Refine
