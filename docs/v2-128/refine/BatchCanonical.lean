import ColumnsRun
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem batch_canonical {data ood : Slice U8} {values g inactive k z}
    (decoded : Decoded data 120 values) (good : wordsOK (bytes ood.val) 1800)
    (ck : CanonF k) (ci : CanonG inactive)
    (run : batch_parts_and_horner_g_commuted g (alloc.vec.Vec.deref values) ood inactive k =
      Result.ok z) : CanonG z := by
  obtain ⟨b,eb,_,h⟩ := build_multiplier k ck
  obtain ⟨out,eout,cols⟩ := columns_run decoded good h (Array.repeat 30#usize Quintic.ZERO)
    0#usize (by decide) (by simp [ColumnsOK])
  obtain ⟨v,ev,cv,_⟩ := cols 0 (by decide)
  have index : Array.index_usize out 0#usize = Result.ok v := by
    simpa [Array.index_usize] using ev
  simp only [batch_parts_and_horner_g_commuted,eb,eout,index,bind_ok,Decic.new] at run
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨q,eq,run⟩ := bind_result run
  obtain ⟨lo,elo,clo,_⟩ := f_add q v (dense_canonical eq) cv
  rw [elo,bind_ok] at run
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨hi,ehi,run⟩ := bind_result run
  obtain ⟨u,eu,cu,_⟩ := g_scale_add ⟨lo,hi⟩ inactive k ⟨clo,dense_canonical ehi⟩ ci ck
  rw [run,Result.ok.injEq] at eu
  exact eu.symm ▸ cu

theorem ood_canonical {b ood : Slice U8} (valid : wireChecks (bytes b.val))
    (read : sectionAt b 8040#usize 9840#usize = Result.ok ood) :
    wordsOK (bytes ood.val) 1800 := by
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨s,e,_,eq⟩ := region b 8040#usize 9840#usize 1800 (by simp) (by simp; omega)
  have es : s = ood := by rw [← Result.ok.injEq,← e]; exact read
  subst s
  rw [eq]
  simpa [slice,List.take_take] using checked_window _ _ 0 1800 valid.2.1 (by decide)

#print axioms batch_canonical
#print axioms ood_canonical
end
end V2.Refine
