import Stages
import FoldRelation
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential


theorem fold_windows (b u v : Slice U8) (valid : wireChecks (bytes b.val))
    (e : sectionAt b 9880#usize 10120#usize = Result.ok u)
    (f : sectionAt b 10152#usize 10392#usize = Result.ok v) :
    bytes u.val = slice (bytes b.val) 9880 240 ∧
    bytes v.val = (slice (bytes b.val) 10120 272).drop 32 ∧
    wordsOK (bytes u.val) 240 ∧ wordsOK (bytes v.val) 240 := by
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨a,ha,ra⟩ := leaf_slice b 9880#usize 10120#usize (by decide) (by simp [len])
  obtain ⟨c,hc,rc⟩ := leaf_slice b 10152#usize 10392#usize (by decide) (by simp [len])
  unfold sectionAt at e f
  rw [e,Result.ok.injEq] at ha
  rw [f,Result.ok.injEq] at hc
  subst a c
  change bytes u.val = slice (bytes b.val) 9880 240 at ra
  change bytes v.val = slice (bytes b.val) 10152 240 at rc
  refine ⟨ra,?_,?_,?_⟩
  · rw [rc]
    simp only [slice,List.drop_take,List.drop_drop]
  · rw [ra]
    simpa [slice,List.drop_take,List.drop_drop,List.take_take] using
      checked_window _ _ 460 240 valid.2.1 (by decide)
  · rw [rc]
    simpa [slice,List.take_take] using checked_window _ _ 0 240 valid.2.2 (by decide)

#print axioms fold_windows
end
end V2.Refine
