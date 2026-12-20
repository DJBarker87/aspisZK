import Unroll
import TaggedStep
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
abbrev Samples17 := Array Quintic 17#usize
abbrev Samples10 := Array Quintic 10#usize
def rowRange (i : U8) : core.ops.range.Range U8 := ⟨i,27#u8⟩

theorem row_next (i : U8) (hi : i.val < 27) :
    ∃ j, j.val = i.val+1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepU8 (rowRange i) =
        Result.ok (some i,rowRange j) := by
  simp [core.iter.range.IteratorRange.next,rowRange,core.iter.range.StepU8,
    core.iter.range.UScalarStep,core.clone.CloneU8,core.cmp.PartialOrdU8,
    core.cmp.impls.PartialOrdU8.lt,core.iter.range.UScalarStep.forward_checked,hi]
  have small : 27 ≤ U8.max := by scalar_tac
  rw [dite_eq_left (hi.trans_le small),bind_ok]
  exact ⟨_,by simp,rfl⟩

theorem row_done :
    core.iter.range.IteratorRange.next core.iter.range.StepU8 (rowRange 27#u8) =
      Result.ok (none,rowRange 27#u8) := by
  simp [core.iter.range.IteratorRange.next,rowRange,core.iter.range.StepU8,
    core.iter.range.UScalarStep,core.cmp.PartialOrdU8,core.cmp.impls.PartialOrdU8.lt]

set_option maxRecDepth 4096 in
theorem row_body {H : Bytes → Block} (h : SHA H) (b : Slice U8)
    (s : SolanaDigest) (i j : U8) (state : Block) (w : Samples17) (a : Samples10)
    (v : Quintic) (cursor : Usize)
    (next : core.iter.range.IteratorRange.next core.iter.range.StepU8 (rowRange i) =
        Result.ok (some i,rowRange j))
    {step ks} (run : Returns H (Observed.read_rows_loop_body b s (rowRange i) state w a v cursor)
      step ks) :
    (∃ e, step = .done (state,w,a,v,cursor,some e)) ∨
    ∃ pos z sample sum w' a',
      Returns H (Observed.read_row i b cursor s state v) (.Ok (pos,z,sample,sum)) ks ∧
      step = .cont (rowRange j,z,w',a',sum,pos) := by
  simp only [Observed.read_rows_loop_body,next,returns_ok] at run
  obtain ⟨r,post,er,run,eq⟩ := (returns_bind h).mp run
  rcases r with ⟨pos,z,sample,total⟩|e
  · right
    refine ⟨pos,z,sample,total,?_⟩
    have low : 0#u8 ≤ i := by scalar_tac
    simp only [low,↓reduceIte,Aeneas.Std.lift] at run
    repeat' first | split at run | (obtain ⟨u,_,run⟩ := (returns_local h).mp run)
    all_goals
      obtain ⟨rfl,rfl⟩ := returns_pure.mp run
      rw [List.append_nil] at eq
      exact ⟨_,_,⟨er,eq.symm⟩,rfl⟩
  · exact .inl ⟨e,(returns_pure.mp run).1.symm⟩

#print axioms row_next
#print axioms row_done
#print axioms row_body
end
end V2.Refine
