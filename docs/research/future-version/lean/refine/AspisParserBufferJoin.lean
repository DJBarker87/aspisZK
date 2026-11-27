import AspisParserPackedResults
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe
noncomputable section

/-- Exact split/rejoin/read behaviour of prepare_packed's buffer plumbing.
It is independent of all byte values and applies to every correctly sized
scratch allocation. No successful parsing or allocation is assumed. -/
theorem packed_buffer_join (scratch : alloc.vec.Vec U8)
    (hl : scratch.val.length=14759) :
    ∃ semanticOut y1Out back,
      core.slice.Slice.split_at_mut (alloc.vec.Vec.deref_mut scratch).1 13831#usize=
        .ok ((semanticOut,y1Out),back) ∧
      semanticOut.val.length=13831 ∧ y1Out.val.length=928 ∧
      semanticOut.val=scratch.val.take 13831 ∧ y1Out.val=scratch.val.drop 13831 ∧
      ∀ semantic y1 : Slice U8, semantic.val.length=13831 → y1.val.length=928 →
        let joined := (alloc.vec.Vec.deref_mut scratch).2 (back (semantic,y1))
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          joined {«end» := 13831#usize}=.ok semantic ∧
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
          joined {start := 13831#usize}=.ok y1 := by
  obtain ⟨⟨⟨semanticOut,y1Out⟩,back⟩,hs,hsl,hyl,hsv,hyv,hback⟩ := result_of_spec _ _
    (core.slice.Slice.split_at_mut.spec scratch.slice 13831#usize (by
      change 13831≤scratch.val.length
      omega))
  change semanticOut.val.length=13831 at hsl
  change y1Out.val.length=scratch.val.length-13831 at hyl
  change semanticOut.val=scratch.val.take 13831 at hsv
  change y1Out.val=scratch.val.drop 13831 at hyv
  change ∀ a b : Slice U8, a.val.length=13831 → b.val.length=scratch.val.length-13831 →
    (back (a,b)).val=a.val++b.val ∧ (back (a,b)).val.length=scratch.val.length at hback
  refine ⟨semanticOut,y1Out,back,hs,hsl,by omega,hsv,hyv,?_⟩
  intro semantic y1 hsem hy1
  obtain ⟨hjoined,hjl⟩ := hback semantic y1 hsem (by omega)
  have hto : core.slice.index.SliceIndexRangeToUsizeSlice.index
      {«end» := 13831#usize} (back (semantic,y1))=.ok semantic := by
    obtain ⟨s,hr,hrv,hrl⟩ := result_of_spec _ _
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        {«end» := 13831#usize} (back (semantic,y1)) (by
          change 13831≤(back (semantic,y1)).val.length
          change (back (semantic,y1)).val.length=scratch.val.length at hjl
          omega))
    have heq : s=semantic := by
      apply Slice.ext
      change s.val=(back (semantic,y1)).val.take 13831 at hrv
      rw [hrv,hjoined]
      have ht : (semantic.val++y1.val).take semantic.val.length=semantic.val := List.take_left
      simpa only [hsem] using ht
    simpa only [heq] using hr
  have hfrom : core.slice.index.SliceIndexRangeFromUsizeSlice.index
      {start := 13831#usize} (back (semantic,y1))=.ok y1 := by
    obtain ⟨s,hr,hrv,hrl⟩ := result_of_spec _ _
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        {start := 13831#usize} (back (semantic,y1)) (by
          change 13831≤(back (semantic,y1)).val.length
          change (back (semantic,y1)).val.length=scratch.val.length at hjl
          omega))
    have heq : s=y1 := by
      apply Slice.ext
      rw [hrv,hjoined]
      simpa [List.slice,hsem,hy1,List.drop_append,List.take_append]
    simpa only [heq] using hr
  exact ⟨hto,hfrom⟩

#print axioms packed_buffer_join
end
end AspisRefine.Parser
