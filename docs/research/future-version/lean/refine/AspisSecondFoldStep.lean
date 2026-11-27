import AspisSecondFoldArithmetic
import AspisFinalPublicDots
import AspisFinalRange
import AspisParserScalar

set_option maxHeartbeats 800000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing
open aspis_r1_cost_probe.verifier.candidate.one_tx

abbrev SecondDots := Array EbyKDot 4#usize
abbrev SecondLine := Array aspis_core.field.QM31 6#usize

/-- Local source-helper for one successful read branch of second_fold.
The slice/read/accessor equalities are branch conditions, not a refinement
of those readers or of coefficients. All field and accumulator operations
following those reads are executed here. -/
theorem final_second_step (openings : Slice U8) (queries : Array U32 22#usize)
    (c : Coefficients) (g : aspis_r1_cost_probe.verifier.QueryGeometry)
    (it : core.ops.range.Range Usize) (second : SecondDots) (right : EbyKDot)
    (hi : it.start.val < it.end.val) (he : it.end.val ≤ 22)
    (record : Slice U8) (v : SecondValues) (a : Array aspis_core.field.M31 5#usize) (l : SecondLine)
    (power : aspis_core.field.QM31)
    (hrecord : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
      {start := Usize.wrapping_mul it.start 832#usize,
       «end» := Usize.wrapping_mul (Usize.wrapping_add it.start 1#usize) 832#usize} = Result.ok record)
    (hv : core.array.from_fn 4#usize
      second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact record = Result.ok v)
    (ha : aspis_r1_cost_probe.verifier.QueryGeometry.for_query g it.start = Result.ok a)
    (hl : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice SecondLine) c.line it.start = Result.ok l)
    (hrho : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31)
      c.rho it.start = Result.ok power)
    (cv : ∀ k : Fin 4, CanonE (v.val[k.val]'(by simp)))
    (cl : ∀ k : Fin 6, CanonQM31 (l.val[k.val]'(by simp))) (cp : CanonQM31 power)
    (bd : ∀ k : Fin 4, finalEDotBound (second.val[k.val]'(by simp)))
    (br : finalEDotBound right)
    (counts : ∀ k : Fin 4, (second.val[k.val]'(by simp)).count.val < 4096)
    (countr : right.count.val < 4096) :
    ∃ it' second' right', second_fold_loop.body openings queries c g it second right =
        Result.ok (ControlFlow.cont (it',second',right')) ∧
      it'.start.val = it.start.val+1 ∧ it'.end = it.end ∧
      (∀ k : Fin 4, finalEDotBound (second'.val[k.val]'(by simp)) ∧
        (second'.val[k.val]'(by simp)).count.val = (second.val[k.val]'(by simp)).count.val+1 ∧
        finalAbsEDot (second'.val[k.val]'(by simp)) = finalAbsEDot (second.val[k.val]'(by simp)) +
          finalSecondRaw (absM31 (a.val[2]'(by simp))) (absM31 (a.val[3]'(by simp)))
            (fun k => absE (v.val[k.val]'(by simp))) k *
              algebraMap QM31Exact AspisWideTower.WideExact
                (absQM31 (l.val[if k.val < 2 then 0 else 3]'(by split <;> simp)))) ∧
      finalEDotBound right' ∧ right'.count.val = right.count.val+1 := by
  obtain ⟨it',hx,hs,he'⟩ := Final.range_next_some it hi
  obtain ⟨u,w,d1,d2,p1,p2,x0,x1,x2,x3,hu,hw,hd1,hd2,hp1,hp2,h0,h1,h2,h3,cx,ex⟩ :=
    final_second_arithmetic v (a.val[2]'(by simp)) (a.val[3]'(by simp)) cv
  obtain ⟨s0,hs0,cs0,bs0,es0⟩ := final_eby_push_refines (second.val[0]'(by simp)) x0
    (l.val[0]'(by simp)) (bd 0) (counts 0) (cx 0) (cl 0)
  obtain ⟨s1,hs1,cs1,bs1,es1⟩ := final_eby_push_refines (second.val[1]'(by simp)) x1
    (l.val[0]'(by simp)) (bd 1) (counts 1) (cx 1) (cl 0)
  obtain ⟨s2,hs2,cs2,bs2,es2⟩ := final_eby_push_refines (second.val[2]'(by simp)) x2
    (l.val[3]'(by simp)) (bd 2) (counts 2) (cx 2) (cl 3)
  obtain ⟨s3,hs3,cs3,bs3,es3⟩ := final_eby_push_refines (second.val[3]'(by simp)) x3
    (l.val[3]'(by simp)) (bd 3) (counts 3) (cx 3) (cl 3)
  have hqi : it.start.val < 22 := by omega
  let query := queries.val[it.start.val]'(by simpa using hqi)
  let qi := UScalar.cast .Usize query
  obtain ⟨j,hj,ej⟩ := Final.result_of_spec _ _ (Usize.rem_spec qi (y := 4#usize) (by decide))
  have hj4 : j.val < 4 := by rw [ej]; exact Nat.mod_lt _ (by decide)
  obtain ⟨right',hr,cr,br',er⟩ := final_eby_push_refines right (v.val[j.val]'(by simpa using hj4))
    power br countr (cv ⟨j.val,hj4⟩) cp
  let second' : SecondDots := Array.make 4#usize [s0,s1,s2,s3]
  refine ⟨it',second',right',?_,hs,he',?_,br',cr⟩
  · have hr' := hrecord
    have hl' := hl
    have hrho' := hrho
    simp only [core.slice.index.Slice.index] at hr'
    simp only [alloc.vec.Vec.index_slice_index] at hl' hrho'
    have hq : Array.index_usize queries it.start = Result.ok query := by
      simp [Array.index_usize,hqi,query]
    have hopen : aspis_r1_cost_probe.compact.OPENING = Result.ok 832#usize := by
      simp only [aspis_r1_cost_probe.compact.OPENING,bind_ok]
      rw [Parser.usize_add_result 480#usize 128#usize 608#usize (by decide)]
      simp only [bind_ok]
      rw [Parser.usize_add_result 608#usize 32#usize 640#usize (by decide)]
      simp only [bind_ok]
      rw [Parser.usize_add_result 640#usize 32#usize 672#usize (by decide)]
      simp only [bind_ok]
      rw [Parser.usize_add_result 672#usize 128#usize 800#usize (by decide)]
      simp only [bind_ok]
      exact Parser.usize_add_result 800#usize 32#usize 832#usize (by decide)
    simp [second_fold_loop.body,hx,hopen,bind_lift,hr',hv,
      hu,hw,hd1,hd2,hl',ha,hp1,hp2,h0,h1,h2,h3,Array.index_usize,Array.index_mut_usize,
      Array.update,Array.set,hs0,hs1,hs2,hs3,push_e,core.result.Result.Insts.CoreOpsTry.branch,
      hqi,query,qi,hj,hj4,hrho',hr,second']
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hb : i < 4 := by simpa using hi
      interval_cases i <;> simp
  · intro k
    rcases k with ⟨k,hk⟩
    interval_cases k
    all_goals simp only [second',Array.make_val,List.getElem_cons_zero,List.getElem_cons_succ]
    · exact ⟨bs0,cs0,by simpa using es0.trans (congrArg (fun z => finalAbsEDot (second.val[0]'(by simp)) + z * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (l.val[0]'(by simp)))) (ex 0))⟩
    · exact ⟨bs1,cs1,by simpa using es1.trans (congrArg (fun z => finalAbsEDot (second.val[1]'(by simp)) + z * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (l.val[0]'(by simp)))) (ex 1))⟩
    · exact ⟨bs2,cs2,by simpa using es2.trans (congrArg (fun z => finalAbsEDot (second.val[2]'(by simp)) + z * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (l.val[3]'(by simp)))) (ex 2))⟩
    · exact ⟨bs3,cs3,by simpa using es3.trans (congrArg (fun z => finalAbsEDot (second.val[3]'(by simp)) + z * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (l.val[3]'(by simp)))) (ex 3))⟩

#print axioms final_second_step
end AspisRefine
