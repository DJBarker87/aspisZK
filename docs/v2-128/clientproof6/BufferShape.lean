import FoldEvaluation
noncomputable section
namespace V2.ClientProof.Buffer
open Aeneas Aeneas.Std AspisV2Client f5w24_prover speed_kernels.m31_simd
open V2.ClientProof.Interval (inc number more ended returned Channels Pack reversals)
open V2.ClientProof.Matrix (pick Range plus)
open Domain (both Shape)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option pp.maxSteps 200

theorem made {T : Type} {inst : core.clone.Clone T} {x : T} {n : Usize} {v : alloc.vec.Vec T}
    (h : alloc.vec.from_elem inst x n = .ok v) : v.slice.val.length = n.val := by
  unfold alloc.vec.from_elem at h
  obtain ⟨l,_,h⟩ := returned h
  cases Result.ok_injective h
  simp only [alloc.vec.Vec.from,Slice.from_val]
  exact l.property.trans (List.length_replicate ..)

theorem sizes (w : WorkerScratch24) (h : WorkerScratch24.new = .ok (.Ok w)) :
    Fits 524288 w.c1_leaf_bufs.slice w.ch w.scratch.slice ∧
    Fits 163840 w.c2_leaf_bufs.slice w.ch w.scratch.slice ∧ FoldFits w := by
  unfold WorkerScratch24.new at h
  obtain ⟨s,_,h⟩ := returned h
  cases s with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨d,_,h⟩ := returned h
    cases d with
    | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok d =>
      simp only [bind_ok,lift,leaf1,leaf2,foldedWidth,V2.ClientProof.Interval.subtreeSize,STREAM_BLOCK] at h
      obtain ⟨u,hu,h⟩ := returned h
      obtain ⟨v,hv,h⟩ := returned h
      obtain ⟨z,hz,h⟩ := returned h
      obtain ⟨_,_,h⟩ := returned h
      obtain ⟨a,ha,h⟩ := returned h
      obtain ⟨b,hb,h⟩ := returned h
      obtain ⟨c,hc,h⟩ := returned h
      obtain ⟨e,he,h⟩ := returned h
      obtain ⟨s,hs,h⟩ := returned h
      obtain ⟨_,_,h⟩ := returned h
      obtain ⟨_,_,h⟩ := returned h
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      have fit : Sized (Array.make 4#usize [a,b,c,e]) := by
        intro j hj
        interval_cases j
        · exact made ha
        · exact made hb
        · exact made hc
        · exact made he
      have small := made hu
      have mid := made hv
      have fold := made hz
      rw [product (by decide)] at small mid fold
      exact ⟨⟨small,fit,made hs⟩,⟨mid,fit,made hs⟩,fold,fit,made hs⟩

#print axioms sizes
end V2.ClientProof.Buffer
