import FoldPack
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

open V2.ClientProof.Interval (Output Packed subtreeSize afterFill)
def FoldFits (w : WorkerScratch24) := Fits 40960 w.folded_leaf_bufs.slice w.ch w.scratch.slice

theorem encodeFold (calls : reversals) (d : BlockDomainF5) (hd : Shape d)
    (job : Packed) (a b : WorkerScratch24) (ha : FoldFits a) (hb : FoldFits b) :
    ∃ z c e s, afterFill a job d = .ok (d,z,c,s) ∧ afterFill b job d = .ok (d,z,e,s) ∧
      Fits 40960 z.slice c s.slice ∧ Fits 40960 z.slice e s.slice := by
  have p0 : Common 0 a.ch b.ch := ⟨ha.2.1,hb.2.1,by simp⟩
  obtain ⟨f0,h0,_⟩ := pick job 0#usize (by decide)
  obtain ⟨x0,a0,l0⟩ := pickChannel _ p0.left 0#usize (by decide)
  obtain ⟨y0,b0,r0⟩ := pickChannel _ p0.right 0#usize (by decide)
  obtain ⟨v0,s0,e0,g0,m0,t0⟩ := evaluate calls d hd f0 x0.slice y0.slice
    a.scratch.slice b.scratch.slice l0 r0 ha.2.2 hb.2.2
  have p1 := writeChannel _ _ 0#usize (by decide) p0 v0 m0
  obtain ⟨f1,h1,_⟩ := pick job 1#usize (by decide)
  obtain ⟨x1,a1,l1⟩ := pickChannel _ p1.left 1#usize (by decide)
  obtain ⟨y1,b1,r1⟩ := pickChannel _ p1.right 1#usize (by decide)
  obtain ⟨v1,s1,e1,g1,m1,t1⟩ := evaluate calls d hd f1 x1.slice y1.slice
    s0 s0 l1 r1 t0 t0
  have p2 := writeChannel _ _ 1#usize (by decide) p1 v1 m1
  obtain ⟨f2,h2,_⟩ := pick job 2#usize (by decide)
  obtain ⟨x2,a2,l2⟩ := pickChannel _ p2.left 2#usize (by decide)
  obtain ⟨y2,b2,r2⟩ := pickChannel _ p2.right 2#usize (by decide)
  obtain ⟨v2,s2,e2,g2,m2,t2⟩ := evaluate calls d hd f2 x2.slice y2.slice
    s1 s1 l2 r2 t1 t1
  have p3 := writeChannel _ _ 2#usize (by decide) p2 v2 m2
  obtain ⟨z,hz,kz,len⟩ := folded _ _ p3 a.folded_leaf_bufs b.folded_leaf_bufs ha.1 hb.1
  refine ⟨z,_,_,⟨s2⟩,?_,?_,⟨len,p3.left,t2⟩,len,p3.right,t2⟩
  · simp only [afterFill,alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,h0,h1,h2,a0,a1,a2,e0,e1,e2,hz]
  simp only [afterFill,alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,h0,h1,h2,b0,b1,b2,g0,g1,g2,kz]

#print axioms encodeFold
end V2.ClientProof.Buffer
