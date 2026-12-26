import QuadRound
import DomainShape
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

theorem putStep {T : Type} (a : M31x4) (i : Usize) (hi : i.val < 4)
    (x : U32) (k : M31x4 → T) :
    ∃ v, Std.bind (Array.update a i x) (fun z =>
      Result.ok (ControlFlow.cont ((⟨inc i,4#usize⟩ : Range),k z) : ControlFlow (Range × T) M31x4)) =
      .ok (.cont (⟨inc i,4#usize⟩,v)) := by
  obtain ⟨z,h,_⟩ := V2.ClientProof.Matrix.update (fun _ => True) a i x hi (by intros; trivial) trivial
  exact ⟨k z,by rw [h,bind_ok]⟩

theorem addOk (a : M31x4) (s : M31x4) : ∃ z, M31x4.add a s = .ok z := by
  let o := Array.repeat 4#usize 0#u32
  let body := fun (r,x,b,y) => M31x4.add_loop.body r x b y
  let inv := fun (_ : Nat) (_ _ : M31x4 × M31x4 × M31x4) => True
  have step (i : Usize) (lt : i.val < 4) (t : M31x4 × M31x4 × M31x4) :
      ∃ v, body (⟨i,4#usize⟩,t) = .ok (.cont (⟨inc i,4#usize⟩,v)) := by
    obtain ⟨x,b,y⟩ := t
    obtain ⟨_,hx,_⟩ := pick x i lt
    obtain ⟨_,hs,_⟩ := pick b i lt
    simp only [body,M31x4.add_loop.body,more i 4#usize lt,hx,hs,bind_ok,uncurry,lift]
    exact putStep y i lt _ (fun z => (x,b,z))
  let start := (a,s,o)
  obtain ⟨u,_,h,_⟩ := both 4#usize inv (fun u => u.2.2) body start start trivial
    (by
      intro i hi u v _
      obtain ⟨x,hx⟩ := step i hi u
      obtain ⟨y,hy⟩ := step i hi v
      exact ⟨x,y,hx,hy,trivial⟩)
    (by rintro ⟨x,b,y⟩; simp only [body,M31x4.add_loop.body,ended,bind_ok,uncurry])
  change M31x4.add_loop ⟨0#usize,4#usize⟩ a s o = .ok _ at h
  unfold o at h
  exact ⟨u.2.2,by simp only [M31x4.add,bind_ok,h]⟩

theorem subOk (a : M31x4) (s : M31x4) : ∃ z, M31x4.sub a s = .ok z := by
  let o := Array.repeat 4#usize 0#u32
  let body := fun (r,x,b,y) => M31x4.sub_loop.body r x b y
  let inv := fun (_ : Nat) (_ _ : M31x4 × M31x4 × M31x4) => True
  have step (i : Usize) (lt : i.val < 4) (t : M31x4 × M31x4 × M31x4) :
      ∃ v, body (⟨i,4#usize⟩,t) = .ok (.cont (⟨inc i,4#usize⟩,v)) := by
    obtain ⟨x,b,y⟩ := t
    obtain ⟨_,hx,_⟩ := pick x i lt
    obtain ⟨_,hs,_⟩ := pick b i lt
    simp only [body,M31x4.sub_loop.body,more i 4#usize lt,hx,hs,bind_ok,uncurry,lift]
    exact putStep y i lt _ (fun z => (x,b,z))
  let start := (a,s,o)
  obtain ⟨u,_,h,_⟩ := both 4#usize inv (fun u => u.2.2) body start start trivial
    (by
      intro i hi u v _
      obtain ⟨x,hx⟩ := step i hi u
      obtain ⟨y,hy⟩ := step i hi v
      exact ⟨x,y,hx,hy,trivial⟩)
    (by rintro ⟨x,b,y⟩; simp only [body,M31x4.sub_loop.body,ended,bind_ok,uncurry])
  change M31x4.sub_loop ⟨0#usize,4#usize⟩ a s o = .ok _ at h
  unfold o at h
  exact ⟨u.2.2,by simp only [M31x4.sub,bind_ok,h]⟩

theorem mul_scalarOk (a : M31x4) (s : U32) : ∃ z, M31x4.mul_scalar a s = .ok z := by
  let o := Array.repeat 4#usize 0#u32
  let body := fun (r,x,y) => M31x4.mul_scalar_loop.body (UScalar.cast .U64 s) r x y
  let inv := fun (_ : Nat) (_ _ : M31x4 × M31x4) => True
  have step (i : Usize) (lt : i.val < 4) (t : M31x4 × M31x4) :
      ∃ v, body (⟨i,4#usize⟩,t) = .ok (.cont (⟨inc i,4#usize⟩,v)) := by
    obtain ⟨x,y⟩ := t
    obtain ⟨_,hx,_⟩ := pick x i lt

    simp only [body,M31x4.mul_scalar_loop.body,more i 4#usize lt,hx,bind_ok,uncurry,lift]
    exact putStep y i lt _ (fun z => (x,z))
  let start := (a,o)
  obtain ⟨u,_,h,_⟩ := both 4#usize inv (fun u => u.2) body start start trivial
    (by
      intro i hi u v _
      obtain ⟨x,hx⟩ := step i hi u
      obtain ⟨y,hy⟩ := step i hi v
      exact ⟨x,y,hx,hy,trivial⟩)
    (by rintro ⟨x,y⟩; simp only [body,M31x4.mul_scalar_loop.body,ended,bind_ok,uncurry])
  change M31x4.mul_scalar_loop ⟨0#usize,4#usize⟩ a o (UScalar.cast .U64 s) = .ok _ at h
  unfold o at h
  exact ⟨u.2,by simp only [M31x4.mul_scalar,lift,bind_ok,h]⟩
end V2.ClientProof.Buffer
