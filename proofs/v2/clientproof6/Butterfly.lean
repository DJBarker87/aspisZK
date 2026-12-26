import Overwrite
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

abbrev V := Slice M31x4
abbrev twice (i : Usize) := Usize.wrapping_mul 2#usize i
abbrev odd (i : Usize) := Usize.wrapping_add (twice i) 1#usize

theorem pair {x y : V} {n : Nat} (i : Usize) (H : 2*i.val+1 < n) (cap : n ≤ 1024)
    (p : Prefix n (2*i.val) x y) (a b : M31x4) (t : U32) :
    ∃ m u v x' y' x'' y'', b.mul_scalar t = .ok m ∧ a.add m = .ok u ∧ a.sub m = .ok v ∧
      Slice.update x (twice i) u = .ok x' ∧ Slice.update y (twice i) u = .ok y' ∧
      Slice.update x' (odd i) v = .ok x'' ∧ Slice.update y' (odd i) v = .ok y'' ∧
      Prefix n (2*(i.val+1)) x'' y'' := by
  have e : (twice i).val = 2*i.val := mul (by change 2*i.val ≤ 1024; omega)
  have o : (odd i).val = 2*i.val+1 := by
    unfold odd; rw [plus (by change (twice i).val+1 ≤ 1024; omega),e]; rfl
  obtain ⟨m,hm⟩ := mul_scalarOk b t
  obtain ⟨u,hu⟩ := addOk a m
  obtain ⟨v,hv⟩ := subOk a m
  rw [← e] at p
  obtain ⟨_,_,hx,hy,q⟩ := push p (by omega) u
  rw [e,← o] at q
  obtain ⟨_,_,hx',hy',r⟩ := push q (by omega) v
  rw [o,show 2*i.val+1+1 = 2*(i.val+1) by omega] at r
  exact ⟨_,_,_,_,_,_,_,hm,hu,hv,hx,hy,hx',hy',r⟩

theorem overwriteLoop (top : Usize) (w n : Nat) (size : w*top.val = n)
    (body : Range × V → Result (ControlFlow (Range × V) V))
    (step : ∀ i : Usize, i.val < top.val → ∀ x y, Prefix n (w*i.val) x y →
      ∃ u v, body (⟨i,top⟩,x) = .ok (.cont (⟨inc i,top⟩,u)) ∧
        body (⟨i,top⟩,y) = .ok (.cont (⟨inc i,top⟩,v)) ∧ Prefix n (w*(i.val+1)) u v)
    (stop : ∀ x, body (⟨top,top⟩,x) = .ok (.done x)) :
    Overwrites n (fun s => loop body (⟨0#usize,top⟩,s)) := by
  intro x y hx hy
  obtain ⟨u,v,l,r,p⟩ := both top (fun j => Prefix n (w*j)) id body x y
    ⟨hx,hy,by simp⟩ step stop
  change Prefix n (w*top.val) u v at p
  rw [size] at p
  cases identical p (fun _ h => h)
  exact ⟨_,l,r,p.left⟩

open BlockDomainF5

theorem butterflyFirst (k : Usize) (hk : k.val ≤ 512)
    (tw : alloc.vec.Vec U32) (a b : M31x4) (ht : tw.val.length = k.val)
    : Overwrites (2*k.val) (eval_256_m31x4_loop0_loop0 ⟨0#usize,k⟩ tw a b) := by
  apply overwriteLoop k 2 _ rfl (fun (r,x) => eval_256_m31x4_loop0_loop0.body tw a b r x)
  · intro i hi x y p
    obtain ⟨t,tt,_⟩ := Domain.read i (a := tw) (b := tw) (n := k.val)
      ⟨ht,ht,fun _ _ => rfl⟩ hi
    obtain ⟨_,_,_,_,_,u,v,hm,hu,hv,hx,hy,ux,uy,e⟩ :=
      pair i (by omega : 2*i.val+1 < 2*k.val) (by omega) p a b t
    unfold odd at ux uy
    unfold twice at hx hy ux uy
    refine ⟨u,v,?_,?_,e⟩ <;>
      simp only [eval_256_m31x4_loop0_loop0.body,more i k hi,uncurry,bind_ok,lift,
        tt,hm,hu,hv,hx,hy,ux,uy]
  intro x
  simp only [eval_256_m31x4_loop0_loop0.body,ended,uncurry,bind_ok]

theorem butterfly (k : Usize) (hk : k.val ≤ 512)
    (tw : Slice U32) (a b : V) (ht : tw.val.length = k.val)
    (ha : a.val.length = k.val) (hb : b.val.length = k.val)
    : Overwrites (2*k.val) (eval_256_m31x4.stage_loop0_loop0 ⟨0#usize,k⟩ tw a b) := by
  apply overwriteLoop k 2 _ rfl (fun (r,x) => eval_256_m31x4.stage_loop0_loop0.body tw a b r x)
  · intro i hi x y p
    obtain ⟨aa,ta⟩ := load a i (by omega)
    obtain ⟨bb,tb⟩ := load b i (by omega)
    obtain ⟨t,tt⟩ := load tw i (by omega)
    obtain ⟨_,_,_,_,_,u,v,hm,hu,hv,hx,hy,ux,uy,e⟩ :=
      pair i (by omega : 2*i.val+1 < 2*k.val) (by omega) p aa bb t
    unfold odd at ux uy
    unfold twice at hx hy ux uy
    refine ⟨u,v,?_,?_,e⟩ <;>
      simp only [eval_256_m31x4.stage_loop0_loop0.body,more i k hi,uncurry,bind_ok,lift,
        ta,tb,tt,hm,hu,hv,hx,hy,ux,uy]
  intro x
  simp only [eval_256_m31x4.stage_loop0_loop0.body,ended,uncurry,bind_ok]
end V2.ClientProof.Buffer
