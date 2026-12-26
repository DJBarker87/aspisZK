import Channels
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

theorem phi (x y : U32) (h : Array M31x4 4#usize) :
    ∃ z, speed_kernels.phi_inverse_m31x4 x y h = .ok z := by
  obtain ⟨m,hm⟩ := Domain.m31_mul_ok x y
  obtain ⟨u,h0,_⟩ := pick h 0#usize (by decide)
  obtain ⟨v,h1,_⟩ := pick h 1#usize (by decide)
  obtain ⟨w,h2,_⟩ := pick h 2#usize (by decide)
  obtain ⟨z,h3,_⟩ := pick h 3#usize (by decide)
  obtain ⟨a,ha⟩ := mul_scalarOk v y
  obtain ⟨b,hb⟩ := mul_scalarOk w x
  obtain ⟨c,hc⟩ := mul_scalarOk z m
  obtain ⟨p,hp⟩ := addOk u b
  obtain ⟨r,hr⟩ := subOk u b
  obtain ⟨q,hq⟩ := addOk a c
  obtain ⟨s,hs⟩ := subOk a c
  obtain ⟨_,l⟩ := addOk p q
  obtain ⟨_,k⟩ := subOk p q
  obtain ⟨_,j⟩ := subOk r s
  obtain ⟨_,i⟩ := addOk r s
  simp only [speed_kernels.phi_inverse_m31x4,hm,h0,h1,h2,h3,ha,hb,hc,hp,hr,hq,hs,l,k,j,i,bind_ok]
  exact ⟨_,rfl⟩

abbrev Bytes := Slice U8
abbrev write4 (x : U32) (s : Bytes) :=
  core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice (core.num.U32.to_le_bytes x))

theorem word (x : U32) : Overwrites 4 (write4 x) := by
  intro a b ha hb
  let t := Array.to_slice (core.num.U32.to_le_bytes x)
  have len : t.val.length = 4 := by
    simp only [t,Array.to_slice,Slice.from_val,Array.property,UScalar.ofNatCore_val_eq]
  exact ⟨t,ite_eq_left (show a.len = t.len from UScalar.val_eq_imp _ _ (ha.trans len.symm)),
    ite_eq_left (show b.len = t.len from UScalar.val_eq_imp _ _ (hb.trans len.symm)),len⟩

theorem storeWord {a b : Usize} {x y : Bytes} {n : Nat} (p : Prefix n a.val x y)
    (sz : b.val-a.val = 4) (bn : b.val ≤ n) (v : U32) :
    ∃ u w f g z, mutablePart x a b = .ok (u,f) ∧ mutablePart y a b = .ok (w,g) ∧
      write4 v u = .ok z ∧ write4 v w = .ok z ∧ Prefix n b.val (f z) (g z) :=
  segment p (by omega) bn _ (by rw [sz]; exact word v)

theorem store8 (v : M31x4) : Overwrites 8 v.store_le_8 := by
  intro x y hx hy
  have p0 : Prefix 8 (0#usize).val x y := ⟨hx,hy,by simp⟩
  obtain ⟨v0,e0,_⟩ := pick v 0#usize (by decide)
  obtain ⟨_,_,_,_,_,a0,b0,u0,w0,p1⟩ := storeWord (b := 4#usize) p0 (by decide) (by decide) v0
  obtain ⟨v1,e1,_⟩ := pick v 1#usize (by decide)
  obtain ⟨_,_,_,_,_,a1,b1,u1,w1,p2⟩ := storeWord (b := 8#usize) p1 (by decide) (by decide) v1
  have eq := identical p2 (fun _ h => h)
  simp only [mutablePart,write4] at a0 b0 u0 w0 a1 b1 u1 w1
  refine ⟨_,?_,?_,p2.left⟩ <;>
    simp only [M31x4.store_le_8,lift,bind_ok,uncurry,e0,a0,b0,u0,w0,e1,a1,b1,u1,w1,eq]

theorem store16 (v : M31x4) : Overwrites 16 v.store_le_16 := by
  intro x y hx hy
  have p0 : Prefix 16 (0#usize).val x y := ⟨hx,hy,by simp⟩
  obtain ⟨v0,e0,_⟩ := pick v 0#usize (by decide)
  obtain ⟨_,_,_,_,_,a0,b0,u0,w0,p1⟩ := storeWord (b := 4#usize) p0 (by decide) (by decide) v0
  obtain ⟨v1,e1,_⟩ := pick v 1#usize (by decide)
  obtain ⟨_,_,_,_,_,a1,b1,u1,w1,p2⟩ := storeWord (b := 8#usize) p1 (by decide) (by decide) v1
  obtain ⟨v2,e2,_⟩ := pick v 2#usize (by decide)
  obtain ⟨_,_,_,_,_,a2,b2,u2,w2,p3⟩ := storeWord (b := 12#usize) p2 (by decide) (by decide) v2
  obtain ⟨v3,e3,_⟩ := pick v 3#usize (by decide)
  obtain ⟨_,_,_,_,_,a3,b3,u3,w3,p4⟩ := storeWord (b := 16#usize) p3 (by decide) (by decide) v3
  have eq := identical p4 (fun _ h => h)
  simp only [mutablePart,write4] at a0 b0 u0 w0 a1 b1 u1 w1 a2 b2 u2 w2 a3 b3 u3 w3
  refine ⟨_,?_,?_,p4.left⟩ <;>
    simp only [M31x4.store_le_16,lift,bind_ok,uncurry,e0,a0,b0,u0,w0,e1,a1,b1,u1,w1,e2,a2,b2,u2,w2,e3,a3,b3,u3,w3,eq]

theorem channel (c : Channels) (h : Sized c) (i j : Usize) (hi : i.val < 4) (hj : j.val < 1024) :
    ∃ v z, Array.index_usize c i = .ok v ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31x4) v j = .ok z := by
  have lt : i.val < c.val.length := by rw [c.property]; exact hi
  let v := c.val[i.val]
  obtain ⟨z,hz,_⟩ := Domain.read (n := 1024) (a := v) (b := v) j ⟨h _ hi,h _ hi,fun _ _ => rfl⟩ hj
  exact ⟨v,z,Funds5P.InitState.array_index_usize_eq _ _ _ (List.getElem?_eq_getElem lt),hz⟩

end V2.ClientProof.Buffer
