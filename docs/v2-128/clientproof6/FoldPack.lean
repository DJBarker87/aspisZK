import Encoders
import Filled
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

def Wrote (i : Nat) (x y : Output) := Prefix 40960 i x.slice y.slice

theorem pureOk {α : Type} (x : α) : (pure x : Result α) = .ok x := rfl

theorem sameReads (c b : Channels) (h : Common 3 c b) (k base : Usize) (y : Output) :
    pack_folded_loop0_loop0 ⟨0#usize,4#usize⟩ b y k base =
      pack_folded_loop0_loop0 ⟨0#usize,4#usize⟩ c y k base := by
    have get (i : Usize) (lt : i.val < 3) : Array.index_usize b i = Array.index_usize c i := by
      have e : c[i]? = b[i]? := h.eq i.val lt
      simp only [Array.index_usize,e]
    unfold pack_folded_loop0_loop0
    congr 1
    funext r
    obtain ⟨r,v⟩ := r
    simp only [pack_folded_loop0_loop0.body,get 0#usize (by decide),get 1#usize (by decide),
      get 2#usize (by decide)]

theorem fourPoints (c b : Channels) (h : Common 3 c b) (k : Usize) (hi : k.val < 256)
    (base : Usize) (eq : base.val = 160*k.val)
    (x y : Output) (init : Wrote base.val x y) :
    ∃ a z, pack_folded_loop0_loop0 ⟨0#usize,4#usize⟩ c x k base = .ok a ∧
      pack_folded_loop0_loop0 ⟨0#usize,4#usize⟩ b y k base = .ok z ∧ Wrote (160*(k.val+1)) a z := by
  let body := fun (r,x) => pack_folded_loop0_loop0.body c k base r x
  rw [sameReads c b h]
  let inv := fun i => Wrote (base.val+40*i)
  have start : inv 0 x y := by simpa [inv] using init
  have step (i : Usize) (lt : i.val < 4) (a z : Output) (p : inv i.val a z) :
      ∃ u v, body (⟨i,4#usize⟩,a) = .ok (.cont (⟨inc i,4#usize⟩,u)) ∧
        body (⟨i,4#usize⟩,z) = .ok (.cont (⟨inc i,4#usize⟩,v)) ∧ inv (i.val+1) u v := by
    let j := Usize.wrapping_add (Usize.wrapping_mul 4#usize k) i
    have hj : j.val < 1024 := by
      have m : (Usize.wrapping_mul 4#usize k).val = 4*k.val := mul (by change 4*k.val ≤ 1024; omega)
      unfold j; rw [plus (by omega)]; omega
    obtain ⟨_,m0,a0,b0⟩ := channel c h.left 0#usize j (by decide) hj
    obtain ⟨_,m1,a1,b1⟩ := channel c h.left 1#usize j (by decide) hj
    obtain ⟨_,m2,a2,b2⟩ := channel c h.left 2#usize j (by decide) hj
    let off := Usize.wrapping_add base (Usize.wrapping_mul 40#usize i)
    let l := Usize.wrapping_add off 16#usize
    let r := Usize.wrapping_add off 32#usize
    let t := Usize.wrapping_add off 40#usize
    have f : off.val = base.val+40*i.val := by
      have m : (Usize.wrapping_mul 40#usize i).val = 40*i.val := mul (by change 40*i.val ≤ 1024; omega)
      unfold off; rw [sum (by omega),m]
    have fl : l.val = off.val+16 := sum (by change off.val+16 ≤ 524288; omega)
    have fr : r.val = off.val+32 := sum (by change off.val+32 ≤ 524288; omega)
    have ft : t.val = off.val+40 := sum (by change off.val+40 ≤ 524288; omega)
    change Prefix 40960 (base.val+40*i.val) a.slice z.slice at p
    rw [← f] at p
    obtain ⟨_,_,_,_,_,u0,v0,x0,y0,p1⟩ := segment (b := l) p (by omega) (by omega)
      m0.store_le_16 (by rw [show l.val-off.val = 16 by omega]; exact store16 _)
    obtain ⟨_,_,_,_,_,u1,v1,x1,y1,p2⟩ := segment (b := r) p1 (by omega) (by omega)
      m1.store_le_16 (by rw [show r.val-l.val = 16 by omega]; exact store16 _)
    obtain ⟨_,_,_,_,_,u2,v2,x2,y2,p3⟩ := segment (b := t) p2 (by omega) (by omega)
      m2.store_le_8 (by rw [show t.val-r.val = 8 by omega]; exact store8 _)
    rw [show t.val = base.val+40*(i.val+1) by omega] at p3
    unfold j at b0 b1 b2
    simp only [mutablePart,core.slice.index.Slice.index_mut,l,r,t,off] at u0 u1 u2 v0 v1 v2
    refine ⟨⟨_⟩,⟨_⟩,?_,?_,p3⟩ <;>
      simp only [body,pack_folded_loop0_loop0.body,more i 4#usize lt,uncurry,lift,bind_ok,
        a0,b0,a1,b1,a2,b2,alloc.vec.Vec.index_mut,pureOk,bind_tc_ok,u0,u1,u2,v0,v1,v2,x0,x1,x2,y0,y1,y2]
  obtain ⟨_,_,a,z,p⟩ := both 4#usize inv id body _ _ start step
    (by intro v; simp only [body,pack_folded_loop0_loop0.body,ended,uncurry,bind_ok,id])
  unfold inv at p
  rw [show base.val+40*(4#usize).val = 160*(k.val+1) by rw [UScalar.ofNatCore_val_eq]; omega] at p
  exact ⟨_,_,a,z,p⟩


theorem folded (c b : Channels) (h : Common 3 c b) (x y : Output)
    (hx : x.val.length = 40960) (hy : y.val.length = 40960) :
    ∃ z, pack_folded c x = .ok z ∧ pack_folded b y = .ok z ∧ z.val.length = 40960 := by
  have same : pack_folded b y = pack_folded c y := by
    unfold pack_folded
    rw [subtreeSize,bind_ok,bind_ok]
    unfold pack_folded_loop0
    congr 1
    funext r
    obtain ⟨r,v⟩ := r
    simp only [pack_folded_loop0.body,sameReads c b h]
  rw [same]
  let body := fun (r,a) => pack_folded_loop0.body c r a
  let inv := fun i => Wrote (160*i)
  have init : inv 0 x y := ⟨hx,hy,by simp⟩
  obtain ⟨a,z,ha,hz,p⟩ := both 256#usize inv id body x y init
    (by
      intro i hi u v p
      change i.val < 256 at hi
      let base := Usize.wrapping_mul i 160#usize
      have eq : base.val = 160*i.val := by
        unfold base
        rw [product (by change i.val*160 ≤ 524288; omega),UScalar.ofNatCore_val_eq,Nat.mul_comm]
      unfold inv at p
      rw [← eq] at p
      obtain ⟨a,z,l,r,q⟩ := fourPoints c c ⟨h.left,h.left,fun _ _ => rfl⟩ i hi base eq u v p
      unfold base at l r
      refine ⟨a,z,?_,?_,q⟩ <;>
        simp only [body,pack_folded_loop0.body,more i 256#usize hi,uncurry,bind_ok,lift,foldedWidth,l,r])
    (by intro v; simp only [body,pack_folded_loop0.body,ended,uncurry,bind_ok,id])
  have eq : a = z := (alloc.vec.Vec.eq_iff _ _).mpr (congrArg Slice.val (identical p (fun _ h => h)))
  subst z
  unfold pack_folded
  rw [subtreeSize,bind_ok,bind_ok]
  exact ⟨a,ha,hz,p.left⟩

end V2.ClientProof.Buffer
