import Butterfly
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

open BlockDomainF5
abbrev Coeff := Array M31x4 256#usize

theorem indexByte (x : U8) : (UScalar.cast .Usize x).val < (256#usize).val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
  scalar_tac

theorem firstStage (calls : reversals) (a : Coeff) (t : alloc.vec.Vec U32)
    (len : t.val.length = 4) :
    Overwrites 1024 (eval_256_m31x4_loop0 ⟨0#usize,128#usize⟩ a · 4#usize t) := by
  apply overwriteLoop 128#usize 8 1024 rfl (fun (r,x) => eval_256_m31x4_loop0.body a 4#usize t r x)
  · intro i hi x y p
    change i.val < 128 at hi
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := calls.2 i hi
    obtain ⟨aa,ha,_⟩ := pick a _ (indexByte u)
    obtain ⟨bb,hb,_⟩ := pick a _ (indexByte v)
    let start := Usize.wrapping_mul i (twice 4#usize)
    let stop := Usize.wrapping_mul (inc i) (twice 4#usize)
    have eq : (twice 4#usize).val = 8 := by
      rw [twice,mul (by decide)]; rfl
    have next := number i 128#usize hi
    have e : start.val = 8*i.val := by
      unfold start; rw [mul (by rw [eq]; omega),eq,Nat.mul_comm]
    have f : stop.val = 8*(i.val+1) := by
      unfold stop; rw [mul (by rw [eq,next]; omega),eq,next,Nat.mul_comm]
    rw [← e] at p
    obtain ⟨_,_,_,_,_,l,r,h,k,q⟩ := segment (b := stop) p (by omega) (by omega)
      _ (show Overwrites (stop.val-start.val) (eval_256_m31x4_loop0_loop0 ⟨0#usize,4#usize⟩ t aa bb)
        from by rw [show stop.val-start.val = 2*(4#usize).val by rw [UScalar.ofNatCore_val_eq]; omega]
                exact butterflyFirst _ (by decide) _ _ _ len)
    rw [f] at q
    simp only [mutablePart,start,stop,twice,inc] at l r
    refine ⟨_,_,?_,?_,q⟩ <;>
      simp only [eval_256_m31x4_loop0.body,more i 128#usize hi,uncurry,lift,bind_ok,
        hu,hv,ha,hb,l,r,h,k]
  intro x
  simp only [eval_256_m31x4_loop0.body,ended,uncurry,bind_ok]


theorem later (top k c : Usize) (htop : 0 < top.val) (size : top.val*c.val = 1024)
    (half : c.val = 2*k.val) (t : Slice U32) (len : t.val.length = k.val)
    (s : V) (hs : s.val.length = 1024) :
    Overwrites 1024 (fun x => eval_256_m31x4.stage_loop0 ⟨0#usize,top⟩ t s x c k) := by
  have small := Nat.mul_le_mul_right c.val htop
  rw [Nat.one_mul,size] at small
  have pos : 0 < c.val := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at size; contradiction)
  have cap := Nat.mul_le_mul_left top.val pos
  rw [Nat.mul_one,size] at cap
  apply overwriteLoop top c.val 1024 ((Nat.mul_comm ..).trans size)
    (fun (r,x) => eval_256_m31x4.stage_loop0.body t s c k r x)
  · intro i hi x y p
    have bound := Nat.mul_le_mul_right c.val hi
    rw [size,Nat.succ_mul] at bound
    have next := number i top hi
    let a := Usize.wrapping_mul (twice i) k
    let b := Usize.wrapping_mul (odd i) k
    let d := Usize.wrapping_mul (Usize.wrapping_add (twice i) 2#usize) k
    let start := Usize.wrapping_mul i c
    let stop := Usize.wrapping_mul (inc i) c
    have e : start.val = c.val*i.val := by unfold start; rw [mul (by omega),Nat.mul_comm]
    have f : stop.val = c.val*(i.val+1) := by
      unfold stop; rw [mul (by rw [next,Nat.succ_mul]; omega),next,Nat.mul_comm]
    rw [Nat.mul_comm c.val i.val] at e
    have fin : stop.val = start.val+c.val := by rw [f,e,Nat.mul_succ,Nat.mul_comm c.val i.val]
    have smalli : 2*i.val+2 ≤ 1024 := by
      have kk := Nat.mul_le_mul_left i.val (show 2 ≤ c.val by omega)
      rw [Nat.mul_comm i.val 2] at kk
      omega
    have evenEq : (twice i).val = 2*i.val := mul (by change 2*i.val ≤ 1024; omega)
    have oddEq : (odd i).val = 2*i.val+1 := by
      unfold odd; rw [plus (by change (twice i).val+1 ≤ 1024; omega),evenEq]; rfl
    have endEq : (Usize.wrapping_add (twice i) 2#usize).val = 2*i.val+2 := by
      rw [plus (by change (twice i).val+2 ≤ 1024; omega),evenEq]; rfl
    have ae : (twice i).val*k.val = start.val := by rw [evenEq,e,half]; ring
    have be : (odd i).val*k.val = start.val+k.val := by rw [oddEq,e,half]; ring
    have de : (Usize.wrapping_add (twice i) 2#usize).val*k.val = stop.val := by
      rw [endEq,fin,e,half]; ring
    have ea : a.val = start.val := (mul (by omega)).trans ae
    have eb : b.val = start.val+k.val := (mul (by omega)).trans be
    have ed : d.val = stop.val := (mul (by omega)).trans de
    obtain ⟨u,hu,eu⟩ := slice_subslice_ok s a b (by omega) (by omega)
    obtain ⟨v,hv,ev⟩ := slice_subslice_ok s b d (by omega) (by omega)
    have lu : u.val.length = k.val := by rw [eu,list_length_slice _ _ _ (by omega) (by omega)]; omega
    have lv : v.val.length = k.val := by rw [ev,list_length_slice _ _ _ (by omega) (by omega)]; omega
    rw [Nat.mul_comm,← e] at p
    have ok := butterfly k (by omega) t u v len lu lv
    rw [show 2*k.val = stop.val-start.val by omega] at ok
    obtain ⟨_,_,_,_,_,l,r,h,j,q⟩ := segment (b := stop) p (by omega) (by omega) _ ok
    rw [f] at q
    simp only [mutablePart,start,stop,inc] at l r
    simp only [a,b,d,odd,twice] at hu hv
    refine ⟨_,_,?_,?_,q⟩ <;>
      simp only [eval_256_m31x4.stage_loop0.body,more i top hi,uncurry,lift,bind_ok,hu,hv,l,r,h,j]
  intro x
  simp only [eval_256_m31x4.stage_loop0.body,ended,uncurry,bind_ok]

end V2.ClientProof.Buffer
