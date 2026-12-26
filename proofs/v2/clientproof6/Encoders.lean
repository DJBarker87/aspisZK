import Scatter11
import Scatter21
import Scatter22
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

abbrev Encoding := BlockDomainF5 × Bytes × Channels × V
def Fits (n : Nat) (x : Bytes) (c : Channels) (s : V) :=
  x.val.length = n ∧ Sized c ∧ s.val.length = 1024

def stage (d : BlockDomainF5) (w i : Nat) (x y : Encoding) :=
  x.1 = d ∧ y.1 = d ∧
  EqualOn (4096*w) (fun j => j%w < 16*i) x.2.1 y.2.1 ∧
  Sized x.2.2.1 ∧ Sized y.2.2.1 ∧ x.2.2.2.val.length = 1024 ∧ y.2.2.2.val.length = 1024 ∧
  (0 < i → x.2.2 = y.2.2)

theorem conclude (d : BlockDomainF5) (w : Nat) (top : Usize)
    (enough : w ≤ 16*top.val) (pos : 0 < top.val)
    (body : Range × Encoding → Result (ControlFlow (Range × Encoding) Encoding))
    (x y : Encoding) (init : stage d w 0 x y)
    (step : ∀ i : Usize, i.val < top.val → ∀ u v, stage d w i.val u v →
      ∃ a b, body (⟨i,top⟩,u) = .ok (.cont (⟨inc i,top⟩,a)) ∧
        body (⟨i,top⟩,v) = .ok (.cont (⟨inc i,top⟩,b)) ∧ stage d w (i.val+1) a b)
    (last : ∀ v, body (⟨top,top⟩,v) = .ok (.done v)) :
    ∃ a c s, loop body (⟨0#usize,top⟩,x) = .ok (d,a,c,s) ∧
      loop body (⟨0#usize,top⟩,y) = .ok (d,a,c,s) ∧ Fits (4096*w) a c s := by
  obtain ⟨⟨e,a,c,s⟩,⟨f,b,u,t⟩,l,r,de,df,h,hc,_,hs,_,same⟩ := both top (stage d w) id body _ _ init step last
  change e = d at de
  change f = d at df
  change EqualOn (4096*w) (fun j => j%w < 16*top.val) a b at h
  have tail : (c,s) = (u,t) := same pos
  have bytes : a = b := identical h (fun j hj => lt_of_lt_of_le (Nat.mod_lt j (by omega)) enough)
  cases tail; subst b; subst e; subst f
  exact ⟨_,_,_,l,r,h.left,hc,hs⟩

theorem encode1 (calls : reversals) (d : BlockDomainF5) (hd : Shape d)
    (job : Pack 8#usize) (x y : Bytes) (c b : Channels) (s t : V)
    (hx : Fits 524288 x c s) (hy : Fits 524288 y b t) :
    ∃ a u v, encode_c1_block_into_loop0 ⟨0#usize,8#usize⟩ d job x c s 1024#usize = .ok (d,a,u,v) ∧
      encode_c1_block_into_loop0 ⟨0#usize,8#usize⟩ d job y b t 1024#usize = .ok (d,a,u,v) ∧
      Fits 524288 a u v := by
  let body := fun (r,e,z,u,v) => encode_c1_block_into_loop0.body job 1024#usize r e z u v
  apply conclude d 128 8#usize (by decide) (by decide) body (d,x,c,s) (d,y,b,t)
    ⟨rfl,rfl,⟨hx.1,hy.1,by simp⟩,hx.2.1,hy.2.1,hx.2.2,hy.2.2,by simp⟩
  · rintro i hi ⟨e,p,j,m⟩ ⟨f,q,k,l⟩ ⟨de,df,h,hj,hk,hm,hl,_⟩
    change e = d at de
    change f = d at df
    subst e; subst f
    change i.val < 8 at hi
    obtain ⟨u,v,left,right,hu,hv⟩ := group1 calls d hd job i hi j k m l hj hk hm hl
    let off := Usize.wrapping_mul i 16#usize
    have eq : off.val = 16*i.val := by
      unfold off; rw [mul (by change i.val*16 ≤ 1024; omega),UScalar.ofNatCore_val_eq,Nat.mul_comm]
    change EqualOn 524288 (fun j => j%128 < 16*i.val) p q at h
    rw [← eq] at h
    obtain ⟨a,b',r1,r2,hb⟩ := scatter11 d hd u hu off (by omega) p q h
    unfold off at r1 r2
    refine ⟨(d,a,u,v),(d,b',u,v),?_,?_,rfl,rfl,⟨hb.left,hb.right,?_⟩,hu,hu,hv,hv,fun _ => rfl⟩
    · simp only [body,encode_c1_block_into_loop0.body,more i 8#usize hi,uncurry,lift,bind_ok,left,r1]
    · simp only [body,encode_c1_block_into_loop0.body,more i 8#usize hi,uncurry,lift,bind_ok,right,r2]
    intro z hz lt
    change z%128 < 16*(i.val+1) at lt
    apply hb.agree _ hz
    omega
  rintro ⟨e,z,u,v⟩
  simp only [body,encode_c1_block_into_loop0.body,ended,bind_ok,uncurry]

#print axioms encode1

theorem encode2 (calls : reversals) (d : BlockDomainF5) (hd : Shape d)
    (job : Pack 3#usize) (x y : Bytes) (c b : Channels) (s t : V)
    (hx : Fits 163840 x c s) (hy : Fits 163840 y b t) :
    ∃ a u v, encode_c2_block_into_loop0 ⟨0#usize,3#usize⟩ d job x c s 1024#usize = .ok (d,a,u,v) ∧
      encode_c2_block_into_loop0 ⟨0#usize,3#usize⟩ d job y b t 1024#usize = .ok (d,a,u,v) ∧
      Fits 163840 a u v := by
  let body := fun (r,e,z,u,v) => encode_c2_block_into_loop0.body job 1024#usize r e z u v
  apply conclude d 40 3#usize (by decide) (by decide) body (d,x,c,s) (d,y,b,t)
    ⟨rfl,rfl,⟨hx.1,hy.1,by simp⟩,hx.2.1,hy.2.1,hx.2.2,hy.2.2,by simp⟩
  · rintro i hi ⟨e,p,j,m⟩ ⟨f,q,k,l⟩ ⟨de,df,h,hj,hk,hm,hl,_⟩
    change e = d at de
    change f = d at df
    subst e; subst f
    change i.val < 3 at hi
    obtain ⟨u,v,left,right,hu,hv⟩ := group2 calls d hd job i hi j k m l hj hk hm hl
    let off := Usize.wrapping_mul i 16#usize
    have eq : off.val = 16*i.val := by
      unfold off; rw [mul (by change i.val*16 ≤ 1024; omega),UScalar.ofNatCore_val_eq,Nat.mul_comm]
    change EqualOn 163840 (fun j => j%40 < 16*i.val) p q at h
    rw [← eq] at h
    by_cases small : i < 2#usize
    · have bound : i.val < 2 := small
      obtain ⟨a,b',r1,r2,hb⟩ := scatter21 d hd u hu off (by omega) p q h
      unfold off at r1 r2
      refine ⟨(d,a,u,v),(d,b',u,v),?_,?_,rfl,rfl,⟨hb.left,hb.right,?_⟩,hu,hu,hv,hv,fun _ => rfl⟩
      · simp only [body,encode_c2_block_into_loop0.body,more i 3#usize hi,uncurry,lift,bind_ok,left,small,ite_true,r1]
      · simp only [body,encode_c2_block_into_loop0.body,more i 3#usize hi,uncurry,lift,bind_ok,right,small,ite_true,r2]
      intro z hz lt
      change z%40 < 16*(i.val+1) at lt
      apply hb.agree _ hz
      omega
    · have bound : ¬ i.val < 2 := small
      obtain ⟨a,b',r1,r2,hb⟩ := scatter22 d hd u hu off (by omega) p q h
      unfold off at r1 r2
      refine ⟨(d,a,u,v),(d,b',u,v),?_,?_,rfl,rfl,⟨hb.left,hb.right,?_⟩,hu,hu,hv,hv,fun _ => rfl⟩
      · simp only [body,encode_c2_block_into_loop0.body,more i 3#usize hi,uncurry,lift,bind_ok,left,small,ite_false,r1]
      · simp only [body,encode_c2_block_into_loop0.body,more i 3#usize hi,uncurry,lift,bind_ok,right,small,ite_false,r2]
      intro z hz lt
      change z%40 < 16*(i.val+1) at lt
      apply hb.agree _ hz
      have le := Nat.mod_lt z (by decide : 0 < 40)
      omega
  rintro ⟨e,z,u,v⟩
  simp only [body,encode_c2_block_into_loop0.body,ended,bind_ok,uncurry]

#print axioms encode2
end V2.ClientProof.Buffer
