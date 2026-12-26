import DomainLevels
noncomputable section
namespace V2.ClientProof.Domain
open Aeneas Aeneas.Std AspisV2Client f5w24_prover aspis_core.field
open V2.ClientProof.Interval (inc number more ended returned)
open V2.ClientProof.Matrix (Range)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

abbrev Work := Vec XY × Table × Vec U32
def progress (n : Nat) (x y : Work) :=
  Pair 1024 n x.1 y.1 ∧ Layers 0 ((n+1)/2) x.2.1 y.2.1 ∧ Pair 1024 n x.2.2 y.2.2

theorem points (a b : Work) (table : SharedLoPoints) (hi : CM31)
    (len : table.lo_pts.val.length = 1024) (h : progress 0 a b) :
    ∃ u v, BlockDomainF5.fill_block_loop0 ⟨0#usize,1024#usize⟩ a.1 a.2.1 a.2.2 table hi = .ok u ∧
      BlockDomainF5.fill_block_loop0 ⟨0#usize,1024#usize⟩ b.1 b.2.1 b.2.2 table hi = .ok v ∧
      progress 1024 u v := by
  unfold BlockDomainF5.fill_block_loop0
  apply both 1024#usize progress id _ a b h
  · rintro i hi' ⟨x,d,r⟩ ⟨y,e,s⟩ ⟨px,pe,pr⟩
    change i.val < 1024 at hi'
    change Layers 0 ((i.val+1)/2) d e at pe
    change Pair 1024 i.val x y at px
    change Pair 1024 i.val r s at pr
    obtain ⟨c,hc,_⟩ := read i (show Pair 1024 1024 table.lo_pts table.lo_pts from
      ⟨len,len,fun _ _ => rfl⟩) hi'
    obtain ⟨p,hp⟩ := cm31_mul_ok c hi
    obtain ⟨_,_,v,m,k,l⟩ := square p.a
    let pt : XY := ⟨p.a,p.b⟩
    obtain ⟨_,_,u1,v1,f⟩ := write i px hi' pt
    obtain ⟨_,_,u2,v2,g⟩ := write i pr hi' v
    obtain ⟨bit,half⟩ := even i
    by_cases small : i &&& 1#usize = 0#usize
    · have z := bit.mp small
      obtain ⟨w,t,aw,at',size⟩ := layer pe 0#usize rfl (by decide)
      change Pair 512 ((i.val+1)/2) w t at size
      let j := Usize.wrapping_shr i 1#u32
      rw [show (i.val+1)/2 = j.val by unfold j; omega] at size
      obtain ⟨_,_,u3,v3,out⟩ := write j size (by unfold j; omega) v
      rw [show j.val+1 = (i.val+1+1)/2 by unfold j; omega] at out
      refine ⟨(x.set i pt,d.set 0#usize (w.set j v),r.set i v),
        (y.set i pt,e.set 0#usize (t.set j v),s.set i v),?_,?_,f,replace pe 0#usize rfl out,g⟩ <;>
        simp only [BlockDomainF5.fill_block_loop0.body,more i 1024#usize hi',bind_ok,lift,uncurry,
          small,ite_true,hc,hp,m,k,l,u1,v1,u2,v2,aw,at',← show j = Usize.wrapping_shr i 1#u32 from rfl,u3,v3,pt]
    have nz := mt bit.mpr small
    rw [show (i.val+1)/2 = (i.val+1+1)/2 by omega] at pe
    refine ⟨(x.set i pt,d,r.set i v),(y.set i pt,e,s.set i v),?_,?_,f,pe,g⟩ <;>
      simp only [BlockDomainF5.fill_block_loop0.body,more i 1024#usize hi',bind_ok,lift,uncurry,
        small,ite_false,hc,hp,m,k,l,u1,v1,u2,v2,pt]
  intro v
  simp only [BlockDomainF5.fill_block_loop0.body,ended,uncurry,bind_ok,id]

abbrev Tower := Table × Vec U32 × Usize
def built (n : Nat) (a b : Tower) :=
  Layers (n+1) 0 a.1 b.1 ∧ Pair 1024 1024 a.2.1 b.2.1 ∧
    a.2.2 = b.2.2 ∧ a.2.2.val = 1024/2^n

theorem levels (a b : Table) (x y : Vec U32) (h : Layers 1 0 a b) (p : Pair 1024 1024 x y) :
    ∃ u v, BlockDomainF5.fill_block_loop1 ⟨0#usize,7#usize⟩ a x 1024#usize = .ok (u,v) ∧
      BlockDomainF5.fill_block_loop1 ⟨0#usize,7#usize⟩ b y 1024#usize = .ok (u,v) ∧
      Layers 8 0 u u ∧ Pair 1024 1024 v v := by
  let done := fun a : Tower => (a.1,a.2.1)
  let body := fun (r,a,v,n) => BlockDomainF5.fill_block_loop1.body r a v n
  suffices ∃ c d, loop body (⟨0#usize,7#usize⟩,(a,x,1024#usize)) = .ok (done c) ∧
      loop body (⟨0#usize,7#usize⟩,(b,y,1024#usize)) = .ok (done d) ∧ built 7 c d by
    obtain ⟨⟨a',x',_⟩,⟨b',y',_⟩,l,r,f,g,_⟩ := this
    change Layers 8 0 a' b' at f
    change Pair 1024 1024 x' y' at g
    cases finished f
    cases complete g
    exact ⟨a',x',l,r,f,g⟩
  apply both 7#usize built done body (a,x,1024#usize) (b,y,1024#usize) ⟨h,p,rfl,rfl⟩
  · rintro i hi ⟨t,u,n⟩ ⟨t',u',n'⟩ ⟨f,g,e,k⟩
    change i.val < 7 at hi
    change n = n' at e
    subst n'
    change n.val = 1024/2^i.val at k
    change Layers (i.val+1) 0 t t' at f
    change Pair 1024 1024 u u' at g
    let j := Usize.wrapping_add i 1#usize
    have ej : j.val = i.val+1 := Matrix.plus (by change i.val+1 ≤ 1024; omega)
    let next := Usize.wrapping_shr n 1#u32
    have en : next.val = 1024/2^(i.val+1) := by
      rw [show next.val = n.val/2 from (even n).2,k,Nat.div_div_eq_div_mul,pow_succ]
    have room : next.val ≤ 512 ∧ next.val%2 = 0 := by
      rw [en]; interval_cases i.val <;> decide
    obtain ⟨w,z,l,r,s⟩ := layer f j ej (by omega)
    have size : width (i.val+1) = next.val/2 := by
      rw [width,en,Nat.div_div_eq_div_mul,← pow_succ]
    rw [size] at s
    obtain ⟨v,d,v',d',q,q',p1,p2⟩ := compress _ _ _ _ next room.1 room.2 g s
    rw [← size] at p2
    refine ⟨(t.set j d,v,next),(t'.set j d',v',next),?_,?_,advance (replace f j ej p2),p1,rfl,en⟩
    all_goals simp only [body,BlockDomainF5.fill_block_loop1.body,more i 7#usize hi,
      bind_ok,lift,uncurry,← show j = Usize.wrapping_add i 1#usize from rfl,
      ← show next = Usize.wrapping_shr n 1#u32 from rfl,l,r,q,q']
  intro v
  simp only [body,BlockDomainF5.fill_block_loop1.body,ended,uncurry,bind_ok,done]

#print axioms points
#print axioms levels
end V2.ClientProof.Domain
