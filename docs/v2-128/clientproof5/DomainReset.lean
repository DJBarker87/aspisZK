import DomainFill
noncomputable section
namespace V2.ClientProof.Domain
open Aeneas Aeneas.Std AspisV2Client f5w24_prover aspis_core.field
open V2.ClientProof.Interval (inc number more ended returned)
open V2.ClientProof.Matrix (Range)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

structure Shape (d : BlockDomainF5) : Prop where
  len : d.len = 1024#usize
  xy : d.xy.val.length = 1024
  tmp : d.lvl_tmp.val.length = 1024
  rows : ∀ i : Nat, ∀ hi : i < 8,
    (d.lvl_even.val[i]'(by rw [d.lvl_even.property]; exact hi)).val.length = width i

def populate (d : BlockDomainF5) (t : SharedLoPoints) (pt : CM31) : Result BlockDomainF5 := do
  let (xy,l,tmp) ← BlockDomainF5.fill_block_loop0 ⟨0#usize,d.len⟩ d.xy d.lvl_even d.lvl_tmp t pt
  let (l',tmp') ← BlockDomainF5.fill_block_loop1 ⟨0#usize,7#usize⟩ l tmp d.len
  .ok ⟨d.len,xy,l',tmp'⟩

theorem overwrite (a b : BlockDomainF5) (t : SharedLoPoints) (pt : CM31)
    (ha : Shape a) (hb : Shape b) (len : t.lo_pts.val.length = 1024) :
    ∃ u, populate a t pt = .ok u ∧ populate b t pt = .ok u ∧ Shape u := by
  have initial : Layers 0 0 a.lvl_even b.lvl_even := by
    intro i hi
    simp only [Nat.not_lt_zero,ite_false,ite_self]
    exact ⟨ha.rows i hi,hb.rows i hi,fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  obtain ⟨⟨x,d,r⟩,⟨y,e,s⟩,left,right,xy,tab,tmp⟩ := points
    (a.xy,a.lvl_even,a.lvl_tmp) (b.xy,b.lvl_even,b.lvl_tmp) t pt len
    ⟨⟨ha.xy,hb.xy,by simp [Agree]⟩,initial,ha.tmp,hb.tmp,by simp [Agree]⟩
  change Pair 1024 1024 x y at xy
  change Layers 0 (width 0) d e at tab
  change Pair 1024 1024 r s at tmp
  cases complete xy
  obtain ⟨l,v,p,q,f,g⟩ := levels d e r s (advance tab) tmp
  dsimp only at left right
  refine ⟨⟨1024#usize,x,l,v⟩,?_,?_,rfl,xy.left,g.left,fun i hi => (f i hi).left⟩
  · simp only [populate,ha.len,left,p,bind_ok,uncurry]
  simp only [populate,hb.len,right,q,bind_ok,uncurry]

def high (n : U32) : Result CM31 :=
  CM31.pow ⟨2#u32,1268011823#u32⟩
    (U64.wrapping_mul 512#u64 (U64.wrapping_shr (UScalar.cast .U64 n) 11#u32))

theorem separate (a : BlockDomainF5) (t : SharedLoPoints) (start : Usize) :
    a.fill_block t start =
    Std.bind (AspisV2Client.core.num.U32.reverse_bits (UScalar.cast .U32 start))
      (fun n => Std.bind (high n) (populate a t)) := by
  simp only [BlockDomainF5.fill_block,lift,CM31.new,bind_ok]
  rfl

theorem reset (a b : BlockDomainF5) (t : SharedLoPoints) (start : Usize)
    (ha : Shape a) (hb : Shape b) (len : t.lo_pts.val.length = 1024) :
    a.fill_block t start = b.fill_block t start := by
  have eq : populate a t = populate b t := by
    funext pt
    obtain ⟨_,x,y,_⟩ := overwrite a b t pt ha hb len
    exact x.trans y.symm
  rw [separate,separate,eq]

theorem success (a : BlockDomainF5) (t : SharedLoPoints) (start : Usize)
    (ha : Shape a) (len : t.lo_pts.val.length = 1024) :
    (∃ u, a.fill_block t start = .ok u ∧ Shape u) ↔
    ∃ v, AspisV2Client.core.num.U32.reverse_bits (UScalar.cast .U32 start) = .ok v := by
  constructor
  · rintro ⟨u,h,_⟩
    exact Interval.fillCalls a u t start h
  rintro ⟨v,h⟩
  obtain ⟨pt,hp⟩ : ∃ pt, high v = .ok pt := cm31_pow_ok _ _
  obtain ⟨u,e,_,f⟩ := overwrite a a t pt ha ha len
  exact ⟨u,by rw [separate,h,bind_ok,hp,bind_ok,e],f⟩

#print axioms overwrite
#print axioms reset
#print axioms success
end V2.ClientProof.Domain
