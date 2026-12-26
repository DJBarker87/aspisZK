import DomainArithmetic
noncomputable section
namespace V2.ClientProof.Domain
open Aeneas Aeneas.Std AspisV2Client f5w24_prover aspis_core.field
open V2.ClientProof.Interval (inc number more ended returned)
open V2.ClientProof.Matrix (Range)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def width (j : Nat) := 1024 / 2^(j+1)

def Layers (n k : Nat) (a b : Table) :=
  ∀ j : Nat, ∀ hj : j < 8, Pair (width j)
    (if j < n then width j else if j = n then k else 0)
    (a.val[j]'(by rw [a.property]; exact hj)) (b.val[j]'(by rw [b.property]; exact hj))

theorem layer {a b : Table} {n k : Nat} (h : Layers n k a b)
    (i : Usize) (e : i.val = n) (lt : n < 8) :
    ∃ x y, Array.index_mut_usize a i = .ok (x,a.set i) ∧
      Array.index_mut_usize b i = .ok (y,b.set i) ∧ Pair (width n) k x y := by
  have ha : i.val < a.val.length := by rw [a.property]; exact e.symm ▸ lt
  have hb : i.val < b.val.length := by rw [b.property]; exact e.symm ▸ lt
  refine ⟨a.val[i.val],b.val[i.val],?_,?_,?_⟩
  · simp only [Array.index_mut_usize,Funds5P.InitState.array_index_usize_eq _ _ _
      (List.getElem?_eq_getElem ha),bind_tc_ok]
  · simp only [Array.index_mut_usize,Funds5P.InitState.array_index_usize_eq _ _ _
      (List.getElem?_eq_getElem hb),bind_tc_ok]
  subst n
  simpa only [lt_self_iff_false,ite_false,ite_true] using h _ lt

theorem replace {a b : Table} {n k : Nat} (h : Layers n k a b)
    (i : Usize) (e : i.val = n) {x y : Vec U32} {m : Nat} (p : Pair (width n) m x y) :
    Layers n m (a.set i x) (b.set i y) := by
  intro j hj
  by_cases eq : i.val = j
  · subst j; subst n
    simp only [Array.set_val_eq,List.getElem_set_self,lt_self_iff_false,ite_true,ite_false]
    exact p
  have ne : j ≠ n := by omega
  simpa only [Array.set_val_eq,List.getElem_set_ne eq,ne,ite_false] using h j hj

theorem advance {n : Nat} {a b : Table} (h : Layers n (width n) a b) :
    Layers (n+1) 0 a b := by
  intro j hj
  have p := h j hj
  split_ifs at p ⊢ <;> first | exact p | (subst j; exact p) | omega

theorem finished {a b : Table} (h : Layers 8 0 a b) : a = b := by
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem (by rw [a.property,b.property])
  intro i hi _
  have lt : i < 8 := by rw [a.property] at hi; exact hi
  have p := h _ lt
  rw [ite_eq_left lt] at p
  exact complete p

theorem sharedWrite {x y : Vec U32} (p : Pair 1024 1024 x y)
    (j : Usize) (lt : j.val < 1024) (v : U32) :
    ∃ a b, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) x j = .ok (a,x.set j) ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) y j = .ok (b,y.set j) ∧
      Pair 1024 1024 (x.set j v) (y.set j v) := by
  cases complete p
  have len : j.val < x.val.length := by rw [p.left]; exact lt
  have ok : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) x j =
      .ok (x.val[j.val],x.set j) := by
    simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,List.getElem?_eq_getElem len]
  have size : (x.set j v).val.length = 1024 := by simp [alloc.vec.Vec.set_val_eq,p.left]
  exact ⟨_,_,ok,ok,size,size,fun _ _ => rfl⟩

def stage (size n : Nat) (a b : Vec U32 × Vec U32) :=
  Pair 1024 1024 a.1 b.1 ∧ Pair size ((n+1)/2) a.2 b.2

theorem compress (x y a b : Vec U32) (top : Usize)
    (cap : top.val ≤ 512) (evenSize : top.val%2 = 0)
    (h : Pair 1024 1024 x y) (p : Pair (top.val/2) 0 a b) :
    ∃ u v w z,
      BlockDomainF5.fill_block_loop1_loop0 ⟨0#usize,top⟩ x a = .ok (u,v) ∧
      BlockDomainF5.fill_block_loop1_loop0 ⟨0#usize,top⟩ y b = .ok (w,z) ∧
      Pair 1024 1024 u w ∧ Pair (top.val/2) (top.val/2) v z := by
  unfold BlockDomainF5.fill_block_loop1_loop0
  suffices ∃ u v, loop (fun (r,c,d) => BlockDomainF5.fill_block_loop1_loop0.body r c d)
      (⟨0#usize,top⟩,(x,a)) = .ok u ∧
      loop (fun (r,c,d) => BlockDomainF5.fill_block_loop1_loop0.body r c d)
      (⟨0#usize,top⟩,(y,b)) = .ok v ∧ stage (top.val/2) top.val u v by
    obtain ⟨⟨u,v⟩,⟨w,z⟩,hu,hw,j,k⟩ := this
    rw [show (top.val+1)/2 = top.val/2 by omega] at k
    exact ⟨u,v,w,z,hu,hw,j,k⟩
  apply both top (stage (top.val/2)) id _ _ _ ⟨h,p⟩
  · rintro j hj ⟨r,s⟩ ⟨t,u⟩ ⟨hr,hs⟩
    change Pair 1024 1024 r t at hr
    change Pair _ _ s u at hs
    have dbl : (Usize.wrapping_mul 2#usize j).val = 2*j.val := by
      have big := UScalar.hSize 1024#usize
      rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt
        (by change 1024 < _ at big; omega)]
    obtain ⟨val,l,r'⟩ := read _ hr (by rw [dbl]; omega)
    obtain ⟨_,_,v,m,d,e⟩ := square val
    obtain ⟨_,_,l1,r1,ok⟩ := sharedWrite hr j (by omega) v
    obtain ⟨bit,half⟩ := even j
    by_cases small : j &&& 1#usize = 0#usize
    · have z := bit.mp small
      rw [show (j.val+1)/2 = (Usize.wrapping_shr j 1#u32).val by omega] at hs
      obtain ⟨_,_,l2,r2,out⟩ := write _ hs (by omega) v
      rw [show (Usize.wrapping_shr j 1#u32).val+1 = (j.val+1+1)/2 by omega] at out
      refine ⟨(r.set j v,s.set (Usize.wrapping_shr j 1#u32) v),(t.set j v,u.set (Usize.wrapping_shr j 1#u32) v),?_,?_,ok,out⟩ <;>
        simp only [BlockDomainF5.fill_block_loop1_loop0.body,more j top hj,bind_ok,lift,uncurry,
          small,ite_true,l,r',m,d,e,l1,r1,l2,r2]
    have nz := mt bit.mpr small
    rw [show (j.val+1)/2 = (j.val+1+1)/2 by omega] at hs
    refine ⟨(r.set j v,s),(t.set j v,u),?_,?_,ok,hs⟩ <;>
      simp only [BlockDomainF5.fill_block_loop1_loop0.body,more j top hj,bind_ok,lift,uncurry,
        small,ite_false,l,r',m,d,e,l1,r1]
  intro v
  simp only [BlockDomainF5.fill_block_loop1_loop0.body,ended,uncurry,bind_ok,id]

#print axioms compress
end V2.ClientProof.Domain
