import WorkerBoundary
noncomputable section
namespace V2.ClientProof.Domain
open Aeneas Aeneas.Std AspisV2Client f5w24_prover aspis_core.field
open V2.ClientProof.Interval (inc number more ended returned)
open V2.ClientProof.Matrix (Range)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

abbrev Vec := alloc.vec.Vec
abbrev Table := Array (Vec U32) 8#usize
abbrev XY := aspis_core.r0.domain.Point U32

def Agree {α : Type} (n : Nat) (a b : Vec α) :=
  ∀ j < n, a.val[j]? = b.val[j]?

structure Pair {α : Type} (size n : Nat) (a b : Vec α) : Prop where
  left : a.val.length = size
  right : b.val.length = size
  same : Agree n a b

theorem complete {α : Type} {n : Nat} {a b : Vec α} (p : Pair n n a b) : a = b := by
  apply (alloc.vec.Vec.eq_iff _ _).mpr
  apply List.ext_getElem?
  intro i
  by_cases lt : i < n
  · exact p.same _ lt
  rw [List.getElem?_eq_none (by rw [p.left]; omega),List.getElem?_eq_none (by rw [p.right]; omega)]

theorem write {α : Type} {n : Nat} {a b : Vec α} (i : Usize)
    (h : Pair n i.val a b) (lt : i.val < n) (x : α) :
    ∃ v w, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) a i = .ok (v,a.set i) ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) b i = .ok (w,b.set i) ∧
      Pair n (i.val+1) (a.set i x) (b.set i x) := by
  have l : i.val < a.val.length := h.left.symm ▸ lt
  have r : i.val < b.val.length := h.right.symm ▸ lt
  refine ⟨a.val[i.val],b.val[i.val],?_,?_,?_,?_,?_⟩
  · simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,List.getElem?_eq_getElem l]
  · simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,List.getElem?_eq_getElem r]
  · simp [alloc.vec.Vec.set_val_eq,h.left]
  · simp [alloc.vec.Vec.set_val_eq,h.right]
  intro j hj
  by_cases e : i.val = j
  · subst j; simp [alloc.vec.Vec.set_val_eq,l,r]
  simp [alloc.vec.Vec.set_val_eq,e,h.same j (by omega)]

theorem read {α : Type} {n : Nat} {a b : Vec α} (i : Usize)
    (h : Pair n n a b) (lt : i.val < n) :
    ∃ v, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) a i = .ok v ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) b i = .ok v := by
  cases complete h
  have l : i.val < a.val.length := by rw [h.left]; exact lt
  exact ⟨a.val[i.val],by simp [alloc.vec.Vec.index_usize,List.getElem?_eq_getElem l],
    by simp [alloc.vec.Vec.index_usize,List.getElem?_eq_getElem l]⟩

theorem both {S T : Type} (top : Usize) (inv : Nat → S → S → Prop) (finish : S → T)
    (body : Range × S → Result (ControlFlow (Range × S) T))
    (a b : S) (initial : inv 0 a b)
    (step : ∀ i : Usize, i.val < top.val → ∀ u v, inv i.val u v →
      ∃ x y, body (⟨i,top⟩,u) = .ok (.cont (⟨inc i,top⟩,x)) ∧
        body (⟨i,top⟩,v) = .ok (.cont (⟨inc i,top⟩,y)) ∧ inv (i.val+1) x y)
    (last : ∀ v, body (⟨top,top⟩,v) = .ok (.done (finish v))) :
    ∃ x y, loop body (⟨0#usize,top⟩,a) = .ok (finish x) ∧
      loop body (⟨0#usize,top⟩,b) = .ok (finish y) ∧ inv top.val x y := by
  suffices ∀ n : Nat, ∀ i : Usize, i.val+n = top.val → ∀ u v, inv i.val u v →
      ∃ x y, loop body (⟨i,top⟩,u) = .ok (finish x) ∧
        loop body (⟨i,top⟩,v) = .ok (finish y) ∧ inv top.val x y from
    this top.val 0#usize (Nat.zero_add _) a b initial
  intro n
  induction n with
  | zero =>
    intro i h u v e
    have eq := UScalar.val_eq_imp i top (by omega)
    subst i
    refine ⟨u,v,?_,?_,e⟩ <;> rw [loop.eq_1,last,bind_ok]
  | succ n ih =>
    intro i h u v e
    have lt : i.val < top.val := by omega
    obtain ⟨x,y,p,q,r⟩ := step i lt u v e
    have next := number i top lt
    rw [← next] at r
    obtain ⟨_,_,z,w,k⟩ := ih (inc i) (by omega) x y r
    refine ⟨_,_,?_,?_,k⟩
    · rw [loop.eq_1,p,bind_ok]; exact z
    rw [loop.eq_1,q,bind_ok]; exact w

theorem even (i : Usize) :
    (i &&& 1#usize = 0#usize ↔ i.val%2 = 0) ∧
      (Usize.wrapping_shr i 1#u32).val = i.val/2 := by
  constructor
  · have h : (i &&& 1#usize).val = i.val%2 := by simp
    exact ⟨fun e => h.symm.trans (congrArg UScalar.val e),
      fun e => UScalar.val_eq_imp _ _ (h.trans e)⟩
  change (i.bv >>> (1 % UScalarTy.Usize.numBits)).toNat = _
  have e : 1 % UScalarTy.Usize.numBits = 1 := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  rw [BitVec.toNat_ushiftRight,e,Nat.shiftRight_eq_div_pow]
  rfl

#print axioms both
end V2.ClientProof.Domain
