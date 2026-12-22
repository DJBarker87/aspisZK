import ClientLeaves
noncomputable section
namespace V2.ClientProof.Path
open Aeneas Aeneas.Std Result AspisV2Client aspis_statement.poseidon24
open f5w24_prover.client_wallet
open V2.ClientProof.Interval (number inc more ended)
open Funds5P.InitState (array_index_usize_eq)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem read (xs : Nodes) (i : Usize) (lt : i.val < xs.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Words) xs i =
      .ok (get xs.val i.val) := by
  simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,get,List.getElem?_eq_getElem lt]

theorem parents (xs : Nodes) (stop : Usize) (size : xs.val.length ≤ 1048576)
    (half : stop.val = xs.val.length / 2) :
    ∃ ys, root_and_path_24_loop1_loop0 ⟨0#usize,stop⟩ xs (alloc.vec.Vec.new Words) =
      .ok ys ∧ ys.val = level xs.val := by
  let inv := fun n (p : core.ops.range.Range Usize × Nodes) =>
    p.1.«end» = stop ∧ p.1.start.val+n = stop.val ∧
    p.2.val = (List.range p.1.start.val).map (combine xs.val)
  unfold root_and_path_24_loop1_loop0
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ stop.val _ ?_
  · rintro n ⟨⟨i,e⟩,acc⟩ ⟨he,h,hx⟩
    dsimp only at he
    subst e
    dsimp only at h hx
    have lt : i.val < stop.val := by omega
    have sz : 1048576 < UScalar.size .Usize := UScalar.hSize 1048576#usize
    have m : (Usize.wrapping_mul 2#usize i).val = 2*i.val := by
      rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
    have a : (Usize.wrapping_add (Usize.wrapping_mul 2#usize i) 1#usize).val = 2*i.val+1 := by
      rw [Usize.wrapping_add_val_eq,m,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
    have h0 := read xs (Usize.wrapping_mul 2#usize i) (by omega)
    have h1 := read xs (Usize.wrapping_add (Usize.wrapping_mul 2#usize i) 1#usize) (by omega)
    rw [m] at h0
    rw [a] at h1
    have comp : merkle_node_compress_24 (get xs.val (2*i.val)) (get xs.val (2*i.val+1)) =
        .ok (combine xs.val i.val) := (node _ _).choose_spec.1
    obtain ⟨ys,hy,ey⟩ := push acc (combine xs.val i.val) (by rw [hx,List.length_map,List.length_range]; omega)
    have next := number i stop lt
    refine ⟨(⟨inc i,stop⟩,ys),?_,rfl,by dsimp only; omega,?_⟩
    · simp only [root_and_path_24_loop1_loop0.body,more i stop lt,uncurry,bind_ok,lift,h0,h1,comp,hy]
    dsimp only
    rw [ey,hx,next,List.range_succ,List.map_append]; rfl
  · rintro ⟨⟨i,e⟩,ys⟩ ⟨he,h,hx⟩
    dsimp only at he
    subst e
    dsimp only at h hx
    have eq : i = stop := UScalar.val_eq_imp _ _ h
    subst i
    refine ⟨ys,?_,?_⟩
    · simp only [root_and_path_24_loop1_loop0.body,ended,uncurry,bind_ok]
    rw [hx,half,level]
  exact ⟨rfl,by simp,by simp [alloc.vec.Vec.new]⟩

def empty (i : Nat) := get PAIR_EMPTY_ROOTS_24.val i

theorem readEmpty (i : Usize) (lt : i.val < 21) :
    Array.index_usize PAIR_EMPTY_ROOTS_24 i = .ok (empty i.val) := by
  apply array_index_usize_eq
  have h : i.val < PAIR_EMPTY_ROOTS_24.val.length := by rw [PAIR_EMPTY_ROOTS_24.property]; exact lt
  rw [empty,get,List.getElem?_eq_getElem h]; rfl

def pad (xs : List Words) (i : Nat) :=
  if xs.length % 2 = 1 then xs ++ [empty i] else xs

theorem padded (xs : Nodes) (i : Usize) (lt : i.val < 20) (size : xs.val.length ≤ 1048576)
    (r : Usize) (hr : r.val = xs.val.length % 2) :
    ∃ ys, (if r = 1#usize then (do
        let x ← Array.index_usize PAIR_EMPTY_ROOTS_24 i
        alloc.vec.Vec.push xs x) else Result.ok xs) = .ok ys ∧
      ys.val = pad xs.val i.val ∧ ys.val.length ≤ 1048576 := by
  have eq : r = 1#usize ↔ xs.val.length % 2 = 1 :=
    ⟨fun h => hr.symm.trans (congrArg UScalar.val h),fun h => UScalar.val_eq_imp _ _ (hr.trans h)⟩
  by_cases odd : xs.val.length % 2 = 1
  · obtain ⟨ys,hy,ey⟩ := push xs (empty i.val) size
    rw [ite_eq_left (eq.mpr odd),readEmpty i (by omega),bind_ok,pad,ite_eq_left odd]
    exact ⟨ys,hy,ey,by rw [ey,List.length_append,List.length_singleton]; omega⟩
  rw [ite_eq_right (mt eq.mp odd),pad,ite_eq_right odd]
  exact ⟨xs,rfl,rfl,size⟩

#print axioms parents
#print axioms padded
end V2.ClientProof.Path
