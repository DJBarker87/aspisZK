import Climb
import WritePath
noncomputable section
namespace V2.ClientProof.Path
open Aeneas Aeneas.Std Result AspisV2Client aspis_statement.poseidon24
open f5w24_prover.client_wallet
open V2.ClientProof.Interval (number inc more ended)
open Funds5P.InitState (array_index_usize_eq)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev Group (n : Usize) := Array Words n
variable {n m : Usize}
theorem atIndex (x : Group n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize x i = .ok (get x.val i.val) := by
  have lt : i.val < x.val.length := by rw [x.property]; exact h
  simp [get,Array.index_usize,List.getElem?_eq_getElem lt]

def children (x : Group n) (i : Usize) : Result Words := do
  let j := Usize.wrapping_mul 2#usize i
  let l ← Array.index_usize x j
  let r ← Array.index_usize x (Usize.wrapping_add j 1#usize)
  merkle_node_compress_24 l r

theorem child (x : Group n) (i : Usize) (h : 2*i.val+1 < n.val) :
    children x i = .ok (combine x.val i.val) := by
  have sz := n.hSize
  have e : (Usize.wrapping_mul 2#usize i).val = 2*i.val := by
    rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have a : (Usize.wrapping_add (Usize.wrapping_mul 2#usize i) 1#usize).val = 2*i.val+1 := by
    rw [Usize.wrapping_add_val_eq,e,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have l := atIndex x (Usize.wrapping_mul 2#usize i) (by omega)
  have r := atIndex x (Usize.wrapping_add (Usize.wrapping_mul 2#usize i) 1#usize) (by omega)
  rw [e] at l
  rw [a] at r
  simp only [children,l,r,bind_ok]
  exact (node _ _).choose_spec.1

theorem reduced (x : Group n) (twice : n.val = 2*m.val)
    (fn : core.ops.function.FnMut (Group n) Usize Words)
    (eq : ∀ i, fn.call_mut x i = (do let y ← children x i; ok (y,x))) :
    ∃ y, core.array.from_fn m fn x = .ok y ∧ y.val = level x.val := by
  obtain ⟨y,hy,ey⟩ := Matrix.fromSpec (core.array.from_fn.spec m fn x
    (fun _ a => a = x) (fun i y => y = combine x.val i) rfl (by
      rintro i _ lt rfl
      rw [eq,child _ _ (by omega),bind_ok]
      exact (WP.spec_ok _).mpr ⟨rfl,rfl⟩))
  refine ⟨y,hy,?_⟩
  apply List.ext_getElem
  · rw [level,List.length_map,List.length_range,x.property,y.property]; omega
  intro i hi _
  simp only [level,List.getElem_map,List.getElem_range]
  exact ey i hi

open pair_forest_global_root_24
theorem globalRoot (x : Forest.Roots) :
    pair_forest_global_root_24 x = .ok (combine (level (level x.val)) 0) := by
  obtain ⟨u,hu,eu⟩ := reduced x (m := 4#usize) (by decide)
    closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110 (by
      intro i
      simp only [
        closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110.call_mut,children,lift,bind_ok,
        Aeneas.Std.bind_assoc])
  obtain ⟨v,hv,ev⟩ := reduced u (m := 2#usize) (by decide)
    closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110 (by
      intro i
      simp only [
        closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110.call_mut,children,lift,bind_ok,
        Aeneas.Std.bind_assoc])
  rw [pair_forest_global_root_24,hu,bind_ok,hv,bind_ok,
    atIndex _ _ (by decide),bind_ok,atIndex _ _ (by decide),bind_ok,ev,eu]
  exact (node _ _).choose_spec.1
#print axioms globalRoot
end V2.ClientProof.Path
