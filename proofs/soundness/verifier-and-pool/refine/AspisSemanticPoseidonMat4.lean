import AspisSemanticPoseidonCoordinates
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Literal matrix rows; all terms remain symbolic. -/
def stateMat4Nat (a b c d : Nat) (o : Fin 4) : Nat :=
  ![2*a+3*b+c+d, a+2*b+3*c+d, a+b+2*c+3*d, 3*a+b+c+2*d] o

/-- Each multiplication and ordered addition prefix in the emitted matrix
rows is below u64 size, even for noncanonical u32 source limbs. -/
theorem state_mat4_prefix_bounds (a b c d : U32) :
    (∀ x ∈ [2*a.val,3*a.val,2*b.val,3*b.val,2*c.val,3*c.val,2*d.val,3*d.val,
      2*a.val+3*b.val,2*a.val+3*b.val+c.val,2*a.val+3*b.val+c.val+d.val,
      a.val+2*b.val,a.val+2*b.val+3*c.val,a.val+2*b.val+3*c.val+d.val,
      a.val+b.val,a.val+b.val+2*c.val,a.val+b.val+2*c.val+3*d.val,
      3*a.val+b.val,3*a.val+b.val+c.val,3*a.val+b.val+c.val+2*d.val], x < 2^64) ∧
    (∀ j, stateMat4Nat a.val b.val c.val d.val j < 2^62) := by
  have ha := U32.le_max a
  have hb := U32.le_max b
  have hc := U32.le_max c
  have hd := U32.le_max d
  change a.val ≤ 4294967295 at ha
  change b.val ≤ 4294967295 at hb
  change c.val ≤ 4294967295 at hc
  change d.val ≤ 4294967295 at hd
  constructor
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst x <;> omega
  · intro j; fin_cases j <;> simp [stateMat4Nat] <;> omega

/-- The scalar matrix equals the existing ordered model mat4. -/
theorem state_mat4_model (a b c d : Nat) (o : Fin 4) :
    (stateMat4Nat a b c d o : M31Exact) =
      R0P.poseidonMat4 ![(a:M31Exact),(b:M31Exact),(c:M31Exact),(d:M31Exact)] o := by
  fin_cases o <;> simp [stateMat4Nat,R0P.poseidonMat4] <;> ring

/-- Actual raw-cell closure of the pinned lazy external matrix. -/
theorem state_external_mat4_closure (input : Array (Array U32 4#usize) 4#usize)
    (output limb : Usize) (ho : output.val < 4) (hl : limb.val < 4) :
    ∃ raw, external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
        (input,output) limb = .ok (raw,(input,output)) ∧
      raw.val = stateMat4Nat
        (arrayAt (arrayAt input ⟨0,by scalar_tac⟩) ⟨limb.val,by scalar_tac⟩).val
        (arrayAt (arrayAt input ⟨1,by scalar_tac⟩) ⟨limb.val,by scalar_tac⟩).val
        (arrayAt (arrayAt input ⟨2,by scalar_tac⟩) ⟨limb.val,by scalar_tac⟩).val
        (arrayAt (arrayAt input ⟨3,by scalar_tac⟩) ⟨limb.val,by scalar_tac⟩).val
        ⟨output.val,ho⟩ ∧ raw.val < 2^62 := by
  let j : Fin (4#usize).val := ⟨limb.val,by scalar_tac⟩
  let a := arrayAt (arrayAt input ⟨0,by scalar_tac⟩) j
  let b := arrayAt (arrayAt input ⟨1,by scalar_tac⟩) j
  let c := arrayAt (arrayAt input ⟨2,by scalar_tac⟩) j
  let d := arrayAt (arrayAt input ⟨3,by scalar_tac⟩) j
  have ha := U32.le_max a
  have hb := U32.le_max b
  have hc := U32.le_max c
  have hd := U32.le_max d
  change a.val ≤ 4294967295 at ha
  change b.val ≤ 4294967295 at hb
  change c.val ≤ 4294967295 at hc
  change d.val ≤ 4294967295 at hd
  simp only [external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,
    uncurry,array_index_at input 0#usize (by decide),array_index_at input 1#usize (by decide),
    array_index_at input 2#usize (by decide),array_index_at input 3#usize (by decide),
    show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
    show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,
    array_index_at (arrayAt input ⟨0,by scalar_tac⟩) limb (by scalar_tac),array_index_at (arrayAt input ⟨1,by scalar_tac⟩) limb (by scalar_tac),array_index_at (arrayAt input ⟨2,by scalar_tac⟩) limb (by scalar_tac),array_index_at (arrayAt input ⟨3,by scalar_tac⟩) limb (by scalar_tac),lift,bind_ok]
  change ∃ raw : U64, (match output.val with
    | 0 => Result.ok (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
        (U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from a))
        (U64.wrapping_mul 3#u64 (core.convert.num.FromU64U32.from b)))
        (core.convert.num.FromU64U32.from c)) (core.convert.num.FromU64U32.from d),(input,output))
    | 1 => Result.ok (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
        (core.convert.num.FromU64U32.from a) (U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from b)))
        (U64.wrapping_mul 3#u64 (core.convert.num.FromU64U32.from c)))
        (core.convert.num.FromU64U32.from d),(input,output))
    | 2 => Result.ok (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
        (core.convert.num.FromU64U32.from a) (core.convert.num.FromU64U32.from b))
        (U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from c)))
        (U64.wrapping_mul 3#u64 (core.convert.num.FromU64U32.from d)),(input,output))
    | 3 => Result.ok (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
        (U64.wrapping_mul 3#u64 (core.convert.num.FromU64U32.from a))
        (core.convert.num.FromU64U32.from b)) (core.convert.num.FromU64U32.from c))
        (U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from d)),(input,output))
    | _ => Result.fail .panic) = .ok (raw,(input,output)) ∧
    raw.val = stateMat4Nat a.val b.val c.val d.val ⟨output.val,ho⟩ ∧ raw.val < 2^62
  generalize hk : output.val = k at *
  interval_cases k <;> simp only [hk] <;> refine ⟨_,rfl,?_,?_⟩ <;>
    simp only [U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,UScalar.size_def,
      core.convert.num.FromU64U32.from_val_eq,
      show (2#u64).val=2 from by decide,show (3#u64).val=3 from by decide,
      show UScalarTy.U64.numBits=64 from rfl,Nat.reducePow] <;>
    (try simp [stateMat4Nat]) <;>
    first | omega | exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- Outside the four output rows, bounded limb reads precede an exact panic. -/
theorem state_external_mat4_output_outside (input : Array (Array U32 4#usize) 4#usize)
    (output limb : Usize) (ho : 4 ≤ output.val) (hl : limb.val < 4) :
    external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (input,output) limb = Result.fail .panic := by
  simp only [external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,
    uncurry,array_index_at input 0#usize (by decide),array_index_at input 1#usize (by decide),
    array_index_at input 2#usize (by decide),array_index_at input 3#usize (by decide),
    show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
    show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,
    array_index_at (arrayAt input ⟨0,by scalar_tac⟩) limb (by scalar_tac),
    array_index_at (arrayAt input ⟨1,by scalar_tac⟩) limb (by scalar_tac),
    array_index_at (arrayAt input ⟨2,by scalar_tac⟩) limb (by scalar_tac),
    array_index_at (arrayAt input ⟨3,by scalar_tac⟩) limb (by scalar_tac),lift,bind_ok]
  split <;> first | omega | rfl

/-- Outside the four limbs, the first limb read aborts before row dispatch. -/
theorem state_external_mat4_limb_outside (input : Array (Array U32 4#usize) 4#usize)
    (output limb : Usize) (hl : 4 ≤ limb.val) :
    external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (input,output) limb = Result.fail .arrayOutOfBounds := by
  have hlen : (arrayAt input ⟨0,by scalar_tac⟩).val.length = 4 := by
    have := (arrayAt input ⟨0,by scalar_tac⟩).property; scalar_tac
  simp only [external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,
    uncurry,array_index_at input 0#usize (by decide),
    show (0#usize).val=0 from by scalar_tac,bind_ok]
  simp only [Array.index_usize,Array.getElem?_Usize_eq,List.getElem?_eq_none (by omega :
      (arrayAt input ⟨0,by scalar_tac⟩).val.length ≤ limb.val),bind_fail]

#print axioms state_external_mat4_output_outside
#print axioms state_external_mat4_limb_outside
#print axioms state_mat4_prefix_bounds
#print axioms state_mat4_model
#print axioms state_external_mat4_closure
end AspisRefine.Semantic
