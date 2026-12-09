import I3PackedMatrixTable
import I3PackedWordBounds
import I3PoseidonMatrixField
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem canonical_limbWord (q : aspis_core.field.QM31) (cq : CanonQM31 q) (l : Fin 4) : CanonM31 (limbWord q l.val) := by
  fin_cases l
  · exact cq.1.1
  · exact cq.1.2
  · exact cq.2.1
  · exact cq.2.2

theorem packed_mapped_table_bound
    (input : Array aspis_core.field.QM31 4#usize) (limbs : Array (Array U32 4#usize) 4#usize)
    (table : Array (Array U64 4#usize) 4#usize) (ci : ∀ q ∈ input.val, CanonQM31 q)
    (mapped : ∀ i : Fin 4,
      (limbs[i.val]!)[0]! = input[i.val]!.c0.a ∧
      (limbs[i.val]!)[1]! = input[i.val]!.c0.b ∧
      (limbs[i.val]!)[2]! = input[i.val]!.c1.a ∧
      (limbs[i.val]!)[3]! = input[i.val]!.c1.b)
    (made : core.array.from_fn 4#usize
      aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644 limbs=ok table) :
    ∀ r l : Fin 4, (table[r.val]!)[l.val]!.val<7*2147483647 := by
  have et := packed_local_matrix_table_readback limbs table made
  have hml : ∀ i l : Fin 4, (limbs[i.val]!)[l.val]! = limbWord input[i.val]! l.val := by
    intro i l; rcases mapped i with ⟨h0, h1, h2, h3⟩; fin_cases l <;> assumption
  intro r l
  have m0 := hml 0 l
  have m1 := hml 1 l
  have m2 := hml 2 l
  have m3 := hml 3 l
  change (limbs[0]!)[l.val]! =limbWord input[0]! l.val at m0
  change (limbs[1]!)[l.val]! =limbWord input[1]! l.val at m1
  change (limbs[2]!)[l.val]! =limbWord input[2]! l.val at m2
  change (limbs[3]!)[l.val]! =limbWord input[3]! l.val at m3
  rw [et r l,m0,m1,m2,m3]
  apply externalMatrixRowNat_canonical_bound
  · exact canonical_limbWord input[0]! (by simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonQM31 input.val ci 0 (by simp [Array.property])) l
  · exact canonical_limbWord input[1]! (by simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonQM31 input.val ci 1 (by simp [Array.property])) l
  · exact canonical_limbWord input[2]! (by simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonQM31 input.val ci 2 (by simp [Array.property])) l
  · exact canonical_limbWord input[3]! (by simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonQM31 input.val ci 3 (by simp [Array.property])) l

#print axioms canonical_limbWord
#print axioms packed_mapped_table_bound
end I3
