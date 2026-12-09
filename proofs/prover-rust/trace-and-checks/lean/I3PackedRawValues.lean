import I3PackedRawShape
import I3PackedMappedTable
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem packed_raw_values
    (input : Array aspis_core.field.QM31 4#usize) (out : Array U64 4#usize)
    (ci : ∀ q ∈ input.val, CanonQM31 q)
    (success : aspis_statement.state_only_poseidon.external_local_packed_raw input=ok out) :
    ∃ limbs : Array (Array U32 4#usize) 4#usize, ∃ table : Array (Array U64 4#usize) 4#usize,
      (∀ i : Fin 4,
        (limbs[i.val]!)[0]! = input[i.val]!.c0.a ∧
        (limbs[i.val]!)[1]! = input[i.val]!.c0.b ∧
        (limbs[i.val]!)[2]! = input[i.val]!.c1.a ∧
        (limbs[i.val]!)[3]! = input[i.val]!.c1.b) ∧
      core.array.from_fn 4#usize aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644 limbs=ok table ∧
      (∀ r l : Fin 4, (table[r.val]!)[l.val]!.val<15032385529) ∧
      ∀ l : Fin 4, out[l.val]!.val=packedRawNat (fun r k => (table[r]!)[k]!.val) 15032385529 l.val := by
  obtain ⟨limbs,table,hmade,htable,eshape⟩ := packed_raw_shape input out success
  have hb := packed_mapped_table_bound input limbs table ci hmade htable
  refine ⟨limbs,table,hmade,htable,hb,?_⟩
  rw [eshape]
  intro l
  fin_cases l
  · change (packedRawWord0 (fun r l => (table[r]!)[l]!) 15032385529#u64).val=_
    simpa only [show (15032385529#u64).val=15032385529 from rfl] using
      packedRawWord0_value (fun r l => (table[r]!)[l]!) 15032385529#u64 (by decide) hb
  · change (packedRawWord1 (fun r l => (table[r]!)[l]!) 15032385529#u64).val=_
    simpa only [show (15032385529#u64).val=15032385529 from rfl] using
      packedRawWord1_value (fun r l => (table[r]!)[l]!) 15032385529#u64 (by decide) hb
  · change (packedRawWord2 (fun r l => (table[r]!)[l]!) 15032385529#u64).val=_
    simpa only [show (15032385529#u64).val=15032385529 from rfl] using
      packedRawWord2_value (fun r l => (table[r]!)[l]!) 15032385529#u64 (by decide) hb
  · change (packedRawWord3 (fun r l => (table[r]!)[l]!) 15032385529#u64).val=_
    simpa only [show (15032385529#u64).val=15032385529 from rfl] using
      packedRawWord3_value (fun r l => (table[r]!)[l]!) 15032385529#u64 (by decide) hb

#print axioms packed_raw_values
end I3
