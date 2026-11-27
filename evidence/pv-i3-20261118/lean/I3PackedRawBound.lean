import I3PackedRawValues
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem packed_raw_bounded (mapRow : StdArrayMapExtensionLimbs19)
    (input : Array aspis_core.field.QM31 4#usize) (raw : Array U64 4#usize)
    (ci : ∀ q ∈ input.val, CanonQM31 q)
    (success : aspis_statement.state_only_poseidon.external_local_packed_raw input=ok raw) :
    ∀ l : Fin 4, raw[l.val]!.val<2^62 := by
  obtain ⟨limbs,table,hmade,htable,hb,eraw⟩ := packed_raw_values mapRow input raw ci success
  intro l
  rw [eraw l]
  have h := packedRawNat_bound (fun r k => (table[r]!)[k]!.val) 15032385529 hb l
  omega

#print axioms packed_raw_bounded
end I3
