import I3PoseidonGroupAttachment
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem extension_limbs_model_call (q : aspis_core.field.QM31) :
    aspis_statement.state_only_poseidon.extension_limbs q=ok (extensionLimbsModel q) := rfl

theorem extensionLimbsModel_read (q : aspis_core.field.QM31) (i : Fin 4) :
    (extensionLimbsModel q)[i.val]! =limbWord q i.val := by
  fin_cases i <;> rfl

theorem extension_limbs_index (q : aspis_core.field.QM31) (k : Usize) (hk : k.val<4) :
    Array.index_usize (extensionLimbsModel q) k=ok (limbWord q k.val) := by
  have h := array4_index_i3 (extensionLimbsModel q) k hk
  rw [extensionLimbsModel_read q ⟨k.val,hk⟩] at h
  exact h

def poseidonGroupSum (state : Array aspis_core.field.QM31 16#usize) (offset limb : Nat) : Nat :=
  (limbWord state[offset]! limb).val+(limbWord state[4+offset]! limb).val+
    (limbWord state[8+offset]! limb).val+(limbWord state[12+offset]! limb).val

theorem poseidonGroupSum_bound (state : Array aspis_core.field.QM31 16#usize) (offset limb : Nat) :
    poseidonGroupSum state offset limb<2^35 := by
  have h0 := (limbWord state[offset]! limb).bv.isLt
  have h1 := (limbWord state[4+offset]! limb).bv.isLt
  have h2 := (limbWord state[8+offset]! limb).bv.isLt
  have h3 := (limbWord state[12+offset]! limb).bv.isLt
  change (limbWord state[offset]! limb).val<2^32 at h0
  change (limbWord state[4+offset]! limb).val<2^32 at h1
  change (limbWord state[8+offset]! limb).val<2^32 at h2
  change (limbWord state[12+offset]! limb).val<2^32 at h3
  unfold poseidonGroupSum
  omega

#print axioms extension_limbs_model_call
#print axioms extensionLimbsModel_read
#print axioms extension_limbs_index
#print axioms poseidonGroupSum_bound
end I3
