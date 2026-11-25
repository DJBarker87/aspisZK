import I3LeadingPairModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem leading_pair_packed_polynomial (platform : I1.PlatformWord64)
    (mapLimbs : StdArrayMapExtensionLimbs19) (mapAdd : StdArrayMapAddSum19)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (out : Array aspis_core.field.QM31 4#usize)
    (ci : ∀ q ∈ openings.z.val, CanonQM31 q) (cx : ∀ q ∈ openings.xor12_z.val, CanonQM31 q)
    (p px : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 openings.z[i]!)
    (ex : ∀ i, i<16 → (px i).eval x=absQM31 openings.xor12_z[i]!)
    (success : aspis_statement.state_only_poseidon.leading_pair_packed openings=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 4,
      absQM31 out[j.val]! =(leadingPairPackedPolynomial p px j.val).eval x := by
  unfold aspis_statement.state_only_poseidon.leading_pair_packed at success
  obtain ⟨absorbed,ha,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨linear,hl,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c0,hc0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨middle,hm,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c1,hc1,success⟩ := I1.bind_returns _ _ _ success
  unfold aspis_statement.poseidon2.RATE at ha
  obtain ⟨ca,ea⟩ := leading_absorption_polynomial platform openings.z openings.xor12_z absorbed ci cx p px x ep ex ha
  obtain ⟨cl,el⟩ := external_linear_lazy_polynomial platform mapLimbs absorbed linear ca
    (leadingAbsorptionPolynomial p px) x (fun i hi => (ea ⟨i,hi⟩).symm) hl
  have cc0 := I1.array_index_preserves (fun row : Array U32 16#usize => ∀ q ∈ row.val, CanonM31 q)
    aspis_statement.poseidon2.EXTERNAL_INITIAL external_initial_canonical 0#usize c0 hc0
  have cc1 := I1.array_index_preserves (fun row : Array U32 16#usize => ∀ q ∈ row.val, CanonM31 q)
    aspis_statement.poseidon2.EXTERNAL_INITIAL external_initial_canonical 1#usize c1 hc1
  have ec0 : c0=aspis_statement.poseidon2.EXTERNAL_INITIAL[0]! := by simpa using I2.index_read _ 0#usize c0 hc0
  have ec1 : c1=aspis_statement.poseidon2.EXTERNAL_INITIAL[1]! := by simpa using I2.index_read _ 1#usize c1 hc1
  rw [ec0] at hm cc0
  rw [ec1] at success cc1
  obtain ⟨cm,em⟩ := base_round_polynomial platform mapLimbs linear middle _ cl cc0
    (leadingExternalPolynomial p px) x (fun i hi => (el ⟨i,hi⟩).symm) hm
  exact packed_base_round_polynomial platform mapLimbs mapAdd middle out _ cm cc1 _ x
    (fun i hi => (em ⟨i,hi⟩).symm) success

#print axioms leading_pair_packed_polynomial
end I3
