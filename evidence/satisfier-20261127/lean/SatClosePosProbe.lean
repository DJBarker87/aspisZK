import SatCloseFactsA

/-! Cost probe for the Poseidon-row certificate: block 0 only, the exact Nat
form of I2.PoseidonRows25 at the row-tree cells, one kernel evaluation. -/
noncomputable section
namespace PTOP.Satisfier.Close
open Aeneas Aeneas.Std ProverAspis
set_option autoImplicit false
set_option maxRecDepth 8192

theorem pos_probe_0 :
    (∀ k, k < 16 → cell k (16 * 0 + 1) = I2.leadPair25 (fun j => cell j (16 * 0)) (fun j => cell j (16 * 0 + 12))
      (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!)) (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) k) ∧
    (∀ t, t < 11 → 1 ≤ t → ∀ k, k < 16 → cell k (16 * 0 + (t + 1)) = I2.rpair25 (fun j => cell j (16 * 0 + t)) t k) := by
  decide +kernel
#print axioms pos_probe_0
end PTOP.Satisfier.Close
end
