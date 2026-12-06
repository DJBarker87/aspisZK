import AspisPrivacyCertificate62t22
noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP.PrivacyGame
set_option autoImplicit false

def oracleMean {A C : Type} [Fintype C] (i : Fintype A) (mu : C → ℚ) (f : A × C → ℚ) : ℚ :=
  letI := i
  ∑ pc : A × C, (uniform pc.1 * mu pc.2) * f pc

theorem oracleMean_enumeration {A C : Type} [Fintype C] (i j : Fintype A)
    (mu : C → ℚ) (f : A × C → ℚ) : oracleMean i mu f = oracleMean j mu f := by
  have h : i = j := Subsingleton.elim _ _
  cases h
  rfl

#print axioms oracleMean_enumeration
end V1Close
