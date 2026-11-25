import FieldTransport42
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31
open AspisV8R15.ExactTowerBase

theorem base_nat_mem42 {F : Type*} [Field F] (base : Subfield F) (n : Nat) : (n : F) ∈ base := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using base.zero_mem
  | succ n ih => simpa only [Nat.cast_add, Nat.cast_one] using base.add_mem ih base.one_mem

/-- Every subfield contains the canonical natural residues. This supplies
Embedding39 at the literal field without an added embedding hypothesis. -/
def canonicalEmbedding42 (base : Subfield QM31Exact) : Embedding39 QM31Exact base where
  toF w := (w.val : QM31Exact)
  value _ _ := rfl
  base_valued w _ := base_nat_mem42 base w.val

#print axioms canonicalEmbedding42
end I3
