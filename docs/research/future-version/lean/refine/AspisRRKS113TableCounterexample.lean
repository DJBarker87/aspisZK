import FS2.DuplexTrace

set_option autoImplicit false
namespace AspisRR.RoundKS113
open FS FS2.Duplex

/-- An inconsistent log can overwrite a value between two first reads. -/
theorem before_does_not_preserve_table :
    let tr : List (Nat × Nat) := [(0, 0), (1, 0), (0, 1), (2, 0)]
    Before tr 1 2 ∧
    tableBefore emptyTable tr 1 0 = some 0 ∧
    tableBefore emptyTable tr 2 0 = some 1 := by
  simp [Before, Read, firstIdx, tableBefore, emptyTable,
    AspisV8PairedCommitment.put]

#print axioms before_does_not_preserve_table
end AspisRR.RoundKS113
