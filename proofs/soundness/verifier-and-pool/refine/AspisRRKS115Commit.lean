import AspisRRKS115Order

/-! Discharge of the unchanged round-114 commitment-to-query statement. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS115
open AspisR1

/-- Accepted nodeC commitments precede the query frame outside the existing
charged event, with exactly the round-114 premises. -/
theorem commit_before_query : AspisRR.RoundKS114.CommitBeforeQuery := by
  intro D P H iv Q accepted budget clean k
  exact rows_before D P H iv Q accepted budget clean
    (OraclePortReachedRootsC6.frameRow k) 31
    (by fin_cases k <;> decide) (by decide)

#print axioms commit_before_query
end AspisRR.RoundKS115
end
