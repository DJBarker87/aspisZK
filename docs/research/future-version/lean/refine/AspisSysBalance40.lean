import AspisGenesisSysPrepare39

/-! Round 40. The lamport balances of the `transfer` branch: the page holds `L` lamports at
entry with `0 < L < required`, the transfer moves the deficit `saturating_sub required L`, and
the created page holds `lam = required = L + deficit` lamports (the hypothesis `lamEq` of the
`transfer` witnesses). The `allocate` + `assign` branch moves no lamports (`lam = L`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix39

theorem transfer_balance40 (m L lam : U64) (below : L.val < (core.cmp.impls.OrdU64.max m 1#u64).val)
    (lamEq : lam = core.cmp.impls.OrdU64.max m 1#u64) :
    lam.val = L.val + (core.num.U64.saturating_sub (core.cmp.impls.OrdU64.max m 1#u64) L).val := by
  subst lamEq
  rw [sat_val39]
  omega

/-- The numeric domain conditions of the two pre-funded branches are satisfiable: a nonzero
balance below the required amount (`transfer` branch) and a balance at least the required amount
(`allocate` branch), with `lam` the matching created-page lamports. -/
theorem numeric_domains_satisfiable40 :
    (∃ m L lam : U64, L ≠ 0#u64 ∧ L.val < (core.cmp.impls.OrdU64.max m 1#u64).val ∧
      lam = core.cmp.impls.OrdU64.max m 1#u64) ∧
    (∃ m L lam : U64, L ≠ 0#u64 ∧ (core.cmp.impls.OrdU64.max m 1#u64).val ≤ L.val ∧ lam = L) := by
  constructor
  · refine ⟨10#u64,1#u64,core.cmp.impls.OrdU64.max 10#u64 1#u64,by decide,?_,rfl⟩
    decide
  · refine ⟨10#u64,10#u64,10#u64,by decide,?_,rfl⟩
    decide

#print axioms transfer_balance40
#print axioms numeric_domains_satisfiable40
end AspisRefine.BorrowFix40
end
