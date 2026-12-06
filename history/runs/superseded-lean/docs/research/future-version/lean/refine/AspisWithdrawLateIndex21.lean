import AspisWithdrawNextBoundary21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- The first C occurrence is already reached by the plain late-statement
encoder used during authenticated-result validation. The next-lane helper
later repeats these same argument values. -/
theorem late_requires_candidate21
    (statement : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1)
    (output out : Slice U8) (index : statement.live_snapshot.next_pair_index = 1#u64)
    (success : aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1
      statement output = .ok (.Ok (),out)) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 (some 2#u64)
      (some statement.candidate_afterstate.next_pair_index) = .ok true := by
  have add : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide
  unfold aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 at success
  simp only [index,add,lift,bind_ok,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,core.option.Option.Insts.CoreCmpPartialEqOption] at success
  accepted_steps success
  all_goals
    have comparison : (do
        let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
          (some 2#u64) (some statement.candidate_afterstate.next_pair_index)
        Result.ok (!b)) = .ok false := by assumption
    accepted_steps comparison
    all_goals first | assumption | simp_all [Bool.not_eq_false]

/-- The two C sites require identical results for identical arguments.
This finite check assumes no opaque equality observation and proves no
successful encoder or next-lane call. -/
theorem candidate_two_sites_consistent21 (next : U64) :
    Functional13 [(((some 2#u64 : Option U64),some next),Result.ok true),
      (((some 2#u64 : Option U64),some next),Result.ok true)] := by
  intro x y hx hy _
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hx hy
  subst x; subst y; rfl

#print axioms late_requires_candidate21
#print axioms candidate_two_sites_consistent21
end AspisRefine.BorrowFix21
end
