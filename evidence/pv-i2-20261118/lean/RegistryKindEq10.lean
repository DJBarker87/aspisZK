import RegistryNativeModel10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

deriving instance DecidableEq for PoolV1PairCopyRowLinkKindV1

theorem native_kind_eq10 (a b : PoolV1PairCopyRowLinkKindV1) :
    PoolV1PairCopyRowLinkKindV1.Insts.CoreCmpPartialEqPoolV1PairCopyRowLinkKindV1.eq a b =
      ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [PoolV1PairCopyRowLinkKindV1.Insts.CoreCmpPartialEqPoolV1PairCopyRowLinkKindV1.eq,
      read_discriminant,PoolV1PairCopyRowLinkKindV1.read_discriminant,core.cmp.impls.PartialEqU8.eq,lift,bind_tc_eq,bind_ok]

  all_goals split <;> simp_all

#print axioms native_kind_eq10
end I2
