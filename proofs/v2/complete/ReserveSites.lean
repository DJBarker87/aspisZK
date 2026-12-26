import ComposedComplete

/-!
# `Vec::try_reserve_exact` per call site (`ReserveSites`)

`HonestDeviceAllocations` carries one universal clause `Reserve`: every `try_reserve_exact` on an
element type of `ReserveElemSize` with `(len + n) * size_of <= 2^18` succeeds.  The V2-PIN-6 prover
(`16506334`) reaches `try_reserve_exact` at the call sites below, all through `aspis_core::r0::heap::filled`
(which starts from `Vec::new`, so `len = 0`) except the copy-row schedule.  `ReserveCallSites`
states the reservation clause once per call site; `reserveCallSites_of_alloc` derives it from the
existing premise.  The consumers (`ArithOpening`, `ArithCommit`, `ArithReplay`,
`point_weights_new_refines`) still take the universal `TryReserveExactSpec`; this file does not change
them.
-/

noncomputable section
namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover
open V2.ProverRefine4
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false

/-- Per call site allocation clauses of the V2-PIN-6 prover. -/
structure ReserveCallSites : Prop where
  /-- `BlockDomainF5::new`: `heap::filled::<Point<M31>>(len, ..)`, 8 bytes per element. -/
  block_domain_points : ∀ n : Usize, n.val * 8 ≤ reserveByteBound →
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (aspis_core.r0.domain.Point aspis_core.field.M31)) n =
      Result.ok (core.result.Result.Ok (), alloc.vec.Vec.new (aspis_core.r0.domain.Point aspis_core.field.M31))
  /-- `BlockDomainF5::new`: eight `heap::filled::<u32>(len >> k, 0)` calls, 4 bytes per element. -/
  block_domain_u32 : ∀ n : Usize, n.val * 4 ≤ reserveByteBound →
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new U32) n =
      Result.ok (core.result.Result.Ok (), alloc.vec.Vec.new U32)
  /-- `commit_c1_f5`, `commit_c2_f5`, `commit_folded_g`: `heap::filled::<[u8; 32]>(TOP_LEAVES, ..)`
  with `TOP_LEAVES = 8192`, exactly `2^18` bytes. -/
  top_leaves : 8192 * 32 ≤ reserveByteBound ∧
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array U8 32#usize)) 8192#usize =
      Result.ok (core.result.Result.Ok (), alloc.vec.Vec.new (Array U8 32#usize))
  /-- `build_pool_v1_pair_forest_copy_row_schedule_v1`: reserve `3 * PRIVATE_DIRECTIONS` further
  links on a vector already holding the public links. -/
  copy_row_links : ∀ (v : alloc.vec.Vec aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
      (n : Usize), (v.val.length + n.val) * 8 ≤ reserveByteBound →
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n =
      Result.ok (core.result.Result.Ok (), v)

theorem reserveCallSites_of_spec (h : TryReserveExactSpec) : ReserveCallSites where
  block_domain_points n hn := by
    refine h (alloc.vec.Vec.new _) n ReserveElemSize.pointM31 ?_
    simpa [alloc.vec.Vec.new] using hn
  block_domain_u32 n hn := by
    refine h (alloc.vec.Vec.new _) n ReserveElemSize.u32 ?_
    simpa [alloc.vec.Vec.new] using hn
  top_leaves := by
    refine ⟨by norm_num [reserveByteBound], h (alloc.vec.Vec.new _) 8192#usize ReserveElemSize.block32 ?_⟩
    norm_num [alloc.vec.Vec.new, reserveByteBound]
  copy_row_links v n hn := h v n ReserveElemSize.copyLink hn

end V2.Coupling.Fifteen.Arith
