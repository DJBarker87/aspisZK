import BitReversal8

noncomputable section
namespace V2.ClientProof
open Aeneas Aeneas.Std Result Coupling Coupling.Fifteen Sound.RO Sound.RO.Exchange
open ZK3.Campaign.Seeded.Online MultiRho3
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Explicit bounded `alloc::vec::Vec::try_reserve_exact` allocation premises for the
only two crate-local element types where `Vec::try_reserve_exact` is instantiated at
distinct per-crate Lean structures across `AspisV2Client` and `AspisV2Prover`
(owner decision 19 Dec 2026: allocation success is stated as an explicit named premise
with exact element types and sizes, never adopted as a runtime row).

Exact element types and buffer sizes covered:
1. `Point<M31>` (`{ x : M31, y : M31 }`, `8` bytes/element, align `4`), empty vector
   (`Vec::new`), invoked by `BlockDomainF5::new(len)` via `aspis_core::r0::heap::filled`:
   - `len = 256` (`2,048` bytes): `commit_folded`, `subtree_c1_leaves`, `subtree_c2_leaves`;
   - `len = 1,024` (`8,192` bytes): `commit_c1_f5`, `commit_helpers`, `open_folded`.
2. `PoolV1PairCopyRowLinkV1` (`{ kind : PoolV1PairCopyRowLinkKindV1 (3 B), producer_row : u16,
   consumer_row : u16 }`, `8` bytes/element, align `2`), invoked by
   `build_pool_v1_pair_forest_copy_row_schedule_v1`:
   - reserves `72` additional elements (`576` bytes) onto the filtered prefix of length `≤ 127`
     (`64` elements = `512` bytes at runtime; total capacity `136` elements = `1,088` bytes,
     upper bound `199` elements = `1,592` bytes).

Every other `Vec::try_reserve_exact` call in the client/prover translation uses identical
Lean types across both crates (`u32`, `M31 = u32`, `Quintic = [u32; 5]`, `[u8; 32]`) and
is discharged by `rfl` / congruence without needing an allocation premise for relational
equivalence. -/
structure TryReserveAllocations : Prop where
  point_m31_client :
    ∀ n : Usize, (n = 256#usize ∨ n = 1024#usize) →
      _root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new
          (AspisV2Client.aspis_core.r0.domain.Point AspisV2Client.aspis_core.field.M31)) n =
        .ok (.Ok (), alloc.vec.Vec.new _)
  point_m31_prover :
    ∀ n : Usize, (n = 256#usize ∨ n = 1024#usize) →
      _root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new
          (AspisV2Prover.aspis_core.r0.domain.Point AspisV2Prover.aspis_core.field.M31)) n =
        .ok (.Ok (), alloc.vec.Vec.new _)
  copy_links_client :
    ∀ v : alloc.vec.Vec
        AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1,
      v.val.length ≤ 127 →
      _root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v 72#usize =
        .ok (.Ok (), v)
  copy_links_prover :
    ∀ v : alloc.vec.Vec
        AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1,
      v.val.length ≤ 127 →
      _root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v 72#usize =
        .ok (.Ok (), v)

/-- Explicit honest-device allocation premises for `clientEight`
(owner decision 19 Dec 2026: allocation success is kept as an explicit named
premise of the honest-user theorem and is never adopted as a runtime row).

Exact allocations and byte sizes covered:
1. `worker_scratch : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w)`
   (`876,528` bytes total per worker scratch instance):
   - `shared1024 : SharedLoPoints` — `1,024 × CM31` (`8,192` bytes);
   - `dom : BlockDomainF5` at `len = 1,024`:
     - `xy` — `1,024 × Point<M31>` (`8,192` bytes),
     - `lvl_even[0..8]` — `512 + 256 + 128 + 64 + 32 + 16 + 8 + 4 = 1,020 × u32` (`4,080` bytes),
     - `lvl_tmp` — `1,024 × M31` (`4,096` bytes);
   - `c1_leaf_bufs` — `1,024 × 512` bytes (`524,288` bytes);
   - `c2_leaf_bufs` — `1,024 × 160` bytes (`163,840` bytes);
   - `folded_leaf_bufs` — `256 × 160` bytes (`40,960` bytes);
   - `ch[0..4]` and `scratch` — `5 × (1,024 × M31x4)` (`81,920` bytes);
   - `block_leaves` — `1,024 × [u8; 32]` (`32,768` bytes);
   - `sub_buf` — `256 × [u8; 32]` (`8,192` bytes).
2. `shared_lo_1024 : AspisV2Prover.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo)`
   — sequential prover large low-points table: `1,024 × CM31` (`8,192` bytes).
3. `shared_lo_256 : AspisV2Prover.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi)`
   — sequential prover small low-points table: `256 × CM31` (`2,048` bytes).
4. `try_reserve : TryReserveAllocations` — bounded `Vec::try_reserve_exact` allocations
   for `Point<M31>` (`256 × 8 = 2,048` bytes and `1,024 × 8 = 8,192` bytes) and
   `PoolV1PairCopyRowLinkV1` (`≤ 127 + 72` elements at `8` bytes/element; `64 + 72 = 136`
   elements = `1,088` bytes at runtime). -/
structure HonestDeviceAllocations8
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints) : Prop where
  worker_scratch : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w)
  shared_lo_1024 : AspisV2Prover.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo)
  shared_lo_256 : AspisV2Prover.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi)
  try_reserve : TryReserveAllocations

/-- Honest-input precondition describing the user's own payment requests and budget:
- `valid`: each private payment witness satisfies `Construction.ValidInput`;
- `fields_match`: the public fields extracted from `args x j` match `pay x j`;
- `correct_tree`: the advertised `candidate_afterstate` agrees with an independent append;
- `budget`: the total request count `r` stays within `rMax = 2^96 + 1369 * nMax + 2^28 * nMax`.

Satisfiability on the real `V2-PIN-5` withdrawal witness (`step3_withdrawal_C1_to_C2`)
is proved in `RealWithdrawalWitness.lean`. -/
structure HonestInputPrecondition {K I : Type}
    (pay : K → I → Wire.PublicPayment) (args : K → I → Args) (r : ℕ) : Prop where
  valid : ∀ x j, Construction.ValidInput (args x j)
  fields_match : ∀ x j, Construction.Request.fields (args x j) = Construction.Request.inputs (pay x j)
  correct_tree : ∀ x j, Construction.Request.correctTree (pay x j)
  budget : r ≤ Coupling.Twelve.rMax

/-- Explicit durable-storage and worker-buffer publication contract. -/
abbrev DurablePublicationContract {I : Type}
    (H : MultiRho3.Hash) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (alloc : I → Digest → Client.Disk → Fin 8 → Dispatch.Allocation)
    (cb : Runtime.Callbacks I) : Prop :=
  Runtime.publication H mode alloc cb

end V2.ClientProof
