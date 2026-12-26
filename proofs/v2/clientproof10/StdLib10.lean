import ArithDecision
import HonestPremises8

noncomputable section
namespace V2.ClientProof
open Aeneas Aeneas.Std AspisV2Prover alloc.vec
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover7 V2.Prover8 V2.Prover10 V2.Prover11
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

/-! ## Explicit honest-device allocations and honest-input precondition for `clientproof10`

All 13 value-only Rust standard-library contracts (`ArrayLess`, `Contains`, `Zeroizing`,
`Truncate`, `Clear`, `IsErr`, `Sort32`, `Dedup32`, `Reverse32`, `Reverse8`,
`IteratorAnySpec`, `SliceSortUnstableU16Spec`, `VecDedupSpec`) are discharged unconditionally
with zero external axioms by `ArithStdLib.lean` (merged from `v2-128-arithfix`) using the
faithful value-only definitions in `ext10` (`externals10.py`).

Only the three prover heap-allocation contracts (`FreshInsert`, `Box27`, and the tightened
`262,144`-byte `ReserveElemSize`-restricted `TryReserveExactSpec`) are added to
`HonestDeviceAllocations8` to form `HonestDeviceAllocations10` (owner 19 Dec 2026 allocation
policy), without referencing `speed_kernels.sha256_fast.sha256`. -/

/-- Explicit honest-device allocation premises for `clientTen` and
`v2_composed_security_real_wallet`: extends `HonestDeviceAllocations8 w lo hi` with the
three remaining prover heap-allocation contracts:
1. `fresh_insert`: `BTreeSet::default` and inserting one `(Block × Block)` pair into the empty set;
2. `box27`: `Vec::into_boxed_slice` and `TryFrom<Box<[T]>>` for `[BaseColumn; 27]`;
3. `reserve_262k`: `TryReserveExactSpec` restricted to `ReserveElemSize` element types
   and `(v.len() + n) * size_of::<T>() ≤ 262,144` bytes. -/
structure HonestDeviceAllocations10
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints) : Prop
    extends HonestDeviceAllocations8 w lo hi where
  fresh_insert :
    ∃ s, alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default
        (Block × Block) = .ok s ∧
      ∀ a b : Block, ∃ t,
        alloc.collections.btree.set.BTreeSet.insert
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8)
            (Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8)) s (a, b) = .ok (true, t)
  box27 :
    ∀ (v : Vec BaseColumn), v.val.length = 27 →
      ∃ (s : Slice BaseColumn) (a : Array BaseColumn 27#usize),
        alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s ∧
        BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 27#usize s = .ok (.Ok a) ∧
        a.val = v.val
  reserve_262k : TryReserveExactSpec

/-- Convert `HonestDeviceAllocations10 w lo hi` directly into `ARITH`'s
`V2.Coupling.Fifteen.Arith.HonestDeviceAllocations lo hi` with zero hash-oracle axioms. -/
theorem arithAlloc_of_alloc10
    {w : AspisV2Client.f5w24_prover.WorkerScratch24}
    {lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints}
    (alloc : HonestDeviceAllocations10 w lo hi) :
    V2.Coupling.Fifteen.Arith.HonestDeviceAllocations lo hi :=
  ⟨⟨alloc.fresh_insert⟩, ⟨alloc.box27⟩, ⟨alloc.reserve_262k⟩,
   alloc.shared_lo_1024, alloc.shared_lo_256⟩

/-- Honest-input precondition for `clientproof10`: extends `HonestInputPrecondition`
with the V2-PIN-5 domain-fingerprint binding (`(pay x j).fingerprints = pinnedFingerprints`,
which is not encoded by `encode_public_bytes` and is fixed by the pinned prover). -/
structure HonestInputPrecondition10 {K I : Type}
    (pay : K → I → V2.ZK3.Campaign.Seeded.Online.Wire.PublicPayment)
    (args : K → I → Args) (r : ℕ) : Prop
    extends HonestInputPrecondition pay args r where
  fingerprints : ∀ x j, (pay x j).fingerprints = pinnedFingerprints

#print axioms arithAlloc_of_alloc10
end V2.ClientProof
