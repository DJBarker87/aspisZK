import WorkerEquivalence
import ClientPublic
import ClientExecution
import Bound15

noncomputable section
namespace V2.ClientProof
open Aeneas Aeneas.Std Coupling Coupling.Fifteen Sound.RO Sound.RO.Exchange
open ZK3.Campaign.Seeded.Online MultiRho3
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Explicit honest-device allocation premises for the client-to-prover comparison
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
   — sequential prover small low-points table: `256 × CM31` (`2,048` bytes). -/
structure HonestDeviceAllocations
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints) : Prop where
  worker_scratch : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w)
  shared_lo_1024 : AspisV2Prover.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo)
  shared_lo_256 : AspisV2Prover.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi)

/-- Honest-input precondition describing the user's own payment requests and budget:
- `valid`: each private payment witness satisfies `Construction.ValidInput` (valid public fields,
  amounts conserving value below `2^30`, valid Merkle opening and nullifier, valid D1 output
  commitments, and valid live lane snapshot);
- `fields_match`: the public fields extracted from `args x j` match the public payment `pay x j`;
- `correct_tree`: the advertised `candidate_afterstate` in `pay x j` agrees with an independent
  append onto the live snapshot;
- `budget`: the total request count `r` stays within `rMax = 2^96 + 1369 * nMax + 2^28 * nMax`.

Satisfiability on the real `V2-PIN-5` withdrawal witness (`step3_withdrawal_C1_to_C2` from
`docs/v2-128/pin5/v2_pin5_chain_fixtures.rs` / `WRAP3` / `WRAP4`) is proved in
`RealWithdrawalWitness.lean`. -/
structure HonestInputPrecondition {K I : Type}
    (pay : K → I → Wire.PublicPayment) (args : K → I → Args) (r : ℕ) : Prop where
  valid : ∀ x j, Construction.ValidInput (args x j)
  fields_match : ∀ x j, Construction.Request.fields (args x j) = Construction.Request.inputs (pay x j)
  correct_tree : ∀ x j, Construction.Request.correctTree (pay x j)
  budget : r ≤ Coupling.Twelve.rMax

/-- Pure Rust standard-library totality for `core::num::{u32,u8}::reverse_bits`
(`/rustc/library/core/src/num/uint_macros.rs:829`) on the unified `_root_.core.num.*`
declarations at the exact inputs invoked by the worker block evaluator
(`1024 * i` for `i < 2048` on `u32`, and all `256` byte values on `u8`).

In pinned `V2-PIN-5` (`AspisV2Prover/FunsExternal.lean:74,81`), both functions remain opaque
`axiom`s. Neither `ProverSessionC1.start_attempt` nor `WorkerScratch24.new` nor
`SharedLoPoints.new 1024/256` calls `U8.reverse_bits` or `U32.reverse_bits` at `1024 * i`
(`1 ≤ i < 2048`), so this totality cannot be derived from `start_attempt` or the constructor
allocations while those two declarations remain opaque in `PIN5_BASE` (see also
`CLIENTPROOF5.md` line 27). Note that `SharedLoPoints.new 1024` already covers `i = 0`
(`U32.reverse_bits 0#u32`). -/
abbrev BitReversalTotal : Prop := V2.ClientProof.Interval.reversals

/-- `SharedLoPoints.new 1024#usize = .ok (.Ok lo)` already witnesses totality of
`_root_.core.num.U32.reverse_bits` at `0#u32` (the `i = 0` offset of `reversals`). -/
theorem u32_reverse_bits_zero_of_sharedLo
    (lo : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (h : AspisV2Prover.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo)) :
    ∃ y, _root_.core.num.U32.reverse_bits 0#u32 = .ok y := by
  unfold AspisV2Prover.f5w24_prover.SharedLoPoints.new at h
  simp only [AspisV2Prover.aspis_core.field.CM31.new, bind_ok] at h
  obtain ⟨pts, hloop, _⟩ := V2.ClientProof.Interval.returned h
  unfold AspisV2Prover.f5w24_prover.SharedLoPoints.new_loop at hloop
  rw [loop.eq_1] at hloop
  simp only [AspisV2Prover.f5w24_prover.SharedLoPoints.new_loop.body,
    V2.ClientProof.Interval.more 0#usize 1024#usize (by decide),
    uncurry, bind_ok, lift, Std.bind_assoc] at hloop
  obtain ⟨y, hy, _⟩ := V2.ClientProof.Interval.returned hloop
  have hcast : UScalar.cast .U32 0#usize = 0#u32 := by
    apply UScalar.val_eq_imp
    scalar_tac
  rw [hcast] at hy
  exact ⟨y, hy⟩

/-- Quantifier-free reduction: `BitReversalTotal` immediately discharges
`Workspace.requiredCalls` for every oracle `H`, statement `s`, trace `t`, and `seed`. -/
theorem requiredCalls_of_bitReversalTotal (h : BitReversalTotal)
    (H : MultiRho3.Hash) (s : CPublic) (t : CTrace) (seed : Interval.Seed) :
    Workspace.requiredCalls H s t seed :=
  fun _ _ _ _ => h

/-- Explicit durable-storage and worker-buffer publication contract
(`docs/v2-128/clientproof2/Durable.lean`, `docs/v2-128/clientproof2/Invocation.lean`,
documented in `docs/v2-128/CLIENTPROOF2.md#durable-reservations-and-callbacks` and
`docs/v2-128/CLIENTPROOF.md#runtime-contracts`):
- `io : Store.DurableStorage` states that under exclusive access each append persists one
  record atomically (`atomic : ∀ d r, append d r = .ok (d ++ [r])`) and reopening reads back
  the exact committed records (`exactRead : ∀ d, reopen d = .ok d`);
- `published` (`Runtime.publication`) states that on every ready worker phase, the driver
  callback returns the completed ticket buffer for the scheduled plan. -/
abbrev DurablePublicationContract {I : Type}
    (H : MultiRho3.Hash) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (alloc : I → Digest → Client.Disk → Fin 8 → Dispatch.Allocation)
    (cb : Runtime.Callbacks I) : Prop :=
  Runtime.publication H mode alloc cb

#print axioms u32_reverse_bits_zero_of_sharedLo
#print axioms requiredCalls_of_bitReversalTotal
end V2.ClientProof
