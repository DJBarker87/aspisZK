import Fix31LiveStore

/-!
# Rel2NonceFile — Lean Model of the Page's Shipped Fixed-Size OPFS Nonce File (`nonces.bin`)

Models `demo-solflare-browser/web/rpc_bridge.js` at `archive wip/page-rebuild-20261207` (`2e72c4532a4`),
`dispatch 'reserve_nonce' -> reserveRecord` (`rpc_bridge.js:10,27-30,52-72,154-158,187`) and
`demo-solflare-browser/src/rpc_bridge.rs:266-268`, generic in fixed slot capacity `K : Nat`
(with the shipped page's capacity `pageNonceCapacity = 65536`, 80-byte records).

All six cases of `SCOPE-PENDING-SENTENCES.md` are captured:
1. Non-32-byte inputs: statically unrepresentable at the wallet boundary (`Array U8 32#usize` in
   `StateOnlyMaskNonceStore.reserve`, matching `rpc_bridge.rs:266`).
2. Duplicate `(statement, nonce)` already in `s.pairs`: refused (`false`), `nonceNext` does NOT
   advance (`pageNonceFileStore_duplicate_refused`).
3. Fresh pair at capacity (`s.nonceNext ≥ K`): refused (`false`), `nonceNext` stays unchanged, and
   every later fresh pair is refused (`pageNonceFileStore_capacity_refused`).
4. Fresh pair below capacity (`s.nonceNext < K`): slot `i := s.nonceNext` is allocated and
   `nonceNext` advances FIRST (`s.nonceNext + 1`); then write and flush execute under the
   secret-independent device schedule `writeFlushOk : Nat → Bool`:
   - If `writeFlushOk s.nonceNext = true`: returns `true`, `(d, n)` joins `s.pairs` and `s.diskRecords`.
   - If `writeFlushOk s.nonceNext = false`: returns `false`, `(d, n)` does NOT join `s.pairs`, slot
     `s.nonceNext` is still consumed (`nonceNext` advances to `s.nonceNext + 1`), and if
     `recordHitDisk s.nonceNext = true` the complete valid record is present in `s.diskRecords`
     (`pageNonceFileStore_fresh_write_fail_consumes_slot`) so that after a clean reload it is read
     back as reserved (`pageNonceFileReload_refuses_failed_written_record`).
5. Damaged file / wrong file size / read error at start: represented by the starting state with
   `s.stopped = true` (`PageNonceFileState.damaged`), which refuses every reservation without
   advancing `nonceNext` (`pageNonceFileStore_stopped_refuses_all`, `pageNonceFileReload_damaged_stops`).
6. No OPFS in browser (`in-memory-fallback`): modelled by the existing `inMemoryPairKeyStore`
   (`inMemoryPairKeyStore_contractLive` in `Fix31LiveStore.lean`), kept alongside the nonce-file
   instance as the page's fallback where the browser has no private file system.

Proves `pageNonceFileStore_contractLive : WalletStoreContractLive ...` UNCONDITIONALLY (zero
hypotheses, 3 standard Lean axioms only).

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

noncomputable section
namespace PTOP.R2L.Rel2

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding
open AspisV8R19.SourceDuplexStep
open PVSim.Prelude
open PTOP.R2L PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixChain
open PTOP.R2L.Fix31Live
open PvFinal

/-- Fixed slot capacity `K = 65,536` of the shipped page's `nonces.bin` (`rpc_bridge.js:10`). -/
def pageNonceCapacity : Nat := 65536

/-- Fixed record size `80` bytes (statement 32, nonce 32, slot index u64 LE, 8 hash check bytes;
`rpc_bridge.js:7-10`). -/
def pageNonceRecordBytes : Nat := 80

/-- State of the browser page's fixed-size OPFS nonce file (`nonces.bin`):
- `pairs`: in-memory `reservations` set of `(statement, nonce)` pairs loaded at start (from
  `nonces.bin` and any legacy journal nonce entries) or accepted in this session.
- `diskRecords`: complete valid `(statement, nonce)` records present in `nonces.bin` on disk;
  may strictly contain `pairs` when a reservation's `write` placed a complete valid record into
  slot `i` before `flush` threw (read back as reserved on a subsequent clean reload).
- `nonceNext`: next slot index (`0..K`); advances FIRST on every fresh reservation attempt with
  `nonceNext < K` (including when `write` or `flush` fails), and never advances on duplicates,
  at/above capacity `K`, or when `stopped = true`.
- `stopped`: `true` iff startup failed closed (wrong file size, read error, damaged record, or
  duplicate record on reload). -/
structure PageNonceFileState where
  pairs : Store
  diskRecords : Store
  nonceNext : Nat
  stopped : Bool

/-- Initial empty nonce-file state (fresh pre-allocated `nonces.bin`, zero prior nonces, not stopped). -/
def PageNonceFileState.empty : PageNonceFileState :=
  { pairs := [], diskRecords := [], nonceNext := 0, stopped := false }

/-- Startup stopped state (wrong file size, read failure, or damaged/duplicate record detected at start). -/
def PageNonceFileState.damaged (pairs diskRecords : Store) (nonceNext : Nat) : PageNonceFileState :=
  { pairs := pairs, diskRecords := diskRecords, nonceNext := nonceNext, stopped := true }

/-- Finite set of all nonces either accepted in memory (`s.pairs`) or written as complete records
on disk (`s.diskRecords`). -/
def pageNonceFileSeen (s : PageNonceFileState) : Finset State :=
  pairStoreSeen s.pairs ∪ pairStoreSeen s.diskRecords

theorem pageNonceFileSeen_empty : pageNonceFileSeen PageNonceFileState.empty = ∅ := by
  simp [pageNonceFileSeen, PageNonceFileState.empty, pairStoreSeen]

theorem pageNonceFileSeen_card_le (s : PageNonceFileState) :
    (pageNonceFileSeen s).card ≤ s.pairs.length + s.diskRecords.length := by
  calc (pageNonceFileSeen s).card
      ≤ (pairStoreSeen s.pairs).card + (pairStoreSeen s.diskRecords).card :=
        Finset.card_union_le _ _
    _ ≤ s.pairs.length + s.diskRecords.length :=
        Nat.add_le_add (pairStoreSeen_card_le _) (pairStoreSeen_card_le _)

/-- Secret-independent availability state of `PageNonceFileState`: `(nonceNext, stopped)`. -/
def pageNonceFileAvailState (s : PageNonceFileState) : Nat × Bool :=
  (s.nonceNext, s.stopped)

/-- Per-reservation availability predicate of the page's fixed-size nonce file:
succeeds iff the page is not stopped, the slot counter is strictly below fixed capacity `K`,
and the secret-independent device write/flush schedule `writeFlushOk` succeeds at slot `u.1`. -/
def pageNonceFileIoOk (K : Nat) (writeFlushOk : Nat → Bool) (u : Nat × Bool) : Bool :=
  !u.2 && decide (u.1 < K) && writeFlushOk u.1

/-- Deterministic transition of `(nonceNext, stopped)` on a fresh reservation attempt:
if stopped or at/above capacity `K`, state is unchanged; otherwise `nonceNext` advances by `1`
FIRST regardless of whether `write` or `flush` then succeeds or throws. -/
def pageNonceFileIoNext (K : Nat) (u : Nat × Bool) : Nat × Bool :=
  if u.2 || decide (K ≤ u.1) then u else (u.1 + 1, false)

/-- Deterministic step of the page's fixed-size OPFS nonce file (`rpc_bridge.js:65-72,154-158,187`):
1. If `s.stopped` (damaged/wrong-size file at start), `(d, n) ∈ s.pairs` (duplicate), or
   `K ≤ s.nonceNext` (capacity used up): returns `(false, s)` without advancing `nonceNext`.
2. Otherwise (`¬s.stopped`, `(d, n) ∉ s.pairs`, `s.nonceNext < K`):
   allocates slot `i := s.nonceNext` and advances `nonceNext` to `s.nonceNext + 1` FIRST.
   - If `writeFlushOk s.nonceNext = true`: returns `true`, appends `(d, n)` to both `pairs` and
     `diskRecords`.
   - If `writeFlushOk s.nonceNext = false` (device write or flush throws): returns `false`, leaves
     `pairs` unchanged (does NOT join the in-memory reservation set), keeps `nonceNext` advanced to
     `s.nonceNext + 1` (slot used up), and appends `(d, n)` to `diskRecords` iff
     `recordHitDisk s.nonceNext = true` (complete valid record hit disk before throw). -/
def pageNonceFileStep (K : Nat) (writeFlushOk recordHitDisk : Nat → Bool)
    (s : PageNonceFileState) (d n : State) : Bool × PageNonceFileState :=
  if s.stopped || decide ((d, n) ∈ s.pairs) || decide (K ≤ s.nonceNext) then
    (false, s)
  else if writeFlushOk s.nonceNext then
    (true,
      { pairs := s.pairs ++ [(d, n)]
        diskRecords := s.diskRecords ++ [(d, n)]
        nonceNext := s.nonceNext + 1
        stopped := false })
  else
    (false,
      { pairs := s.pairs
        diskRecords :=
          if recordHitDisk s.nonceNext then s.diskRecords ++ [(d, n)] else s.diskRecords
        nonceNext := s.nonceNext + 1
        stopped := false })

/-- Rust `StateOnlyMaskNonceStore` instance for the page's fixed-size OPFS nonce file
(`rpc_bridge.rs:266-268` + `rpc_bridge.js:65-72,154-158`). -/
def pageNonceFileStore (K : Nat) (writeFlushOk recordHitDisk : Nat → Bool) :
    StateOnlyMaskNonceStore PageNonceFileState where
  reserve := fun s digest nonce =>
    ok (pageNonceFileStep K writeFlushOk recordHitDisk s
      (stateOfArray32 digest) (stateOfArray32 nonce))

def pageNonceFileStore_total (K : Nat) (writeFlushOk recordHitDisk : Nat → Bool) :
    StoreTotal (pageNonceFileStore K writeFlushOk recordHitDisk) where
  step := pageNonceFileStep K writeFlushOk recordHitDisk
  spec := by
    intro s d n
    simp only [pageNonceFileStore, stateOfArray32_sourceState]

/-! ## Explicit Behavioural Lemmas for Cases 2–5 of `SCOPE-PENDING-SENTENCES.md` -/

/-- **Case 2 (Duplicates refused without advancing)**: any `(d, n)` already in `s.pairs` is
unconditionally refused (`false`) and leaves `s` (including `s.nonceNext`) completely unchanged. -/
theorem pageNonceFileStore_duplicate_refused (K : Nat) (writeFlushOk recordHitDisk : Nat → Bool)
    (s : PageNonceFileState) (d n : State) (hmem : (d, n) ∈ s.pairs) :
    pageNonceFileStep K writeFlushOk recordHitDisk s d n = (false, s) := by
  simp [pageNonceFileStep, hmem]

/-- **Case 3 (Capacity exhausted)**: once `K ≤ s.nonceNext`, every reservation is refused (`false`)
and leaves `s` (including `s.nonceNext`) unchanged, so every subsequent reservation is also refused. -/
theorem pageNonceFileStore_capacity_refused (K : Nat) (writeFlushOk recordHitDisk : Nat → Bool)
    (s : PageNonceFileState) (hcap : K ≤ s.nonceNext) (d n : State) :
    pageNonceFileStep K writeFlushOk recordHitDisk s d n = (false, s) := by
  simp [pageNonceFileStep, hcap]

/-- **Case 4 (Write/flush failure consumes slot first)**: on a fresh pair below capacity `K`,
when `writeFlushOk s.nonceNext = false`, the call returns `false`, `(d, n)` does NOT join
`s'.pairs`, `s'.nonceNext = s.nonceNext + 1` (slot consumed), and if `recordHitDisk s.nonceNext = true`
then `(d, n)` is present in `s'.diskRecords`. -/
theorem pageNonceFileStore_fresh_write_fail_consumes_slot
    (K : Nat) (writeFlushOk recordHitDisk : Nat → Bool)
    (s : PageNonceFileState) (d n : State)
    (hnotstop : s.stopped = false)
    (hnotdup : (d, n) ∉ s.pairs)
    (hlt : s.nonceNext < K)
    (hfail : writeFlushOk s.nonceNext = false) :
    let res := pageNonceFileStep K writeFlushOk recordHitDisk s d n
    res.1 = false ∧
    res.2.nonceNext = s.nonceNext + 1 ∧
    (d, n) ∉ res.2.pairs ∧
    res.2.stopped = false ∧
    (recordHitDisk s.nonceNext = true → (d, n) ∈ res.2.diskRecords) := by
  have hnle : ¬ (K ≤ s.nonceNext) := by omega
  simp only [pageNonceFileStep, hnotstop, Bool.false_or, decide_eq_false hnotdup,
    decide_eq_false hnle, Bool.false_eq_true, ↓reduceIte, hfail, true_and]
  refine ⟨hnotdup, ?_⟩
  intro hhit
  simp [hhit]

/-- **Case 5 (Damaged file starting state)**: when `s.stopped = true`, every reservation is
refused (`false`) and leaves `s` unchanged. -/
theorem pageNonceFileStore_stopped_refuses_all (K : Nat) (writeFlushOk recordHitDisk : Nat → Bool)
    (s : PageNonceFileState) (hstop : s.stopped = true) (d n : State) :
    pageNonceFileStep K writeFlushOk recordHitDisk s d n = (false, s) := by
  simp [pageNonceFileStep, hstop]

/-- **Reload model (`rpc_bridge.js:29-30,52-62`)**:
- On a damaged file / wrong file size / duplicate disk record (`damagedOnReload = true`), reload
  produces the sticky starting state `stopped = true`.
- On a clean reload (`damagedOnReload = false`), all complete valid records in `s.diskRecords` are
  read back into `pairs` (in addition to any prior `s.pairs`), with `nonceNext` at `reloadedNext`. -/
def pageNonceFileReload (s : PageNonceFileState) (damagedOnReload : Bool)
    (reloadedNext : Nat) : PageNonceFileState :=
  if damagedOnReload then
    PageNonceFileState.damaged s.pairs s.diskRecords reloadedNext
  else
    { pairs := s.pairs ++ s.diskRecords
      diskRecords := s.diskRecords
      nonceNext := reloadedNext
      stopped := false }

/-- **Case 4 (Reload reads back a record written by a failed reservation)**:
if a failed reservation wrote a complete valid record to disk (`recordHitDisk s.nonceNext = true`),
then after a clean reload (`damagedOnReload = false`) that pair is in `pairs` and is refused as
already reserved without advancing `nonceNext`. -/
theorem pageNonceFileReload_refuses_failed_written_record
    (K : Nat) (writeFlushOk recordHitDisk : Nat → Bool)
    (s : PageNonceFileState) (d n : State) (reloadedNext : Nat)
    (hnotstop : s.stopped = false)
    (hnotdup : (d, n) ∉ s.pairs)
    (hlt : s.nonceNext < K)
    (hfail : writeFlushOk s.nonceNext = false)
    (hhit : recordHitDisk s.nonceNext = true) :
    let s1 := (pageNonceFileStep K writeFlushOk recordHitDisk s d n).2
    let sReload := pageNonceFileReload s1 false reloadedNext
    (d, n) ∈ sReload.pairs ∧
    pageNonceFileStep K writeFlushOk recordHitDisk sReload d n = (false, sReload) := by
  have hstep := pageNonceFileStore_fresh_write_fail_consumes_slot
    K writeFlushOk recordHitDisk s d n hnotstop hnotdup hlt hfail
  have hdisk : (d, n) ∈ (pageNonceFileStep K writeFlushOk recordHitDisk s d n).2.diskRecords :=
    hstep.2.2.2.2 hhit
  have hmem : (d, n) ∈ (pageNonceFileReload
      (pageNonceFileStep K writeFlushOk recordHitDisk s d n).2 false reloadedNext).pairs := by
    simp only [pageNonceFileReload, Bool.false_eq_true, ↓reduceIte, List.mem_append]
    exact Or.inr hdisk
  exact ⟨hmem, pageNonceFileStore_duplicate_refused K writeFlushOk recordHitDisk _ d n hmem⟩

/-- **Case 5 (Damaged reload fails closed)**: if a reload detects a damaged record or wrong file
size (`damagedOnReload = true`), the reloaded state is stopped and refuses every reservation. -/
theorem pageNonceFileReload_damaged_stops
    (K : Nat) (writeFlushOk recordHitDisk : Nat → Bool)
    (s : PageNonceFileState) (reloadedNext : Nat) (d n : State) :
    let sReload := pageNonceFileReload s true reloadedNext
    sReload.stopped = true ∧
    pageNonceFileStep K writeFlushOk recordHitDisk sReload d n = (false, sReload) := by
  refine ⟨rfl, ?_⟩
  exact pageNonceFileStore_stopped_refuses_all K writeFlushOk recordHitDisk _ rfl d n

/-! ## Unconditional `WalletStoreContractLive` Instance -/

/-- **`pageNonceFileStore` satisfies `WalletStoreContractLive` unconditionally** (ZERO hypotheses)
for EVERY fixed capacity `K : Nat`, EVERY secret-independent device write/flush schedule
`writeFlushOk : Nat → Bool`, and EVERY disk-persistence outcome `recordHitDisk : Nat → Bool`. -/
def pageNonceFileStore_contractLive (K : Nat) (writeFlushOk recordHitDisk : Nat → Bool) :
    WalletStoreContractLive (pageNonceFileStore K writeFlushOk recordHitDisk)
      pageNonceFileSeen pageNonceFileAvailState
      (pageNonceFileIoOk K writeFlushOk) (pageNonceFileIoNext K) where
  total := pageNonceFileStore_total K writeFlushOk recordHitDisk
  fresh_step := by
    intro s d n hfresh
    dsimp only [pageNonceFileStore_total, pageNonceFileStep, pageNonceFileIoOk,
      pageNonceFileAvailState]
    have hnotmem : (d, n) ∉ s.pairs := by
      intro hm
      apply hfresh
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(d, n), hm, rfl⟩))
    cases hs : s.stopped with
    | true => simp [hs]
    | false =>
      by_cases hcap : K ≤ s.nonceNext
      · have hnlt : ¬ (s.nonceNext < K) := by omega
        simp [hs, hnotmem, hcap, hnlt]
      · have hlt : s.nonceNext < K := by omega
        simp only [hs, Bool.false_or, decide_eq_false hnotmem, decide_eq_false hcap,
          Bool.false_eq_true, ↓reduceIte, Bool.not_false, decide_eq_true hlt, Bool.true_and]
        cases hw : writeFlushOk s.nonceNext <;> rfl
  fresh_avail := by
    intro s d n hfresh
    dsimp only [pageNonceFileStore_total, pageNonceFileStep, pageNonceFileIoNext,
      pageNonceFileAvailState]
    have hnotmem : (d, n) ∉ s.pairs := by
      intro hm
      apply hfresh
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(d, n), hm, rfl⟩))
    cases hs : s.stopped with
    | true => simp [hs]
    | false =>
      by_cases hcap : K ≤ s.nonceNext
      · simp [hs, hnotmem, hcap]
      · simp only [hs, Bool.false_or, decide_eq_false hnotmem, decide_eq_false hcap,
          Bool.false_eq_true, ↓reduceIte]
        cases hw : writeFlushOk s.nonceNext <;> rfl
  seen_mono := by
    intro s d n x hx
    dsimp only [pageNonceFileStore_total, pageNonceFileStep] at hx
    by_cases h1 : (s.stopped || decide ((d, n) ∈ s.pairs) || decide (K ≤ s.nonceNext)) = true
    · rw [if_pos h1] at hx
      exact Finset.mem_insert_of_mem hx
    · rw [if_neg h1] at hx
      by_cases h2 : writeFlushOk s.nonceNext = true
      · rw [if_pos h2] at hx
        simp only [pageNonceFileSeen, pairStoreSeen, List.map_append, List.map_cons, List.map_nil,
          List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        rcases hx with (hp | rfl) | (hd | rfl)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hd)
        · exact Finset.mem_insert_self _ _
      · rw [if_neg h2] at hx
        simp only [pageNonceFileSeen, Finset.mem_union] at hx
        rcases hx with hp | hd
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
        · by_cases hhit : recordHitDisk s.nonceNext = true
          · rw [if_pos hhit] at hd
            simp only [pairStoreSeen, List.map_append, List.map_cons, List.map_nil,
              List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hd
            rcases hd with hd' | rfl
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hd')
            · exact Finset.mem_insert_self _ _
          · rw [if_neg hhit] at hd
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hd)

end PTOP.R2L.Rel2
end
