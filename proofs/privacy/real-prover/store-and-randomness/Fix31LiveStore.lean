import FixStoreContract
import PvFinalArith

/-!
# Fix31LiveStore — Per-Reservation Store Contract (`WalletStoreContractLive`), JS OPFS Journal Model & Exact Arithmetic

Repairs Audit 31 HIGH-1 (part 2: global `ioOk : Bool` in `WalletStoreContract` cannot represent
a store whose I/O fails mid-campaign, e.g. OPFS `QuotaExceededError` or write error):

1. `WalletStoreContractLive stStore seen availState ioOk ioNext`:
   Replaces the global constant `ioOk : Bool` with a secret-independent availability state
   `availState : S → U`, per-state fresh-reservation availability `ioOk : U → Bool`, and
   deterministic transition `ioNext : U → U` on each fresh reservation attempt.
   - A reservation returns only `Bool` (never traps: `web/rpc_bridge.js:155` `try/catch`,
     `src/rpc_bridge.rs:11-12` `#[wasm_bindgen(catch)]`, `Bridge::call` lines `21-25`,
     `reserve_nonce` lines `266-267` `call(...).ok() == Some(json!(true))`).
   - On `false`, Rust `state_only_entropy.rs:618-620` returns `Err(ReusedMaskNonce)`, mapped by
     `prover.rs:297,392-397` to `Err(Error::Semantic)`, which in `prover.rs:978-981` aborts the
     call immediately before any mask derivation or proving (zero observable distinction between
     duplicate refusal and disk/quota refusal).
   - `seen_mono` allows a failed reservation to leave the nonce recorded on disk (`insert n (seen s)`
     even when `ioOk u = false`, matching `web/rpc_bridge.js:125` where `durable(...)` runs before
     `reservations.add(key)`), and `ioNext` allows sticky failure (a stopped/broken journal load
     refusing all subsequent reservations) as well as transient per-reservation failures.
2. Concrete instances (all proved with zero extra assumptions):
   - `inMemoryPairKeyStore_contractLive`: `InMemoryStateOnlyMaskNonceStore` (always available).
   - `jsOpfsJournalStore_contractLive`: pair-keyed set + OPFS append-only journal model
     (`JsOpfsState`, arbitrary per-reservation `appendOk : Nat → Bool`, optional partial-write
     recording `partialRecord : Nat → Bool`, optional sticky failure `stopOnError : Bool`),
     plus `jsOpfsJournalStore_no_reuse` and `jsOpfsJournalStore_stopped_refuses_all`.
   - `opfsOneSlotQuotaStore_contractLive`: Audit 31's exact 1-slot OPFS quota counterexample
     (`Audit31Check.lean:71`) satisfies `WalletStoreContractLive` unconditionally.
   - `walletStoreContract_toLive`: backward compatibility with any old `WalletStoreContract`.
3. Arithmetic (`fix31LiveUnroundedBound`, `arithmetic_fix31live_all`):
   Adding the named non-zero-secrets term `40 * n / 2^256` to `PvFinal.pvFinalUnroundedBound`
   remains `≤ ((q + k + n + p : Nat) : ℚ) / 2^100` for all `1 ≤ n ≤ 2^20`, `L ≤ 2^80`,
   `Qf ≤ 28430896`.

ASSUMPTION ABOUT THE JS CODE: The deployed browser page's JS nonce reserver
(`demo-solflare-browser/web/rpc_bridge.js:122-126,155`, `src/rpc_bridge.rs:11-26,266-267`,
`src/browser_payment.rs:10-13`) behaves as `jsOpfsJournalStore` (exclusive single-tab Web Lock at
`flow-worker.js:11`, faithful OPFS journal replay on page load, `try/catch` returning only
`true`/`false` to Rust).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section
namespace PTOP.R2L.Fix31Live

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding
open AspisV8R19.SourceDuplexStep
open PVSim.Prelude
open PTOP.R2L PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixChain
open PvFinal

/-! ## 1. Per-Reservation Store Contract (`WalletStoreContractLive`) -/

/-- Per-reservation privacy contract for a Rust `StateOnlyMaskNonceStore S`:
- `total`: `reserve` returns `ok (step s d n)` on every `(s, d, n)` (witness-independent by type,
  never panics or traps).
- `seen : S → Finset State`: finite set of nonces already recorded or burned in `s` (including
  partial/full journal lines written before a failed flush/reload).
- `availState : S → U`: secret-independent availability state of the backing store (e.g. remaining
  OPFS quota, reservation counter, or stopped-journal bit).
- `ioOk : U → Bool`: whether a fresh reservation succeeds in availability state `u`.
- `ioNext : U → U`: deterministic transition of `availState` on a fresh reservation attempt.
- `fresh_step`: on every fresh nonce `n ∉ seen s`, `(step s d n).1 = ioOk (availState s)`.
- `fresh_avail`: on every fresh nonce `n ∉ seen s`, `availState (step s d n).2 = ioNext (availState s)`.
- `seen_mono`: on every `(s, d, n)` (accepted, duplicate, or I/O error), `seen` grows by at most `n`.

Notice what is NOT assumed:
- A refused reservation (`ioOk u = false`) is NOT assumed to leave `s` or `seen s` unchanged:
  it may record `n` in `seen` (partial/full write before throw) and may transition `availState`
  to a sticky stopped state that refuses all subsequent reservations.
- A store need NOT refuse `(d₂, n)` when `(d₁, n)` was seen under `d₁ ≠ d₂` (pair-keyed stores
  like `inMemoryPairKeyStore` and the JS OPFS `reservations` `Set` satisfy it unconditionally). -/
structure WalletStoreContractLive {S U : Type} (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (availState : S → U)
    (ioOk : U → Bool) (ioNext : U → U) where
  total : StoreTotal stStore
  fresh_step : ∀ (s : S) (d n : State), n ∉ seen s →
    (total.step s d n).1 = ioOk (availState s)
  fresh_avail : ∀ (s : S) (d n : State), n ∉ seen s →
    availState (total.step s d n).2 = ioNext (availState s)
  seen_mono : ∀ (s : S) (d n : State),
    seen (total.step s d n).2 ⊆ insert n (seen s)

/-- Any store satisfying the legacy global-`ioOk` `WalletStoreContract` satisfies
`WalletStoreContractLive` with trivial availability state `U = Unit`. -/
def walletStoreContract_toLive {S : Type} {stStore : StateOnlyMaskNonceStore S}
    {seen : S → Finset State} {ioOk : Bool}
    (wc : WalletStoreContract stStore seen ioOk) :
    WalletStoreContractLive stStore seen (fun _ => ()) (fun _ => ioOk) (fun _ => ()) where
  total := wc.total
  fresh_step := wc.fresh_step
  fresh_avail := fun _ _ _ _ => rfl
  seen_mono := wc.seen_mono

/-! ## 2. Instance (i): `InMemoryStateOnlyMaskNonceStore` (`inMemoryPairKeyStore`) -/

/-- `inMemoryPairKeyStore` unconditionally satisfies `WalletStoreContractLive`
(always available, ZERO extra assumptions). -/
def inMemoryPairKeyStore_contractLive :
    WalletStoreContractLive inMemoryPairKeyStore pairStoreSeen
      (fun _ => ()) (fun _ => true) (fun _ => ()) :=
  walletStoreContract_toLive inMemoryPairKeyStore_contract

/-! ## 3. Instance (ii): JS OPFS Append-Only Journal Store Model (`rpc_bridge.js:122-126`) -/

/-- State of the browser page's pair-keyed OPFS journal nonce store
(`demo-solflare-browser/web/rpc_bridge.js:23-46,122-126,155`):
- `pairs`: in-memory `reservations` set of accepted `(statement, nonce)` pairs.
- `journalSeen`: nonces that have been written (fully or partially) to the OPFS journal file;
  may strictly contain `pairStoreSeen pairs` if a journal write threw after hitting disk.
- `resIdx`: number of journal append attempts performed so far.
- `stopped`: `true` if a prior write/reload error stopped the journal (after which every
  subsequent reservation fails closed with `false`). -/
structure JsOpfsState where
  pairs : Store
  journalSeen : Finset State
  resIdx : Nat
  stopped : Bool

/-- Initial empty JS OPFS journal state (fresh session, zero prior nonces, not stopped). -/
def JsOpfsState.empty : JsOpfsState :=
  { pairs := [], journalSeen := ∅, resIdx := 0, stopped := false }

/-- Finite set of all nonces either accepted in memory or written (fully/partially) to disk. -/
def jsOpfsSeen (s : JsOpfsState) : Finset State :=
  pairStoreSeen s.pairs ∪ s.journalSeen

theorem jsOpfsSeen_empty : jsOpfsSeen JsOpfsState.empty = ∅ := by
  simp [jsOpfsSeen, JsOpfsState.empty, pairStoreSeen]

theorem jsOpfsSeen_card_le (s : JsOpfsState) :
    (jsOpfsSeen s).card ≤ s.pairs.length + s.journalSeen.card := by
  calc (jsOpfsSeen s).card
      ≤ (pairStoreSeen s.pairs).card + s.journalSeen.card := Finset.card_union_le _ _
    _ ≤ s.pairs.length + s.journalSeen.card := Nat.add_le_add_right (pairStoreSeen_card_le _) _

/-- Secret-independent availability state of `JsOpfsState`: `(resIdx, stopped)`. -/
def jsOpfsAvailState (s : JsOpfsState) : Nat × Bool :=
  (s.resIdx, s.stopped)

/-- Per-reservation I/O availability of `JsOpfsState` under environment schedule `appendOk`. -/
def jsOpfsIoOk (appendOk : Nat → Bool) (u : Nat × Bool) : Bool :=
  !u.2 && appendOk u.1

/-- Deterministic transition of `(resIdx, stopped)` on a fresh reservation attempt. -/
def jsOpfsIoNext (appendOk : Nat → Bool) (stopOnError : Bool) (u : Nat × Bool) : Nat × Bool :=
  if u.2 then (u.1, true)
  else (u.1 + 1, if appendOk u.1 then false else stopOnError)

/-- Deterministic step of the JS OPFS journal store (`rpc_bridge.js:122-126,155`):
1. If `s.stopped` (stopped load / corrupted journal) or `(d, n) ∈ s.pairs` (duplicate),
   returns `(false, s)`.
2. Otherwise calls `durable({kind:'nonce', statement:d, nonce:n})`:
   - If `appendOk s.resIdx = true`: appends `(d, n)` to `pairs`, records `n` in `journalSeen`,
     increments `resIdx`, returns `true`.
   - If `appendOk s.resIdx = false` (quota / write / flush error caught by `rpc_bridge.js:155`):
     leaves `pairs` unchanged, optionally records `n` in `journalSeen` if `partialRecord s.resIdx`
     (partial/full write reached disk before throwing), increments `resIdx`, sets `stopped :=
     stopOnError`, and returns `false`. -/
def jsOpfsStep (appendOk partialRecord : Nat → Bool) (stopOnError : Bool)
    (s : JsOpfsState) (d n : State) : Bool × JsOpfsState :=
  if s.stopped || decide ((d, n) ∈ s.pairs) then
    (false, s)
  else if appendOk s.resIdx then
    (true,
      { pairs := s.pairs ++ [(d, n)]
        journalSeen := insert n s.journalSeen
        resIdx := s.resIdx + 1
        stopped := false })
  else
    (false,
      { pairs := s.pairs
        journalSeen := if partialRecord s.resIdx then insert n s.journalSeen else s.journalSeen
        resIdx := s.resIdx + 1
        stopped := stopOnError })

/-- Rust `StateOnlyMaskNonceStore` model of the browser page's `Reserver` + `rpc_bridge.js:122-126`. -/
def jsOpfsJournalStore (appendOk partialRecord : Nat → Bool) (stopOnError : Bool) :
    StateOnlyMaskNonceStore JsOpfsState where
  reserve := fun s digest nonce =>
    ok (jsOpfsStep appendOk partialRecord stopOnError s (stateOfArray32 digest) (stateOfArray32 nonce))

def jsOpfsJournalStore_total (appendOk partialRecord : Nat → Bool) (stopOnError : Bool) :
    StoreTotal (jsOpfsJournalStore appendOk partialRecord stopOnError) where
  step := jsOpfsStep appendOk partialRecord stopOnError
  spec := by
    intro s d n
    simp only [jsOpfsJournalStore, stateOfArray32_sourceState]

/-- **No-reuse property** of `jsOpfsJournalStore`: any `(d, n)` already accepted in `s.pairs`
is unconditionally refused (`false`). -/
theorem jsOpfsJournalStore_no_reuse (appendOk partialRecord : Nat → Bool) (stopOnError : Bool)
    (s : JsOpfsState) (d n : State) (hmem : (d, n) ∈ s.pairs) :
    jsOpfsStep appendOk partialRecord stopOnError s d n = (false, s) := by
  simp [jsOpfsStep, hmem]

/-- **Stopped-load fail-closed property** of `jsOpfsJournalStore`: once `s.stopped = true`,
every subsequent reservation is refused (`false`) and leaves the store stopped. -/
theorem jsOpfsJournalStore_stopped_refuses_all (appendOk partialRecord : Nat → Bool)
    (stopOnError : Bool) (s : JsOpfsState) (hstop : s.stopped = true) (d n : State) :
    jsOpfsStep appendOk partialRecord stopOnError s d n = (false, s) := by
  simp [jsOpfsStep, hstop]

/-- **`jsOpfsJournalStore` satisfies `WalletStoreContractLive` unconditionally** for EVERY
per-reservation availability schedule `appendOk`, EVERY partial-write policy `partialRecord`,
and EVERY sticky-stop setting `stopOnError` (ZERO extra assumptions). -/
def jsOpfsJournalStore_contractLive (appendOk partialRecord : Nat → Bool) (stopOnError : Bool) :
    WalletStoreContractLive (jsOpfsJournalStore appendOk partialRecord stopOnError)
      jsOpfsSeen jsOpfsAvailState (jsOpfsIoOk appendOk) (jsOpfsIoNext appendOk stopOnError) where
  total := jsOpfsJournalStore_total appendOk partialRecord stopOnError
  fresh_step := by
    intro s d n hfresh
    dsimp only [jsOpfsJournalStore_total, jsOpfsStep, jsOpfsIoOk, jsOpfsAvailState]
    have hnotmem : (d, n) ∉ s.pairs := by
      intro hm
      apply hfresh
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(d, n), hm, rfl⟩))
    cases hs : s.stopped with
    | true => simp [hs]
    | false =>
      simp only [hs, Bool.false_or, decide_eq_false hnotmem, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, Bool.true_and]
      cases ha : appendOk s.resIdx <;> rfl
  fresh_avail := by
    intro s d n hfresh
    dsimp only [jsOpfsJournalStore_total, jsOpfsStep, jsOpfsIoNext, jsOpfsAvailState]
    have hnotmem : (d, n) ∉ s.pairs := by
      intro hm
      apply hfresh
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(d, n), hm, rfl⟩))
    cases hs : s.stopped with
    | true => simp [hs]
    | false =>
      simp only [hs, Bool.false_or, decide_eq_false hnotmem, Bool.false_eq_true, ↓reduceIte]
      cases ha : appendOk s.resIdx <;> rfl
  seen_mono := by
    intro s d n x hx
    dsimp only [jsOpfsJournalStore_total, jsOpfsStep] at hx
    by_cases h1 : (s.stopped || decide ((d, n) ∈ s.pairs)) = true
    · rw [if_pos h1] at hx
      exact Finset.mem_insert_of_mem hx
    · rw [if_neg h1] at hx
      by_cases h2 : appendOk s.resIdx = true
      · rw [if_pos h2] at hx
        simp only [jsOpfsSeen, pairStoreSeen, List.map_append, List.map_cons, List.map_nil,
          List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        rcases hx with (hp | rfl) | (rfl | hj)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)
      · rw [if_neg h2] at hx
        simp only [jsOpfsSeen, Finset.mem_union] at hx
        rcases hx with hp | hj
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
        · by_cases hpr : partialRecord s.resIdx = true
          · rw [if_pos hpr] at hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hj')
          · rw [if_neg hpr] at hj
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)

/-! ## 4. Instance (iii): Audit 31's 1-Slot OPFS Quota Counterexample Satisfies `WalletStoreContractLive` -/

/-- Exact copy of Audit 31's 1-slot OPFS quota store (`Audit31Check.lean:71`):
accepts the first fresh `(statement, nonce)` pair and refuses all subsequent reservations. -/
def opfsOneSlotQuotaStore :
    StateOnlyMaskNonceStore (Option (Array U8 32#usize × Array U8 32#usize)) where
  reserve := fun st digest nonce =>
    match st with
    | none => ok (true, some (digest, nonce))
    | some p => ok (false, some p)

def opfsOneSlotSeen : Option (Array U8 32#usize × Array U8 32#usize) → Finset State
  | none => ∅
  | some p => {stateOfArray32 p.2}

def opfsOneSlotQuotaStore_total : StoreTotal opfsOneSlotQuotaStore where
  step := fun st d n =>
    match st with
    | none => (true, some (sourceState d, sourceState n))
    | some p => (false, some p)
  spec := by
    intro st d n
    cases st <;> rfl

/-- Audit 31's exact counterexample `opfsOneSlotQuotaStore` (which violates legacy
`WalletStoreContract` for every `ioOk : Bool`) unconditionally satisfies
`WalletStoreContractLive`! -/
def opfsOneSlotQuotaStore_contractLive :
    WalletStoreContractLive opfsOneSlotQuotaStore opfsOneSlotSeen
      Option.isNone id (fun _ => false) where
  total := opfsOneSlotQuotaStore_total
  fresh_step := by
    intro st d n _
    cases st <;> rfl
  fresh_avail := by
    intro st d n _
    cases st <;> rfl
  seen_mono := by
    intro st d n x hx
    cases st with
    | none =>
      simp only [opfsOneSlotQuotaStore_total, opfsOneSlotSeen, stateOfArray32_sourceState,
        Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_insert_self _ _
    | some p =>
      exact Finset.mem_insert_of_mem hx

/-! ## 5. Exact Rational Arithmetic (Absorbing Named `40 * n / 2^256` Non-Zero-Secrets Term) -/

/-- Named extra term for the non-zero-nonce + non-zero-first-entropy-slot conditioning
used to track exact per-reservation availability state:
- `8 * n / 2^256` from including `zeroState` in the forbidden initial nonce set `B'`,
- `32 * n / 2^256 = 2 * (16 * n / 2^256)` from conditioning on non-zero first private tape slot
  in both real and ideal worlds. -/
def nonZeroSecretsExtra (n : Nat) : ℚ :=
  40 * (n : ℚ) / (2 : ℚ) ^ 256

/-- Full combined unrounded privacy bound for `Fix31Live`: `PvFinal.pvFinalUnroundedBound`
plus the named `nonZeroSecretsExtra n = 40 * n / 2^256` term. -/
def fix31LiveUnroundedBound (q k n p L Qf : Nat) : ℚ :=
  PvFinal.pvFinalUnroundedBound q k n p L Qf + nonZeroSecretsExtra n

/-- Exact rational theorem: `fix31LiveUnroundedBound q k n p L Qf` STILL fits strictly inside
the unchanged headline bound `((q + k + n + p : Nat) : ℚ) / 2^100` for ALL `q, k, p`,
`1 ≤ n ≤ 2^20`, `L ≤ 2^80`, and `Qf ≤ 28430896` (including `pubFinishQueries = 1526`). -/
theorem arithmetic_fix31live_all (q k n p L Qf : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hL : L ≤ 2 ^ 80) (hQf : Qf ≤ 28430896) :
    fix31LiveUnroundedBound q k n p L Qf ≤ ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 := by
  unfold fix31LiveUnroundedBound nonZeroSecretsExtra PvFinal.pvFinalUnroundedBound
  rw [unroundedAllSlotsBound_post_eq]
  have hphase : (ManySpend.CampOwn.phase (q + n * Qf) k n p : ℚ) =
      (q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + (28423216 + (Qf : ℚ)) * (n : ℚ) := by
    rw [ManySpend.Quick.AllSlots.phase_cast_eq]
    push_cast
    ring
  rw [hphase]
  set B : ℚ := (q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + (28423216 + (Qf : ℚ)) * (n : ℚ)
  set T : ℚ := (q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + (28424653 + (Qf : ℚ)) * (n : ℚ) + 1
  set W : ℚ := (ManySpend.CampOwn.work q k n p : ℚ)
  have hW : (n : ℚ) ≤ W := by
    dsimp only [W]
    exact_mod_cast (show n ≤ ManySpend.CampOwn.work q k n p by unfold ManySpend.CampOwn.work; omega)
  have hW1 : (1 : ℚ) ≤ W := (by exact_mod_cast hn1 : (1 : ℚ) ≤ n).trans hW
  have hQfQ : (Qf : ℚ) ≤ 28430896 := by exact_mod_cast hQf
  have hB : B ≤ 56854112 * W := by
    dsimp only [B, W, ManySpend.CampOwn.work]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p]
  have hT : T ≤ 56855550 * W := by
    dsimp only [T, W, ManySpend.CampOwn.work]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p,
      show (1 : ℚ) ≤ n by exact_mod_cast hn1]
  have hfresh := PvFinal.uploadFreshExtra_le_parts B n L hn
  have hL0 : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hLeff : max L 1 ≤ 2 ^ 80 := max_le hL (by norm_num)
  have hbase1 := bound_plus_extra_plus_uploadKeys_le
    (n : ℚ) ((n - 1 : Nat) : ℚ) B T ((max L 1 : Nat) : ℚ) W n rfl
    hn0 (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1)
    (Nat.cast_nonneg _) (by exact_mod_cast hLeff)
    hW hW1 (by positivity) hB (by positivity) hT
  have hbound_diff1 : ManySpend.CampOwn.bound (n : ℚ) ((n - 1 : Nat) : ℚ) B T ((max L 1 : Nat) : ℚ) -
      ManySpend.CampOwn.bound (n : ℚ) ((n - 1 : Nat) : ℚ) B T 0 =
      96 * (n : ℚ) * ((max L 1 : Nat) : ℚ) / 2 ^ 190 := by
    unfold ManySpend.CampOwn.bound
    ring
  have hmaxL : (L : ℚ) ≤ ((max L 1 : Nat) : ℚ) := by exact_mod_cast le_max_left L 1
  have hmax1 : (1 : ℚ) ≤ ((max L 1 : Nat) : ℚ) := by exact_mod_cast le_max_right L 1
  have hcmp : 8 * (n : ℚ) * (L : ℚ) / (2 : ℚ) ^ 256 + (n : ℚ) / (2 : ℚ) ^ 231 +
      40 * (n : ℚ) / (2 : ℚ) ^ 256 ≤
      96 * (n : ℚ) * ((max L 1 : Nat) : ℚ) / 2 ^ 190 + 28 * (n : ℚ) / (2 : ℚ) ^ 256 := by
    have h1 : 8 * (n : ℚ) * (L : ℚ) / (2 : ℚ) ^ 256 ≤
        48 * (n : ℚ) * ((max L 1 : Nat) : ℚ) / 2 ^ 190 := by
      have hm : (n : ℚ) * (L : ℚ) ≤ (n : ℚ) * ((max L 1 : Nat) : ℚ) :=
        mul_le_mul_of_nonneg_left hmaxL hn0
      have hnn1 : 0 ≤ (n : ℚ) * (L : ℚ) := mul_nonneg hn0 hL0
      norm_num at hm ⊢
      linarith
    have h2 : (n : ℚ) / (2 : ℚ) ^ 231 + 40 * (n : ℚ) / (2 : ℚ) ^ 256 ≤
        48 * (n : ℚ) * ((max L 1 : Nat) : ℚ) / 2 ^ 190 := by
      have hm : (n : ℚ) ≤ (n : ℚ) * ((max L 1 : Nat) : ℚ) :=
        le_mul_of_one_le_right hn0 hmax1
      norm_num at hm ⊢
      linarith
    have h3 : (0 : ℚ) ≤ 28 * (n : ℚ) / (2 : ℚ) ^ 256 := by positivity
    linarith
  have hup_eq : uploadKeysExtra B n =
      B * (8 * (n : ℚ)) / (2 : ℚ) ^ 192 +
      (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 +
      28 * (n : ℚ) / (2 : ℚ) ^ 256 := rfl
  change ManySpend.CampOwn.bound _ _ _ _ _ + _ + _ + _ ≤ W / 2 ^ 100
  linarith

theorem arithmetic_fix31live_pubFinish (q k n p L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hL : L ≤ 2 ^ 80) :
    fix31LiveUnroundedBound q k n p L PvFinal.pubFinishQueries ≤
      ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 :=
  arithmetic_fix31live_all q k n p L PvFinal.pubFinishQueries hn1 hn hL (by decide)

#print axioms inMemoryPairKeyStore_contractLive
#print axioms jsOpfsJournalStore_contractLive
#print axioms jsOpfsJournalStore_no_reuse
#print axioms jsOpfsJournalStore_stopped_refuses_all
#print axioms opfsOneSlotQuotaStore_contractLive
#print axioms arithmetic_fix31live_pubFinish

end PTOP.R2L.Fix31Live
end
