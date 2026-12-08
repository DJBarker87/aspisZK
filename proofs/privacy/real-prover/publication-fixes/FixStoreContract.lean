import R2LEffectsLedger
import R2LEffectsStoreOutcomes
import R2LAsm3PerCall
import R2LPAllArith

/-!
# FixStoreContract — Generalized Nonce-Store Contracts, Both Rust Stores, MED-2 & Tightened Bound

Addresses Audit 28 HIGH-3 and MED-2:
1. `StoreTotal`: weakest operational contract for a Rust `StateOnlyMaskNonceStore S` under which
   per-call equality (`FixStorePerCall`) holds (no `hres_agree`, arbitrary state type `S`,
   allows `(digest, nonce)` pair-keying, I/O-error refusals on fresh nonces, and state mutation /
   burned partial files on refusal; witness independence holds by type).
2. `WalletStoreContract`: weakest privacy store contract (`StoreTotal` + finite burned/seen set
   `seen : S → Finset State` + witness-independent fresh-nonce I/O flag `ioOk : Bool`).
3. `inMemoryPairKeyStore` (matching Rust `InMemoryStateOnlyMaskNonceStore`,
   `crates/aspis-prover/src/state_only_hiding.rs:66-75`, keyed by `(statement_digest, mask_nonce)`):
   PROVED unconditionally to satisfy `StoreTotal` and `WalletStoreContract ... true`.
4. Emitted `NonceLedger<F>` (`NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore`,
   `client-default/ProverAspis/Funs.lean:11663`, `state_only_entropy.rs:1312-1413`):
   PROVED directly on the emitted code under explicit HW-SPEC E2 filesystem clauses
   (`LedgerE2Clauses`) to satisfy `StoreTotal`, `WalletStoreContract` (both `ioOk = true` healthy
   runs and `ioOk = false` I/O-failure runs with partial burned files & `last_error`), and E2
   no-reuse (`nonceLedger_no_reuse_of_e2`). Exhibited on both a healthy FS (`healthyLedgerFs`)
   and a fallible partial-file-burning FS (`fallibleLedgerFs`).
5. MED-2 counterexample (`dupRejected_not_keysProduct55`): any symmetric law with duplicate-key
   rejection (`upload.rs:66`) cannot satisfy `KeysProduct55.prod`.
6. `arithmetic_allSlots_with_store`: absorbs the extra fresh-nonce collision + duplicate-abort
   mass `(8 * n * L + 56 * n^2) / 2^190` inside the unchanged headline bound
   `((q + k + n + p : Nat) : ℚ) / 2^100` for `1 ≤ n ≤ 2^20`, `L ≤ 2^80`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

noncomputable section
namespace PTOP.R2L.FixStore

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep
open PVSim.Prelude PTOP.R2L PTOP.R2L.Asm PTOP.R2L.Asm3
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open ManySpend.CampOwn ManySpend.Quick.AllSlots

/-! ## 1. Weakest Operational & Privacy Store Contracts -/

/-- Weakest operational contract for a Rust `StateOnlyMaskNonceStore S`:
`reserve` returns `ok (step s digest nonce)` on every `(s, digest, nonce)` (never panics or
diverges). Witness independence holds by type: `step` takes only `(s, digest, nonce)`. -/
structure StoreTotal {S : Type} (stStore : StateOnlyMaskNonceStore S) where
  step : S → State → State → Bool × S
  spec : ∀ (s : S) (digest nonce : State),
    stStore.reserve s (sourceState digest) (sourceState nonce) = ok (step s digest nonce)

/-- Weakest privacy store contract for a Rust `StateOnlyMaskNonceStore S`:
- `total`: `reserve` returns `ok (step s d n)` on every `(s, d, n)` (witness-independent by type).
- `seen : S → Finset State`: finite set of nonces already recorded or burned in `s`
  (including partial files left by failed writes/syncs).
- `ioOk : Bool`: public witness-independent I/O availability for fresh nonces
  (`true` = fresh nonces accepted; `false` = fresh nonces refused by an I/O error).
- `fresh_step`: on every fresh nonce `n ∉ seen s`, `(step s d n).1 = ioOk`.
- `seen_mono`: on every `(s, d, n)` (including duplicates and I/O failures), `seen` grows by
  at most `n`.

Notice what is NOT required:
- `S` need not be `PVSim.Prelude.Store`.
- `reserve` need NOT refuse `(d₂, n)` when `(d₁, n)` was seen under a different digest `d₁ ≠ d₂`
  (so `InMemoryStateOnlyMaskNonceStore` satisfies it unconditionally).
- `reserve` MAY refuse fresh nonces on I/O errors (`ioOk = false`) and MAY mutate state on
  refusal (leaving partial burned files and setting `last_error`, as `NonceLedger<StdFs>` does). -/
structure WalletStoreContract {S : Type} (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (ioOk : Bool) where
  total : StoreTotal stStore
  fresh_step : ∀ (s : S) (d n : State), n ∉ seen s →
    (total.step s d n).1 = ioOk
  seen_mono : ∀ (s : S) (d n : State),
    seen (total.step s d n).2 ⊆ insert n (seen s)

/-! ## 2. Rust `InMemoryStateOnlyMaskNonceStore` (Keyed by `(digest, nonce)`) -/

/-- Exact model of Rust `InMemoryStateOnlyMaskNonceStore`
(`crates/aspis-prover/src/state_only_hiding.rs:66-75`): keys on the pair
`(statement_digest, mask_nonce)` rather than `mask_nonce` alone. -/
def inMemoryPairKeyStore : StateOnlyMaskNonceStore Store :=
  { reserve := fun store digest nonce =>
      let d := stateOfArray32 digest
      let n := stateOfArray32 nonce
      if (d, n) ∈ store then ok (false, store)
      else ok (true, store ++ [(d, n)]) }

/-- Set of nonces appearing in any pair stored in `store`. -/
def pairStoreSeen (store : Store) : Finset State :=
  (store.map Prod.snd).toFinset

theorem pairStoreSeen_card_le (store : Store) :
    (pairStoreSeen store).card ≤ store.length := by
  calc (pairStoreSeen store).card
      ≤ (store.map Prod.snd).length := List.toFinset_card_le _
    _ = store.length := List.length_map _

/-- `inMemoryPairKeyStore` unconditionally satisfies `StoreTotal`. -/
def inMemoryPairKeyStore_total : StoreTotal inMemoryPairKeyStore where
  step := fun s d n => if (d, n) ∈ s then (false, s) else (true, s ++ [(d, n)])
  spec := by
    intro s d n
    simp only [inMemoryPairKeyStore, stateOfArray32_sourceState]
    split <;> rfl

/-- `inMemoryPairKeyStore` unconditionally satisfies `WalletStoreContract ... true`
(ZERO extra hypotheses), even though it violates `hres_agree`. -/
def inMemoryPairKeyStore_contract :
    WalletStoreContract inMemoryPairKeyStore pairStoreSeen true where
  total := inMemoryPairKeyStore_total
  fresh_step := by
    intro s d n hfresh
    dsimp only [inMemoryPairKeyStore_total]
    have hnotmem : (d, n) ∉ s := by
      intro hmem
      apply hfresh
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(d, n), hmem, rfl⟩)
    simp [hnotmem]
  seen_mono := by
    intro s d n x hx
    dsimp only [inMemoryPairKeyStore_total] at hx
    split at hx
    · exact Finset.mem_insert_of_mem hx
    · simp only [pairStoreSeen, List.map_append, List.map_cons, List.map_nil,
        List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with hx | rfl
      · exact Finset.mem_insert_of_mem hx
      · exact Finset.mem_insert_self _ _

/-! ## 3. Emitted `NonceLedger<F>` under Explicit HW-SPEC E2 Filesystem Clauses -/

/-- 69-byte reservation filename type (`64` hex chars of SHA-256 + `".used"`). -/
abbrev Name69 := Array U8 69#usize

/-- Explicit HW-SPEC E2 filesystem clauses on an abstract `fs : NonceLedgerFs F File Err Kind`,
stating precisely what `NonceLedger<F>::reserve` relies on:
- `resName_ok`: emitted `reservation_name` returns `ok fn` on every 32-byte nonce.
- `create_total`, `already_exists_total`, `write_total`, `sync_file_total`, `sync_dir_total`,
  `error_kind_total`: the `NonceLedgerFs` callbacks return `ok _` (no panic/divergence).
- `e2_no_overwrite`: HW-SPEC E2 no-reuse / exclusive directory — if `fn ∈ fsNames f`, then
  `create_new f fn mode` returns `Err e` with `already_exists e = ok true` and `fsNames` unchanged.
- `e2_create_mono`: `create_new f fn mode` adds at most `fn` to `fsNames`; on `Ok file`,
  `fn ∈ fsNames f'`.
- `e2_write_mono`, `e2_sync_file_mono`, `e2_sync_dir_mono`: HW-SPEC E2 no-removal/no-truncation —
  writes and syncs never remove any filename (partial burned files stay in `fsNames` on error!).
- `e2_fresh_io`: on a fresh filename `fn ∉ fsNames f`, `ioOk = true` means create + 3 writes +
  both syncs succeed (`Ok true`), while `ioOk = false` means an I/O error occurs (`Err e` from
  non-duplicate `create_new` or from `write_all` / `sync_file` / `sync_dir`, leaving any
  created partial file burned in `fsNames`).
- `resName_fresh`: collision-freeness of `reservation_name` (separate SHA-256) with respect to
  the tracked nonce set `fsSeen f`: `n ∉ fsSeen f → fn ∉ fsNames f`, and `fsSeen` is pulled back
  from `fsNames` monotonically. -/
structure LedgerE2Clauses {F File Err Kind : Type}
    (fs : NonceLedgerFs F File Err Kind)
    (fsNames : F → Finset Name69)
    (fsSeen : F → Finset State)
    (ioOk : Bool) : Prop where
  resName_ok : ∀ n : Array U8 32#usize, ∃ fn, reservation_name n = ok fn
  create_total : ∀ f fn mode, ∃ r f', fs.create_new f fn mode = ok (r, f')
  already_exists_total : ∀ e, ∃ b, fs.already_exists e = ok b
  write_total : ∀ f file s, ∃ r f' file', fs.write_all f file s = ok (r, f', file')
  sync_file_total : ∀ f file, ∃ r f', fs.sync_file f file = ok (r, f')
  sync_dir_total : ∀ f, ∃ r f', fs.sync_dir f = ok (r, f')
  error_kind_total : ∀ e, ∃ k, fs.error_kind e = ok k
  -- HW-SPEC E2 no-reuse & monotonic burn (including partial files)
  e2_no_overwrite : ∀ f fn mode r f',
    fn ∈ fsNames f →
    fs.create_new f fn mode = ok (r, f') →
    ∃ e, r = .Err e ∧ fs.already_exists e = ok true ∧ fsNames f' = fsNames f
  e2_create_mono : ∀ f fn mode r f',
    fs.create_new f fn mode = ok (r, f') →
    fsNames f ⊆ fsNames f' ∧ fsNames f' ⊆ insert fn (fsNames f) ∧
    (∀ file, r = .Ok file → fn ∈ fsNames f')
  e2_write_mono : ∀ f file s r f' file',
    fs.write_all f file s = ok (r, f', file') →
    fsNames f' = fsNames f
  e2_sync_file_mono : ∀ f file r f',
    fs.sync_file f file = ok (r, f') →
    fsNames f' = fsNames f
  e2_sync_dir_mono : ∀ f r f',
    fs.sync_dir f = ok (r, f') →
    fsNames f' = fsNames f
  -- Connection between `fsNames` (SHA-256 filenames) and `fsSeen` (32-byte nonces)
  seen_of_names : ∀ (f f' : F) (n : State) (fn : Name69),
    reservation_name (sourceState n) = ok fn →
    fsNames f' ⊆ insert fn (fsNames f) →
    fsSeen f' ⊆ insert n (fsSeen f)
  fresh_name : ∀ (f : F) (n : State) (fn : Name69),
    n ∉ fsSeen f →
    reservation_name (sourceState n) = ok fn →
    fn ∉ fsNames f
  -- Witness-independent fresh-nonce I/O outcome (`ioOk = true` succeeds, `ioOk = false` fails with I/O err)
  e2_fresh_io : ∀ (f : F) (d n : State) (fn : Name69),
    reservation_name (sourceState n) = ok fn →
    fn ∉ fsNames f →
    if ioOk then
      ∃ file f1 f2,
        fs.create_new f fn RESERVATION_FILE_MODE = ok (.Ok file, f1) ∧
        ledgerWriteSync fs f1 file
          [Array.to_slice RESERVATION_MAGIC, Array.to_slice (sourceState d),
           Array.to_slice (sourceState n)] = ok (.Ok (), f2)
    else
      ∃ e f',
        ledgerReservation fs f (sourceState d) (sourceState n) = ok (.Err e, f')

private theorem ledgerWriteSync_total {F File Err Kind : Type}
    (fs : NonceLedgerFs F File Err Kind)
    (hw : ∀ f file s, ∃ r f' file', fs.write_all f file s = ok (r, f', file'))
    (hsf : ∀ f file, ∃ r f', fs.sync_file f file = ok (r, f'))
    (hsd : ∀ f, ∃ r f', fs.sync_dir f = ok (r, f')) :
    ∀ (chunks : List (Slice U8)) (f : F) (file : File),
      ∃ r f', ledgerWriteSync fs f file chunks = ok (r, f') := by
  intro chunks
  induction chunks with
  | nil =>
    intro f file
    obtain ⟨r1, f1, h1⟩ := hsf f file
    cases r1 with
    | Err e => exact ⟨.Err e, f1, by simp [ledgerWriteSync, h1]⟩
    | Ok u =>
      obtain ⟨r2, f2, h2⟩ := hsd f1
      exact ⟨r2, f2, by simp [ledgerWriteSync, h1, h2]⟩
  | cons s rest ih =>
    intro f file
    obtain ⟨r1, f1, file1, h1⟩ := hw f file s
    cases r1 with
    | Err e => exact ⟨.Err e, f1, by simp [ledgerWriteSync, h1]⟩
    | Ok u =>
      obtain ⟨r2, f2, h2⟩ := ih f1 file1
      exact ⟨r2, f2, by simp [ledgerWriteSync, h1, h2]⟩

private theorem ledgerWriteSync_names_eq {F File Err Kind : Type}
    (fs : NonceLedgerFs F File Err Kind) (fsNames : F → Finset (Name69))
    (hw : ∀ f file s r f' file', fs.write_all f file s = ok (r, f', file') → fsNames f' = fsNames f)
    (hsf : ∀ f file r f', fs.sync_file f file = ok (r, f') → fsNames f' = fsNames f)
    (hsd : ∀ f r f', fs.sync_dir f = ok (r, f') → fsNames f' = fsNames f) :
    ∀ (chunks : List (Slice U8)) (f : F) (file : File) (r : core.result.Result Unit Err) (f' : F),
      ledgerWriteSync fs f file chunks = ok (r, f') →
      fsNames f' = fsNames f := by
  intro chunks
  induction chunks with
  | nil =>
    intro f file r f' h
    simp only [ledgerWriteSync] at h
    obtain ⟨⟨r1, f1⟩, h1, h2⟩ := (ledger_bind_ok_iff _ _ _).mp h
    have hEq1 := hsf f file r1 f1 h1
    cases r1 with
    | Err e =>
      simp only [Aeneas.Std.uncurry] at h2
      have hf : f1 = f' := (Prod.mk.inj (Result.ok_injective h2)).2
      rw [← hf, hEq1]
    | Ok u =>
      simp only [Aeneas.Std.uncurry] at h2
      exact (hsd f1 r f' h2).trans hEq1
  | cons s rest ih =>
    intro f file r f' h
    simp only [ledgerWriteSync] at h
    obtain ⟨⟨r1, f1, file1⟩, h1, h2⟩ := (ledger_bind_ok_iff _ _ _).mp h
    have hEq1 := hw f file s r1 f1 file1 h1
    cases r1 with
    | Err e =>
      simp only [Aeneas.Std.uncurry] at h2
      have hf : f1 = f' := (Prod.mk.inj (Result.ok_injective h2)).2
      rw [← hf, hEq1]
    | Ok u =>
      simp only [Aeneas.Std.uncurry] at h2
      exact (ih f1 file1 r f' h2).trans hEq1

private theorem ledgerReservation_total {F File Err Kind : Type}
    (fs : NonceLedgerFs F File Err Kind)
    (fsNames : F → Finset (Name69))
    (fsSeen : F → Finset State) (ioOk : Bool)
    (hE2 : LedgerE2Clauses fs fsNames fsSeen ioOk)
    (f : F) (d n : Array U8 32#usize) :
    ∃ r f', ledgerReservation fs f d n = ok (r, f') := by
  obtain ⟨fn, hfn⟩ := hE2.resName_ok n
  obtain ⟨cr, f1, hcr⟩ := hE2.create_total f fn RESERVATION_FILE_MODE
  cases cr with
  | Err e =>
    obtain ⟨dup, hdup⟩ := hE2.already_exists_total e
    exact ⟨if dup then .Ok false else .Err e, f1,
      by simp [ledgerReservation, hfn, hcr, hdup]⟩
  | Ok file =>
    obtain ⟨rwRes, f2, hrw⟩ := ledgerWriteSync_total fs hE2.write_total hE2.sync_file_total
      hE2.sync_dir_total [Array.to_slice RESERVATION_MAGIC, Array.to_slice d, Array.to_slice n] f1 file
    cases rwRes with
    | Ok u => exact ⟨.Ok true, f2, by simp [ledgerReservation, hfn, hcr, hrw]⟩
    | Err e => exact ⟨.Err e, f2, by simp [ledgerReservation, hfn, hcr, hrw]⟩

private theorem ledgerReservation_names_mono {F File Err Kind : Type}
    (fs : NonceLedgerFs F File Err Kind)
    (fsNames : F → Finset (Name69))
    (fsSeen : F → Finset State) (ioOk : Bool)
    (hE2 : LedgerE2Clauses fs fsNames fsSeen ioOk)
    (f f' : F) (d n : Array U8 32#usize) (fn : Name69)
    (hfn : reservation_name n = ok fn)
    (r : core.result.Result Bool Err)
    (hres : ledgerReservation fs f d n = ok (r, f')) :
    fsNames f ⊆ fsNames f' ∧ fsNames f' ⊆ insert fn (fsNames f) := by
  simp only [ledgerReservation, hfn, bind_ok] at hres
  obtain ⟨⟨cr, f1⟩, hcr, hrest⟩ := (ledger_bind_ok_iff _ _ _).mp hres
  have hm := hE2.e2_create_mono f fn RESERVATION_FILE_MODE cr f1 hcr
  cases cr with
  | Err e =>
    simp only [Aeneas.Std.uncurry] at hrest
    obtain ⟨dup, _, hok⟩ := (ledger_bind_ok_iff _ _ _).mp hrest
    have hf : f1 = f' := (Prod.mk.inj (Result.ok_injective hok)).2
    rw [← hf]
    exact ⟨hm.1, hm.2.1⟩
  | Ok file =>
    simp only [Aeneas.Std.uncurry] at hrest
    obtain ⟨⟨rwRes, f2⟩, hrw, hok⟩ := (ledger_bind_ok_iff _ _ _).mp hrest
    have hf : f2 = f' := (Prod.mk.inj (Result.ok_injective hok)).2
    have hEq := ledgerWriteSync_names_eq fs fsNames hE2.e2_write_mono hE2.e2_sync_file_mono
      hE2.e2_sync_dir_mono _ f1 file rwRes f2 hrw
    rw [← hf, hEq]
    exact ⟨hm.1, hm.2.1⟩

/-- **Emitted `NonceLedger<F>` satisfies `StoreTotal`** under explicit `LedgerE2Clauses`. -/
def nonceLedger_total {F File Err Kind : Type}
    (fs : NonceLedgerFs F File Err Kind)
    (fsNames : F → Finset (Name69))
    (fsSeen : F → Finset State) (ioOk : Bool)
    (hE2 : LedgerE2Clauses fs fsNames fsSeen ioOk) :
    StoreTotal (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fs) :=
  let hEx : ∀ (s : NonceLedger F File Err Kind) (d n : State),
      ∃ p : Bool × NonceLedger F File Err Kind,
        (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fs).reserve
          s (sourceState d) (sourceState n) = ok p := by
    intro s d n
    change ∃ p, NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
      fs s (sourceState d) (sourceState n) = ok p
    rw [ledger_store_adapter]
    obtain ⟨r, f', hr⟩ := ledgerReservation_total fs fsNames fsSeen ioOk hE2 s.fs (sourceState d) (sourceState n)
    cases r with
    | Ok b => exact ⟨(b, { fs := f', last_error := none }), by simp [hr]⟩
    | Err e =>
      obtain ⟨k, hk⟩ := hE2.error_kind_total e
      exact ⟨(false, { fs := f', last_error := some k }), by simp [hr, hk]⟩
  { step := fun s d n => Classical.choose (hEx s d n)
    spec := fun s d n => Classical.choose_spec (hEx s d n) }

/-- **Emitted `NonceLedger<F>` satisfies `WalletStoreContract`** under explicit HW-SPEC E2
clauses `LedgerE2Clauses` — covering BOTH healthy runs (`ioOk = true`) AND I/O-failure runs
(`ioOk = false`, returning `false`, setting `last_error = some kind`, and leaving partial
burned files on disk). -/
def nonceLedger_walletStoreContract {F File Err Kind : Type}
    (fs : NonceLedgerFs F File Err Kind)
    (fsNames : F → Finset (Name69))
    (fsSeen : F → Finset State) (ioOk : Bool)
    (hE2 : LedgerE2Clauses fs fsNames fsSeen ioOk) :
    WalletStoreContract
      (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fs)
      (fun l => fsSeen l.fs) ioOk where
  total := nonceLedger_total fs fsNames fsSeen ioOk hE2
  fresh_step := by
    intro s d n hfresh
    have hsp := (nonceLedger_total fs fsNames fsSeen ioOk hE2).spec s d n
    change NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
      fs s (sourceState d) (sourceState n) = ok _ at hsp
    obtain ⟨fn, hfn⟩ := hE2.resName_ok (sourceState n)
    have hfn_fresh : fn ∉ fsNames s.fs := hE2.fresh_name s.fs n fn hfresh hfn
    have hio := hE2.e2_fresh_io s.fs d n fn hfn hfn_fresh
    cases ioOk with
    | true =>
      obtain ⟨file, f1, f2, hcr, hrw⟩ := hio
      have hlr : ledgerReservation fs s.fs (sourceState d) (sourceState n) = ok (.Ok true, f2) :=
        (ledger_fresh_iff fs s.fs f2 (sourceState d) (sourceState n)).mpr ⟨fn, file, f1, hfn, hcr, hrw⟩
      rw [ledger_store_adapter, hlr] at hsp
      simp only [bind_ok, Aeneas.Std.uncurry] at hsp
      exact (Prod.mk.inj (Result.ok_injective hsp)).1.symm
    | false =>
      obtain ⟨e, f', hlr⟩ := hio
      obtain ⟨k, hk⟩ := hE2.error_kind_total e
      rw [ledger_store_adapter, hlr] at hsp
      simp only [bind_ok, Aeneas.Std.uncurry, hk] at hsp
      exact (Prod.mk.inj (Result.ok_injective hsp)).1.symm
  seen_mono := by
    intro s d n
    have hsp := (nonceLedger_total fs fsNames fsSeen ioOk hE2).spec s d n
    change NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
      fs s (sourceState d) (sourceState n) = ok _ at hsp
    rw [ledger_store_adapter] at hsp
    obtain ⟨r, f', hlr⟩ := ledgerReservation_total fs fsNames fsSeen ioOk hE2 s.fs (sourceState d) (sourceState n)
    obtain ⟨fn, hfn⟩ := hE2.resName_ok (sourceState n)
    have hm := (ledgerReservation_names_mono fs fsNames fsSeen ioOk hE2 s.fs f' (sourceState d)
      (sourceState n) fn hfn r hlr).2
    have hseen := hE2.seen_of_names s.fs f' n fn hfn hm
    rw [hlr] at hsp
    cases r with
    | Ok b =>
      simp only [bind_ok, Aeneas.Std.uncurry] at hsp
      have hs2 : ((nonceLedger_total fs fsNames fsSeen ioOk hE2).step s d n).2 =
          { fs := f', last_error := none } :=
        (Prod.mk.inj (Result.ok_injective hsp)).2.symm
      rw [hs2]
      exact hseen
    | Err e =>
      obtain ⟨k, hk⟩ := hE2.error_kind_total e
      simp only [bind_ok, Aeneas.Std.uncurry, hk] at hsp
      have hs2 : ((nonceLedger_total fs fsNames fsSeen ioOk hE2).step s d n).2 =
          { fs := f', last_error := some k } :=
        (Prod.mk.inj (Result.ok_injective hsp)).2.symm
      rw [hs2]
      exact hseen

/-- **HW-SPEC E2 no-reuse property directly on the emitted `NonceLedger<F>`**:
whenever `reservation_name nonce = ok fn` and `fn ∈ fsNames self.fs` (whether from a prior
successful reservation OR a burned partial file left by a failed write/sync!), calling
`NonceLedger::reserve` with ANY `statement_digest` returns `ok (false, _)` and preserves `fsNames`. -/
theorem nonceLedger_no_reuse_of_e2 {F File Err Kind : Type}
    (fs : NonceLedgerFs F File Err Kind)
    (fsNames : F → Finset (Name69))
    (fsSeen : F → Finset State) (ioOk : Bool)
    (hE2 : LedgerE2Clauses fs fsNames fsSeen ioOk)
    (self : NonceLedger F File Err Kind) (digest nonce : Array U8 32#usize)
    (fn : Name69) (hfn : reservation_name nonce = ok fn)
    (hburned : fn ∈ fsNames self.fs) :
    ∃ next : NonceLedger F File Err Kind,
      (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fs).reserve
        self digest nonce = ok (false, next) ∧
      fsNames next.fs = fsNames self.fs := by
  obtain ⟨r, f', hcr⟩ := hE2.create_total self.fs fn RESERVATION_FILE_MODE
  obtain ⟨e, rfl, hdup, hnames⟩ := hE2.e2_no_overwrite self.fs fn RESERVATION_FILE_MODE r f' hburned hcr
  have hlr : ledgerReservation fs self.fs digest nonce = ok (.Ok false, f') :=
    (ledger_duplicate_iff fs self.fs f' digest nonce).mpr ⟨fn, e, hfn, hcr, hdup⟩
  refine ⟨{ fs := f', last_error := none }, ?_, hnames⟩
  change NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
    fs self digest nonce = ok (false, { fs := f', last_error := none })
  rw [ledger_store_adapter, hlr]
  simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry]

/-! ## 4. Concrete Exhibited `NonceLedgerFs` Instances (Healthy & Fallible-Partial-Burning) -/

/-- Simple filesystem state tracking the finite set of created/burned filenames. -/
abbrev SimFsState := Finset (Name69)

/-- Error type distinguishing `AlreadyExists` from an I/O write error (`IoWriteFailed`). -/
inductive SimFsErr where
  | alreadyExists
  | ioWriteFailed
  deriving DecidableEq

/-- Concrete `NonceLedgerFs` parameterized by `ioOk : Bool`:
- If `fn ∈ fs`: `create_new` returns `Err .alreadyExists` (no overwrite).
- If `fn ∉ fs`: `create_new` ALWAYS creates/burns `fn` (`insert fn fs`) and returns `Ok ()`.
- If `ioOk = true`: `write_all`, `sync_file`, `sync_dir` succeed (`Ok ()`).
- If `ioOk = false`: `write_all` fails with `Err .ioWriteFailed` — leaving `fn` **permanently
  burned as a partial file** in `fs` and causing `NonceLedger::reserve` to return
  `ok (false, { fs := insert fn fs, last_error := some .ioWriteFailed })`! -/
def simLedgerFs (ioOk : Bool) : NonceLedgerFs SimFsState Unit SimFsErr SimFsErr where
  coremarkerCopyInst := { cloneInst := { clone := fun e => ok e } }
  create_dir_all := fun f => ok (.Ok (), f)
  is_dir := fun f => ok (.Ok true, f)
  not_a_directory := fun _ => ok .ioWriteFailed
  create_new := fun f fn _ =>
    if fn ∈ f then ok (.Err .alreadyExists, f)
    else ok (.Ok (), insert fn f)
  write_all := fun f file _ =>
    if ioOk then ok (.Ok (), f, file)
    else ok (.Err .ioWriteFailed, f, file)
  sync_file := fun f _ => ok (.Ok (), f)
  sync_dir := fun f => ok (.Ok (), f)
  error_kind := fun e => ok e
  already_exists := fun e => ok (decide (e = .alreadyExists))

/-- Concrete `simLedgerFs ioOk` satisfies `LedgerE2Clauses` for BOTH `ioOk = true` (healthy FS)
AND `ioOk = false` (fallible FS that burns partial files and sets `last_error = some .ioWriteFailed`),
given only totality & injectivity of emitted `reservation_name` on the nonce set. -/
theorem simLedgerFs_e2 (ioOk : Bool)
    (hresName : ∀ n : Array U8 32#usize, ∃ fn, reservation_name n = ok fn)
    (hresInj : ∀ n1 n2 : State, ∀ fn,
      reservation_name (sourceState n1) = ok fn →
      reservation_name (sourceState n2) = ok fn → n1 = n2) :
    LedgerE2Clauses (simLedgerFs ioOk) id
      (fun f => (Finset.univ.filter fun n : State => ∃ fn ∈ f, reservation_name (sourceState n) = ok fn))
      ioOk := by
  let fsSeen : SimFsState → Finset State :=
    fun f => Finset.univ.filter fun n : State => ∃ fn ∈ f, reservation_name (sourceState n) = ok fn
  refine
    { resName_ok := hresName
      create_total := fun f fn mode => by
        dsimp only [simLedgerFs]
        split <;> exact ⟨_, _, rfl⟩
      already_exists_total := fun e => ⟨_, rfl⟩
      write_total := fun f file s => by
        dsimp only [simLedgerFs]
        split <;> exact ⟨_, _, _, rfl⟩
      sync_file_total := fun f file => ⟨_, _, rfl⟩
      sync_dir_total := fun f => ⟨_, _, rfl⟩
      error_kind_total := fun e => ⟨_, rfl⟩
      e2_no_overwrite := fun f fn mode r f' hmem hcr => by
        dsimp only [simLedgerFs] at hcr
        split at hcr
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcr)
          exact ⟨.alreadyExists, rfl, rfl, rfl⟩
        · exact absurd hmem ‹_›
      e2_create_mono := fun f fn mode r f' hcr => by
        dsimp only [simLedgerFs, id_eq] at hcr ⊢
        split at hcr
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcr)
          exact ⟨Finset.Subset.refl _, Finset.subset_insert _ _, fun _ h => by cases h⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcr)
          exact ⟨Finset.subset_insert _ _, Finset.Subset.refl _, fun _ _ => Finset.mem_insert_self _ _⟩
      e2_write_mono := fun f file s r f' file' hw => by
        dsimp only [simLedgerFs, id_eq] at hw ⊢
        split at hw <;> exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hw)).2).1.symm
      e2_sync_file_mono := fun f file r f' hs => by
        dsimp only [simLedgerFs, id_eq] at hs ⊢
        exact (Prod.mk.inj (Result.ok_injective hs)).2.symm
      e2_sync_dir_mono := fun f r f' hs => by
        dsimp only [simLedgerFs, id_eq] at hs ⊢
        exact (Prod.mk.inj (Result.ok_injective hs)).2.symm
      seen_of_names := fun f f' n fn hfn hsub x hx => by
        simp only [id_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨fnx, hfnx_mem, hfnx_eq⟩ := hx
        have hmem := hsub hfnx_mem
        rcases Finset.mem_insert.mp hmem with rfl | hmem_f
        · exact Finset.mem_insert.mpr (Or.inl (hresInj x n fnx hfnx_eq hfn))
        · exact Finset.mem_insert.mpr (Or.inr (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fnx, hmem_f, hfnx_eq⟩))
      fresh_name := fun f n fn hfresh hfn hmem => by
        apply hfresh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fn, hmem, hfn⟩
      e2_fresh_io := fun f d n fn hfn hnotmem => by
        cases ioOk with
        | true =>
          refine ⟨(), insert fn f, insert fn f, ?_, ?_⟩
          · dsimp only [simLedgerFs]
            split
            · exact absurd ‹_› hnotmem
            · rfl
          · simp [ledgerWriteSync, simLedgerFs]
        | false =>
          refine ⟨.ioWriteFailed, insert fn f, ?_⟩
          simp only [ledgerReservation, hfn, bind_ok]
          dsimp only [simLedgerFs]
          split
          · exact absurd ‹_› hnotmem
          · simp [ledgerWriteSync, simLedgerFs] }

/-- Explicit witness that `simLedgerFs false` burns a partial file and sets `last_error` on a
fresh nonce (matching the exact `NonceLedger<StdFs>` write-failure path in
`state_only_entropy.rs:1375-1413`). -/
theorem simLedgerFs_false_burns_partial_file
    (f : SimFsState) (d n : State) (fn : Name69)
    (hfn : reservation_name (sourceState n) = ok fn)
    (hnotmem : fn ∉ f) :
    (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore (simLedgerFs false)).reserve
      { fs := f, last_error := none } (sourceState d) (sourceState n) =
      ok (false, { fs := insert fn f, last_error := some .ioWriteFailed }) := by
  change NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
    (simLedgerFs false) { fs := f, last_error := none } (sourceState d) (sourceState n) = _
  rw [ledger_store_adapter]
  simp [ledgerReservation, ledgerWriteSync, simLedgerFs, hfn, hnotmem]

/-! ## 5. MED-2 Counterexample: Duplicate-Key Rejection Violates `KeysProduct55.prod` -/

/-- **Compiled MED-2 Counterexample**: any `KeysProduct55` law whose attempt-0 and attempt-1
nonce marginals are identical (`nu (0, .nonce) = nu (1, .nonce)`) MUST assign positive mass to
some duplicate-key tuple (`c (0, .nonce) = c (1, .nonce)`). Consequently, the duplicate-rejected
key distribution of `crates/aspis-wallet/src/upload.rs:66` (`if keys[..i].contains(&keys[i])`)
cannot satisfy `KeysProduct55.prod`. -/
theorem dupRejected_not_keysProduct55
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (h : Nat)
    (kp : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu h nu)
    (hsym : nu (⟨0, by decide⟩, .nonce) = nu (⟨1, by decide⟩, .nonce)) :
    ¬ (∀ c : PC50, c (⟨0, by decide⟩, .nonce) = c (⟨1, by decide⟩, .nonce) → mu c = 0) := by
  intro hdup
  -- For every coordinate cn, ∑ b, nu cn b = 1 implies ∃ b, nu cn b ≠ 0
  have hex : ∀ cn : CoinCoord50, ∃ b : State, nu cn b ≠ 0 := by
    intro cn
    by_contra hall
    push Not at hall
    have hsum : ∑ b : State, nu cn b = 0 := Finset.sum_eq_zero (fun b _ => hall b)
    have h1 := kp.total cn
    linarith
  let b0 : State := Classical.choose (hex (⟨0, by decide⟩, .nonce))
  have hb0 : nu (⟨0, by decide⟩, .nonce) b0 ≠ 0 := Classical.choose_spec (hex (⟨0, by decide⟩, .nonce))
  let c : PC50 := fun cn =>
    if cn = (⟨1, by decide⟩, .nonce) then b0 else Classical.choose (hex cn)
  have hc_eq : c (⟨0, by decide⟩, .nonce) = c (⟨1, by decide⟩, .nonce) := by
    have hne : ((⟨0, by decide⟩, CoinField50.nonce) : CoinCoord50) ≠ (⟨1, by decide⟩, .nonce) := by
      decide
    simp [c, hne, b0]
  have hzero : mu c = 0 := hdup c hc_eq
  rw [kp.prod c] at hzero
  have hprod_ne : (∏ cn : CoinCoord50, nu cn (c cn)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro cn _
    dsimp only [c]
    split
    · rename_i heq
      rw [heq, ← hsym]
      exact hb0
    · exact Classical.choose_spec (hex cn)
  exact hprod_ne hzero

/-! ## 6. Tightened Rational Arithmetic Absorbing Fresh-Nonce Collisions & MED-2 Aborts -/

/-- Exact symbolic envelope combining `ManySpend.CampOwn.bound`, `n * allSlotsCallExtra B`,
and the generalized store collision + MED-2 duplicate-abort term `(8 * n * L + 56 * n^2) / 2^190`:
still fits cleanly inside the unchanged headline bound `W / 2^100`. -/
theorem bound_plus_store_extra_le (n s B T L W : ℚ)
    (hn0 : 0 ≤ n) (hn : n ≤ 2^20) (hs0 : 0 ≤ s) (hs : s ≤ n)
    (hL0 : 0 ≤ L) (hL : L ≤ 2^80)
    (hW : n ≤ W) (hW1 : 1 ≤ W) (hB0 : 0 ≤ B) (hB : B ≤ 56854112 * W)
    (hT0 : 0 ≤ T) (hT : T ≤ 56855550 * W) :
    ManySpend.CampOwn.bound n s B T L + n * allSlotsCallExtra B +
      (8 * n * L + 56 * n * n) / 2^190 ≤ W / 2^100 := by
  let p : ℚ := 1 / 2^186 + 107080 / 2^256
  let c : ℚ := 28676024 / 2^256
  have hp : 0 ≤ p := by norm_num [p]
  have hc : 0 ≤ c := by norm_num [c]
  have hW0 : 0 ≤ W := by linarith
  have hscap : s ≤ 2^20 := hs.trans hn
  have hkey : n * s ≤ W * (2^20) := mul_le_mul hW hscap hs0 hW0
  have hnn_W : n * n ≤ W * (2^20) := mul_le_mul hW hn hn0 hW0
  have hinit : n * L ≤ W * (2^80) := mul_le_mul hW hL hL0 hW0
  have hnn : n * n ≤ (2^20 : ℚ) * (2^20) := mul_le_mul hn hn hn0 (by norm_num)
  have ht : T * p + c ≤ W * (56855550 * p + c) := by
    have a := mul_le_mul_of_nonneg_right hT hp
    have b := mul_le_mul_of_nonneg_right hW1 hc
    nlinarith
  have hprog : (n * n) * (T * p + c) ≤ ((2^20 : ℚ) * (2^20)) * (W * (56855550 * p + c)) :=
    mul_le_mul hnn ht (by positivity) (by norm_num)
  have hnB : n * B ≤ (2^20 : ℚ) * (56854112 * W) :=
    mul_le_mul hn hB hB0 (by positivity)
  have localHalf :
      (n * B / 2^186 + (n * B + 1256 * n) / 2^159 + n / 2^108 + n / 2^200 + 56 * n / 2^190) +
      (n * B / 2^186 + 1256 * n / 2^159 + n / 2^108 + n / 2^200 + 56 * n / 2^190) ≤ W / 2^101 := by
    norm_num at hnB ⊢
    linarith
  have numeric : 384 * (2^20 : ℚ) / 2^190 + 56 * (2^20 : ℚ) / 2^190 +
      104 * (2^80 : ℚ) / 2^190 +
      3 * (2^20) * (2^20) * (56855550 * p + c) ≤ 1 / 2^101 := by
    norm_num [p, c]
  have scaled := mul_le_mul_of_nonneg_left numeric hW0
  have hk := mul_le_mul_of_nonneg_left hkey (show (0 : ℚ) ≤ 384 / 2^190 by norm_num)
  have hdup := mul_le_mul_of_nonneg_left hnn_W (show (0 : ℚ) ≤ 56 / 2^190 by norm_num)
  have hi := mul_le_mul_of_nonneg_left hinit (show (0 : ℚ) ≤ 104 / 2^190 by norm_num)
  have hg := mul_le_mul_of_nonneg_left hprog (show (0 : ℚ) ≤ 3 by norm_num)
  have reuseHalf : 384 * n * s / 2^190 + 104 * n * L / 2^190 + 56 * n * n / 2^190 +
      3 * n * n * (T * p + c) ≤ W / 2^101 := by
    nlinarith
  unfold ManySpend.CampOwn.bound allSlotsCallExtra
  linarith

/-- Main arithmetic theorem for generalized nonce stores: `manyPaymentBound` (at empty `st0 = []`)
+ `n * allSlotsCallExtra B` + `(8 * n * L + 56 * n^2) / 2^190` ≤ `((q + k + n + p) : ℚ) / 2^100`
for all `q, k, p`, `1 ≤ n ≤ 2^20`, `L ≤ 2^80`. -/
theorem arithmetic_allSlots_with_store (q k n p L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hL : L ≤ 2^80) :
    ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K (L + L)
      (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
      ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (ManySpend.CampOwn.footprintT 1111 ManySpend.Capacity.providerReadCap p
        (ManySpend.CampOwn.budget ManySpend.Capacity.providerReadCap q k n p)) +
      (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p : ℚ) +
      (8 * (n : ℚ) * (L : ℚ) + 56 * (n : ℚ) * (n : ℚ)) / 2^190 ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  rw [ManySpend.CampOwn.exact_bound, phase_cast_eq]
  change ManySpend.CampOwn.bound _ _ _ _ _ + _ + _ ≤ (ManySpend.CampOwn.work q k n p : ℚ) / 2^100
  have hW : (n : ℚ) ≤ ManySpend.CampOwn.work q k n p := by
    exact_mod_cast (show n ≤ ManySpend.CampOwn.work q k n p by unfold ManySpend.CampOwn.work; omega)
  have hW1 : (1 : ℚ) ≤ ManySpend.CampOwn.work q k n p :=
    (by exact_mod_cast hn1 : (1 : ℚ) ≤ n).trans hW
  apply bound_plus_store_extra_le _ _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1)
    (Nat.cast_nonneg _) (by exact_mod_cast hL) hW hW1 (by positivity)
  · unfold ManySpend.CampOwn.work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p]
  · positivity
  · unfold ManySpend.CampOwn.work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p,
      show (1 : ℚ) ≤ n by exact_mod_cast hn1]

#print axioms inMemoryPairKeyStore_contract
#print axioms nonceLedger_walletStoreContract
#print axioms nonceLedger_no_reuse_of_e2
#print axioms simLedgerFs_e2
#print axioms simLedgerFs_false_burns_partial_file
#print axioms dupRejected_not_keysProduct55
#print axioms arithmetic_allSlots_with_store

end PTOP.R2L.FixStore
end
