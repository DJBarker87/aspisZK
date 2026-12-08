import W32iQuickFixWrap
import W32iQuickPvFinal
import W32iQuickFixQuick

/-!
# Audit31Check — Compiled Witnesses & Counterexamples for Audit 31

Hostile re-audit of the single-environment 32-bit-polymorphic quick headlines
(`W32iQuickFixWrap`, `W32iQuickPvFinal`, `W32iQuickFixQuick`) over
`evidence/r2l-pin3-20261202/w32/pv_w32i_quick_paths.txt`.

Proves (standard kernel axioms only: `propext`, `Classical.choice`, `Quot.sound`;
zero `sorry`, zero `native_decide`, zero new axioms):
1. `Audit31.js_progress_sink_no_throw_inhabits`:
   A pure non-throwing progress sink satisfies `ProgressSinkRow` (matching
   `demo-solflare-browser/web/flow-worker.js:110` where `try{postMessage(...)}catch{}`
   swallows JS exceptions).
2. `Audit31.throwing_progress_sink_violates_row`:
   A throwing/panicking `ProgressSink` violates `ProgressSinkRow` (witnessing that
   `try/catch` in `flow-worker.js:110` is load-bearing because `browser_payment.rs:17`
   declares `demoProgress` without `#[wasm_bindgen(catch)]`).
3. `Audit31.pair_keyed_opfs_quota_violates_walletStoreContract`:
   A concrete pair-keyed OPFS journal store (`rpc_bridge.js:122-126`) that accepts one
   fresh `(statement, nonce)` pair and then hits OPFS quota / I/O error (`QuotaExceededError`)
   on the next fresh pair violates `WalletStoreContract` for EVERY `seen` with
   `(seen _).card ≤ 2^80` and EVERY global `ioOk : Bool`.
4. `Audit31.ledgerE2Clauses_still_forces_resName_injective`:
   In the rebuilt single-environment quick tree, `LedgerE2Clauses fs fsNames fsSeen true`
   with an empty initial directory STILL implies global injectivity of concrete SHA-256
   `reservation_name` over all `2^256` states (so `_nonceLedger` in `W32iQuickPvFinal`
   remains unclosed and should be withdrawn).
5. `Audit31.avail_mid_retry_not_covered`:
   Per-call mid-retry OS RNG failure (`k = 1`) still cannot satisfy `havLive`/`havDead`
   in `W32iQuickFixWrap.privacy_browser_page_final` or `W32iQuickPvFinal.privacy_rust_page_final`.
6. `Audit31.headline_vacuous_at_q_2_100`:
   The stated headline bound `(q + k + n + p) / 2^100` remains vacuous (`> 1`) at `q = 2^100`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace Audit31

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.SourceDuplexStep
open PTOP.R2L PTOP.R2L.FixStore PTOP.R2L.FixWrap

/-! ## 1. `ProgressSinkRow`: Non-Throwing Inhabitant vs Throwing Counterexample -/

theorem js_progress_sink_no_throw_inhabits :
    ∃ (sink : WrapAspis.spend.browser_prover.ProgressSink Unit),
      ProgressSinkRow sink () :=
  ⟨{ notify := fun _ _ _ => ok () }, fun _ _ => rfl⟩

theorem throwing_progress_sink_violates_row :
    ¬ ProgressSinkRow
        ({ notify := fun _ _ _ => Result.fail Aeneas.Std.Error.panic } :
          WrapAspis.spend.browser_prover.ProgressSink Unit) () := by
  intro h
  have h0 := h 0#u32 0#u32
  rw [Result.fail_eq_vis] at h0
  exact vis_not_ok h0

/-! ## 2. Pair-Keyed OPFS Journal Hitting Quota Mid-Campaign Violates `WalletStoreContract` -/

/-- Concrete pair-keyed OPFS store with 1-entry remaining quota: `none` accepts the first
fresh `(statement, nonce)` pair and records it; once full (`some _`), any subsequent
reservation fails closed (`false`), matching `rpc_bridge.js:122-126` on OPFS `QuotaExceededError`. -/
def opfsOneSlotQuotaStore :
    StateOnlyMaskNonceStore (Option (Array U8 32#usize × Array U8 32#usize)) where
  reserve := fun st digest nonce =>
    match st with
    | none => ok (true, some (digest, nonce))
    | some p => ok (false, some p)

private theorem exists_notMem_of_card_lt_state (s : Finset State) (hlt : s.card < 2 ^ 256) :
    ∃ x : State, x ∉ s := by
  by_contra hall
  have hsub : (Finset.univ : Finset State) ⊆ s := fun x _ =>
    Classical.byContradiction fun hnx => hall ⟨x, hnx⟩
  have hle : (Finset.univ : Finset State).card ≤ s.card := Finset.card_le_card hsub
  rw [Finset.card_univ, AspisV8R19.UniformStateFirstHit.state_card] at hle
  omega

theorem pair_keyed_opfs_quota_violates_walletStoreContract
    (seen : Option (Array U8 32#usize × Array U8 32#usize) → Finset State) (ioOk : Bool)
    (wc : WalletStoreContract opfsOneSlotQuotaStore seen ioOk)
    (h0 : (seen none).card ≤ 2 ^ 80) : False := by
  obtain ⟨n1, hn1⟩ := exists_notMem_of_card_lt_state (seen none) (by omega)
  have hsp1 := wc.total.spec none n1 n1
  simp only [opfsOneSlotQuotaStore] at hsp1
  have hstep1 : wc.total.step none n1 n1 = (true, some (sourceState n1, sourceState n1)) :=
    (Result.ok_injective hsp1).symm
  have hio_true : ioOk = true := by
    have hf := wc.fresh_step none n1 n1 hn1
    rw [hstep1] at hf
    exact hf.symm
  have hmono : seen (some (sourceState n1, sourceState n1)) ⊆ insert n1 (seen none) := by
    have hm := wc.seen_mono none n1 n1
    rw [hstep1] at hm
    exact hm
  have hcard1 : (seen (some (sourceState n1, sourceState n1))).card ≤ 2 ^ 80 + 1 := by
    have h1 := Finset.card_le_card hmono
    have h2 := Finset.card_insert_le n1 (seen none)
    omega
  obtain ⟨n2, hn2⟩ :=
    exists_notMem_of_card_lt_state (seen (some (sourceState n1, sourceState n1))) (by omega)
  have hsp2 := wc.total.spec (some (sourceState n1, sourceState n1)) n2 n2
  simp only [opfsOneSlotQuotaStore] at hsp2
  have hstep2 :
      wc.total.step (some (sourceState n1, sourceState n1)) n2 n2 =
        (false, some (sourceState n1, sourceState n1)) :=
    (Result.ok_injective hsp2).symm
  have hio_false : ioOk = false := by
    have hf := wc.fresh_step (some (sourceState n1, sourceState n1)) n2 n2 hn2
    rw [hstep2] at hf
    exact hf.symm
  rw [hio_true] at hio_false
  cases hio_false

/-! ## 3. `LedgerE2Clauses ... true` Still Forces Global SHA-256 Injectivity -/

theorem ledgerE2Clauses_still_forces_resName_injective
    {F File Err Kind : Type}
    (fs : NonceLedgerFs F File Err Kind)
    (fsNames : F → Finset Name69)
    (fsSeen : F → Finset State)
    (hE2 : LedgerE2Clauses fs fsNames fsSeen true)
    (f0 : F) (h0names : fsNames f0 = ∅) (h0seen : fsSeen f0 = ∅) :
    ∀ (n1 n2 : State) (fn : Name69),
      reservation_name (sourceState n1) = ok fn →
      reservation_name (sourceState n2) = ok fn →
      n1 = n2 := by
  intro n1 n2 fn h1 h2
  by_contra hne
  have hfresh0 : fn ∉ fsNames f0 := by
    rw [h0names]
    exact Finset.notMem_empty fn
  have hio := hE2.e2_fresh_io f0 n1 n1 fn h1 hfresh0
  rcases hio with ⟨file, f1, _, hcr, _⟩
  have hmono := hE2.e2_create_mono f0 fn RESERVATION_FILE_MODE (.Ok file) f1 hcr
  have hsub : fsSeen f1 ⊆ insert n1 (fsSeen f0) :=
    hE2.seen_of_names f0 f1 n1 fn h1 hmono.2.1
  have hn2_not : n2 ∉ fsSeen f1 := by
    intro hm
    have hm' := hsub hm
    rw [h0seen, Finset.mem_insert] at hm'
    rcases hm' with rfl | hmem
    · exact hne rfl
    · exact Finset.notMem_empty n2 hmem
  have hfn_not : fn ∉ fsNames f1 := hE2.fresh_name f1 n2 fn hn2_not h2
  exact hfn_not (hmono.2.2 file rfl)

/-! ## 4. Mid-Retry OS RNG Failure Still Uncovered & Headline Still Vacuous at `q = 2^100` -/

def midRetryAvail : Nat → Fin 8 → Fin 16 → Bool :=
  fun i k _ => !(decide (i = 1) && decide (k.val = 1))

theorem avail_mid_retry_not_covered :
    ¬ ∃ (A : Nat → Fin 16 → Bool) (callLive : Nat → Bool),
        (∀ i, callLive i = true → midRetryAvail i = fun k : Fin 8 => A k.val) ∧
        (∀ i, callLive i = false → midRetryAvail i 0 = fun _ => false) := by
  rintro ⟨A, callLive, hLive, hDead⟩
  have h0live : callLive 0 = true := by
    cases hc : callLive 0 with
    | true => rfl
    | false =>
      have hd := congrFun (hDead 0 hc) 0
      simp [midRetryAvail] at hd
  have h1live : callLive 1 = true := by
    cases hc : callLive 1 with
    | true => rfl
    | false =>
      have hd := congrFun (hDead 1 hc) 0
      simp [midRetryAvail] at hd
  have hA0 : midRetryAvail 0 1 0 = A 1 0 :=
    congrFun (congrFun (hLive 0 h0live) 1) 0
  have hA1 : midRetryAvail 1 1 0 = A 1 0 :=
    congrFun (congrFun (hLive 1 h1live) 1) 0
  have heq : midRetryAvail 0 1 0 = midRetryAvail 1 1 0 := hA0.trans hA1.symm
  simp [midRetryAvail] at heq

theorem headline_vacuous_at_q_2_100 :
    (1 : ℚ) < ((2 ^ 100 + 0 + 1 + 0 : Nat) : ℚ) / 2 ^ 100 ∧
    (1 : ℚ) < ((2 ^ 100 + 0 + 2 ^ 20 + 0 : Nat) : ℚ) / 2 ^ 100 := by
  norm_num

#print axioms js_progress_sink_no_throw_inhabits
#print axioms throwing_progress_sink_violates_row
#print axioms pair_keyed_opfs_quota_violates_walletStoreContract
#print axioms ledgerE2Clauses_still_forces_resName_injective
#print axioms avail_mid_retry_not_covered
#print axioms headline_vacuous_at_q_2_100

end Audit31
end
