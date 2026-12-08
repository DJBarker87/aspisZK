import Fix31RelExhibit

/-!
# Audit32Check — Compiled Counterexamples & Witnesses for Final Hostile Audit (Audit 32)

All proofs are self-contained, fast, and use zero `sorry`, zero `native_decide`, and zero new axioms:
1. `forgetful_store_satisfies_walletStoreContractLive`:
   The completely forgetful store (`reserve _ _ _ = ok (true, ())`) satisfies `WalletStoreContractLive`
   unconditionally — confirming `WalletStoreContractLive` itself does not enforce no-reuse (privacy in
   `privacy_browser_page_release` comes from uniform fresh nonces `KeysFresh`, not store rejection).
2. `per_call_draw1_rng_failure_violates_rngCap`:
   For `A = fun _ _ => true` and a real per-call entropy failure at draw 1 of attempt 0 on call 0
   (`avail i k j = !(i == 0 && k.val == 0 && j.val == 1)`, while draw 0 succeeds), NO `rngCap : Nat → Nat`
   can satisfy both `havBelow` and `havFail` (`Fix31RelBrowser.lean:226-227`).
3. `atomicCounterRow_forces_invalid_orderings`:
   `AtomicCounterRow` (`FixWrapEquiv.lean:32`) quantifies `∀ ord` over all 5 `Ordering` constructors,
   forcing `AtomicU32::load` on `Release`/`AcqRel` and `AtomicU32::store` on `Acquire`/`AcqRel` to
   return `ok _` — all four of which panic unconditionally in Rust `core/src/sync/atomic.rs`.
4. `exhibit_call3_midRetry_masked_by_sticky_stop`:
   In the exhibit's concrete schedule (`exhibitAppendOk`, `stopOnError = true`), after Call 0 (1 live
   reservation) and Call 1 (store-dead at reservation 1, setting `stopped = true`), Call 3's store
   capacity is `0`, so `min (min (exhibitRngCap 3) (aCap (fun _ _ => true))) sC = 0` and
   `truncateReply 0 rep = none` — masking Call 3's mid-retry RNG failure (`exhibitRngCap 3 = 1`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Audit32

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_hiding
open PTOP.R2L.FixStore PTOP.R2L.FixWrap PTOP.R2L.Fix31Live PTOP.R2L.Fix31Rel

/-- 1. Trivial completely forgetful store (`reserve` always returns `true`, forgets all nonces). -/
def forgetfulStore : StateOnlyMaskNonceStore Unit where
  reserve := fun _ _ _ => ok (true, ())

def forgetfulStore_total : StoreTotal forgetfulStore where
  step := fun _ _ _ => (true, ())
  spec := fun _ _ _ => rfl

/-- Witness: `forgetfulStore` unconditionally satisfies `WalletStoreContractLive` with `seen _ = ∅`. -/
def forgetful_store_satisfies_walletStoreContractLive :
    WalletStoreContractLive forgetfulStore (fun _ => (∅ : Finset State))
      (fun _ => ()) (fun _ => true) (fun _ => ()) where
  total := forgetfulStore_total
  fresh_step := fun _ _ _ _ => rfl
  fresh_avail := fun _ _ _ _ => rfl
  seen_mono := fun _ _ _ _ hx => False.elim (Finset.notMem_empty _ hx)

/-- 2. Per-call entropy failure at draw 1 of attempt 0 on call 0 (draw 0 succeeds everywhere). -/
def draw1FailAvail : Nat → Fin 8 → Fin 16 → Bool :=
  fun i k j => !(decide (i = 0 ∧ k.val = 0 ∧ j.val = 1))

/-- Counterexample: with `A = fun _ _ => true`, NO `rngCap` satisfies both `havBelow` and `havFail`
for `draw1FailAvail` (a legitimate mid-attempt draw-1 failure of `state_only_entropy.rs:392`). -/
theorem per_call_draw1_rng_failure_violates_rngCap :
    ¬∃ (rngCap : Nat → Nat),
      (∀ i (k : Fin 8), k.val < rngCap i → draw1FailAvail i k = fun _ => true) ∧
      (∀ i (h : rngCap i < 8), draw1FailAvail i ⟨rngCap i, h⟩ 0 = false) := by
  rintro ⟨rngCap, hBelow, hFail⟩
  by_cases h0 : 0 < rngCap 0
  · have heq := hBelow 0 ⟨0, by decide⟩ h0
    have h1 := congrFun heq ⟨1, by decide⟩
    simp [draw1FailAvail] at h1
  · have hrc0 : rngCap 0 = 0 := Nat.eq_zero_of_not_pos h0
    have hf := hFail 0 (by omega)
    simp [draw1FailAvail, hrc0] at hf

/-- 3. Witness: `AtomicCounterRow` forces Rust's four panicking atomic orderings
(`load(Release)`, `load(AcqRel)`, `store(Acquire)`, `store(AcqRel)`) to succeed. -/
theorem atomicCounterRow_forces_invalid_orderings (hAtom : AtomicCounterRow) :
    ∃ a,
      WrapAspis.spend.browser_prover.PROGRESS_HASH_CALLS = ok a ∧
      (∃ v, core.sync.atomic.AtomicU32Align4U32.load a
        WrapAspis.core.sync.atomic.Ordering.Release = ok v) ∧
      (∃ v, core.sync.atomic.AtomicU32Align4U32.load a
        WrapAspis.core.sync.atomic.Ordering.AcqRel = ok v) ∧
      (core.sync.atomic.AtomicU32Align4U32.store a 0#u32
        WrapAspis.core.sync.atomic.Ordering.Acquire = ok ()) ∧
      (core.sync.atomic.AtomicU32Align4U32.store a 0#u32
        WrapAspis.core.sync.atomic.Ordering.AcqRel = ok ()) := by
  rcases hAtom with ⟨a, hinit, hload, hstore, _⟩
  exact ⟨a, hinit,
    hload WrapAspis.core.sync.atomic.Ordering.Release,
    hload WrapAspis.core.sync.atomic.Ordering.AcqRel,
    hstore 0#u32 WrapAspis.core.sync.atomic.Ordering.Acquire,
    hstore 0#u32 WrapAspis.core.sync.atomic.Ordering.AcqRel⟩

/-- 4. Witness: in the exhibit's concrete schedule (`exhibitAppendOk`, `stopOnError = true`),
after Call 0 (succeeding at attempt 0, consuming reservation 0) and Call 1 (store-dead at
reservation 1, setting `stopped = true`), Call 2 leaves `stopped = true` and at Call 3 the store
capacity `sC` is `0`, masking `exhibitRngCap 3 = 1` (Call 3's attempt 1 is never reached). -/
theorem exhibit_call3_midRetry_masked_by_sticky_stop
    (pub0 : ManySpend2.AspisPublication.Publication)
    (rep1 rep2 rep3 : HonestCall.Reply ManySpend.AttSampler.Wire) :
    let ioOk := jsOpfsIoOk exhibitAppendOk
    let ioNext := jsOpfsIoNext exhibitAppendOk true
    let aC := aCap (fun _ _ => true)
    let u0 := jsOpfsAvailState JsOpfsState.empty
    let u1 := nextAvailState ioNext (min (exhibitRngCap 0) aC) (storeCapFrom ioOk ioNext 8 u0)
      (some (pub0, 0)) u0
    let u2 := nextAvailState ioNext (min (exhibitRngCap 1) aC) (storeCapFrom ioOk ioNext 8 u1)
      rep1 u1
    let u3 := nextAvailState ioNext (min (exhibitRngCap 2) aC) (storeCapFrom ioOk ioNext 8 u2)
      rep2 u2
    u1 = (1, false) ∧
    u2 = (2, true) ∧
    u3 = (2, true) ∧
    storeCapFrom ioOk ioNext 8 u3 = 0 ∧
    truncateReply (min (min (exhibitRngCap 3) aC) (storeCapFrom ioOk ioNext 8 u3)) rep3 = none := by
  have haC : aCap (fun _ _ => true) = 8 := rfl
  have hu1 : nextAvailState (jsOpfsIoNext exhibitAppendOk true)
      (min (exhibitRngCap 0) 8)
      (storeCapFrom (jsOpfsIoOk exhibitAppendOk) (jsOpfsIoNext exhibitAppendOk true) 8
        (jsOpfsAvailState JsOpfsState.empty))
      (some (pub0, 0)) (jsOpfsAvailState JsOpfsState.empty) = (1, false) := rfl
  have hu2 : nextAvailState (jsOpfsIoNext exhibitAppendOk true)
      (min (exhibitRngCap 1) 8)
      (storeCapFrom (jsOpfsIoOk exhibitAppendOk) (jsOpfsIoNext exhibitAppendOk true) 8 (1, false))
      rep1 (1, false) = (2, true) := by
    cases rep1 with
    | none => rfl
    | some p =>
      rcases p with ⟨w, k⟩
      simp [nextAvailState, usedReservations, storeCapFrom, jsOpfsIoOk, jsOpfsIoNext,
        exhibitAppendOk, exhibitRngCap]
  have hu3 : nextAvailState (jsOpfsIoNext exhibitAppendOk true)
      (min (exhibitRngCap 2) 8)
      (storeCapFrom (jsOpfsIoOk exhibitAppendOk) (jsOpfsIoNext exhibitAppendOk true) 8 (2, true))
      rep2 (2, true) = (2, true) := by
    cases rep2 with
    | none => rfl
    | some p =>
      rcases p with ⟨w, k⟩
      simp [nextAvailState, usedReservations, storeCapFrom, jsOpfsIoOk,
        exhibitAppendOk, exhibitRngCap]
  have hs3 : storeCapFrom (jsOpfsIoOk exhibitAppendOk) (jsOpfsIoNext exhibitAppendOk true) 8 (2, true) = 0 := rfl
  dsimp only
  rw [haC, hu1, hu2, hu3, hs3]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  cases rep3 with
  | none => rfl
  | some p =>
    rcases p with ⟨w, k⟩
    unfold truncateReply
    exact ite_eq_right (fun h => by omega)

end Audit32
