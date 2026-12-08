import Rel2RelBrowser
import R2LPAllSatRows
import W32iStdRowsNoPlatform

/-!
# Rel2Exhibit — Final Two-Real-Payments Release Exhibit With Shipped Nonce-File Store

Discharges EVERY non-library hypothesis of `PTOP.R2L.Rel2.privacy_browser_page_release`
(and `privacy_browser_page_release_nonceFile`) on:
- the two real payments `[allSlotsSatRealWithdrawal, allSlotsSatRealTransfer]`,
- `emittedWrapDCampaignObs` (unmodified emitted `WrapD.spend.browser_prover.prove_payment_for_publication_with_digest`),
- the shipped OPFS fixed-size nonce-file store `pageNonceFileStore rel2ExhibitCapacity
  rel2ExhibitWriteFlushOk rel2ExhibitRecordHitDisk` from `PageNonceFileState.empty`
  (model generic in `K`, specialized to `K = 4` for the concrete 6-call schedule witness),
- the non-trivial schedule `(rel2ExhibitRngCap, rel2ExhibitAvail)` with ALL FIVE regimes
  certified reached in sequence by `rel2Exhibit_regimes_reached_by_allowed_campaign`:
  1. Call 0 (`rngCap = 1`, `sC0 = 2`): **mid-retry randomness failure REACHED** (`truncateReply sC0 (some (w0, 1)) = some (w0, 1)`, truncated to `none` strictly by `rngCap 0 = 1`; consumes slot `0` → `u1 = (1, false)`).
  2. Call 1 (`rngCap = 0`, `sC1 = 1`): **randomness-dead call REACHED** (truncated to `none` strictly by `rngCap 1 = 0`; consumes `0` slots → `u2 = (1, false)`).
  3. Call 2 (`rngCap = 8`, `sC2 = 1`, draw-1 failure at `(i=2, k=0, j=1)`): **live call REACHED** (delivers `some (w2, 0)` live; consumes slot `1` → `u3 = (2, false)`).
  4. Call 3 (`rngCap = 8`, `u3 = (2, false)`, `2 < 4`, `writeFlushOk 2 = false`, `sC3 = 0`): **device write/flush failure REACHED whose slot is nevertheless used up** (returns `none`, advances `u4 = (3, false)` while remaining live in-session, and with `recordHitDisk 2 = true` the record is read back as reserved after reload).
  5. Call 4 (`rngCap = 8`, `u4 = (3, false)`, `3 < 4`, `writeFlushOk 3 = true`, `sC4 = 1`): **second live call REACHED** (delivers `some (w4, 0)` live; consumes final slot `3` → `u5 = (4, false)`).
  6. Call 5 (`rngCap = 8`, `u5 = (4, false)`, `nonceNext = 4 = K`, `writeFlushOk 4 = true`, `sC5 = 0`): **capacity-exhausted call REACHED** (refused strictly because `nonceNext = K = 4` even though `writeFlushOk 4 = true` and `stopped = false`; counter stays at `u6 = (4, false)`).

Imports ONLY `Rel2RelBrowser`, `R2LPAllSatRows`, `W32iStdRowsNoPlatform` (ZERO `WrapAspis` in the
transitive import closure).
Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.Rel2

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall HonestCall.Rev2 V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Own3
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Join2 ManySpend.AdaptivePublic
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Inhab3 PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Final
open PTOP.R2L.FixKeys PTOP.R2L.FixStore PTOP.R2L.FixQuick PTOP.R2L.FixChain
open PTOP.R2L.Fix31 PTOP.R2L.Fix31Live PTOP.R2L.Fix31Rel PTOP.R2L.Fix32
open PTOP.R2L.WrapD
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList PvFinal

private abbrev Wire := ManySpend.AttSampler.Wire

private theorem dist_mass_congr_le_rel2Exhibit {α : Type} (L : Law α) (f g : α → Prop) (r b : ℚ)
    (hfg : ∀ d, f d = g d)
    (hle : distributionDistance (L.mass g) r ≤ b) :
    distributionDistance (L.mass f) r ≤ b := by
  have heq : f = g := funext hfg
  rw [heq]
  exact hle

/-! ## 1. Real-Effects Constructors for the Two Exhibited Payments -/

def allSlotsSatRealWithdrawal (std : StdRows3)
    (e1 : Compile.SourceEffects) : RealCompiledPayment :=
  RealCompiledPayment.ofCompiledPayment (allSlotsSatWithdrawal std e1)

def allSlotsSatRealTransfer (std : StdRows3)
    (e2 : Compile.SourceEffects) : RealCompiledPayment :=
  RealCompiledPayment.ofCompiledPayment (allSlotsSatTransfer std e2)

def allSlotsSatRealRows (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) : List RealCompiledPayment :=
  [allSlotsSatRealWithdrawal std e1, allSlotsSatRealTransfer std e2]

theorem allSlotsSatRealWithdrawal_toCompiledPayment (std : StdRows3)
    (e1 : Compile.SourceEffects) :
    (allSlotsSatRealWithdrawal std e1).toCompiledPayment =
      allSlotsSatWithdrawal std e1 := rfl

theorem allSlotsSatRealTransfer_toCompiledPayment (std : StdRows3)
    (e2 : Compile.SourceEffects) :
    (allSlotsSatRealTransfer std e2).toCompiledPayment =
      allSlotsSatTransfer std e2 := rfl

theorem allSlotsSatRealRows_map_toCompiledPayment (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    (allSlotsSatRealRows std e1 e2).map RealCompiledPayment.toCompiledPayment =
      allSlotsSatRows std e1 e2 := rfl

/-- Helper: reconstruct `StdRowsNoPlatform` from the extra adopted `StdRows3` fields
(`iterAll`, `iterAny`, `chunks16`) together with `optBranch` and `harrayMap`. -/
theorem mkStdRowsNoPlatform
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (iterAll : PTOP.R2L.Inhab2.StdSliceIterAll)
    (iterAny : PTOP.R2L.Inhab2.StdSliceIterAny)
    (chunks16 : PTOP.R2L.Inhab3.StdChunks16) :
    PTOP.R2L.W32i.StdRowsNoPlatform where
  iterAll := iterAll
  iterAny := iterAny
  optBranch := optBranch
  arrayMap := stdArrayMapPure_of_arrayMapProver harrayMap
  chunks16 := chunks16

/-! ## 2. Non-Trivial Nonce-File & RNG Schedule Covering All Five Regimes -/

/-- Small capacity parameter `K = 4` for the concrete 6-call exhibit (the `pageNonceFileStore`
model and `privacy_browser_page_release_nonceFile` are generic in `K`, with shipped `K = 65,536`). -/
def rel2ExhibitCapacity : Nat := 4

/-- Secret-independent device write/flush schedule for the exhibit:
slots `0` and `1` succeed; slot `2` fails (device write/flush error, consuming slot `2`);
slot `3` succeeds (filling capacity `K = 4`); slots `≥ 4` would succeed on device I/O so that
refusal at slot `4` is strictly due to capacity exhaustion. -/
def rel2ExhibitWriteFlushOk : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => false
  | _ => true

/-- On a failed write/flush, the complete record may have reached disk (`true` here) and is read
back as reserved after a clean reload. -/
def rel2ExhibitRecordHitDisk : Nat → Bool := fun _ => true

/-- Per-call mid-retry RNG cap schedule for the exhibit:
- Call 0: `1` (mid-retry randomness failure REACHED with `sC0 = 2 > 1`),
- Call 1: `0` (randomness-dead call REACHED with `sC1 = 1 > 0`),
- Call 2: `8` (live call REACHED with `sC2 = 1`, draw-1 failure at `(2, 0, 1)`),
- Call 3: `8` (device write/flush failure REACHED at slot `2 < 4`, consuming slot `2` → `u4 = (3, false)`),
- Call 4: `8` (second live call REACHED on slot `3 < 4`, advancing to `u5 = (4, false)`),
- Call 5: `8` (capacity-exhausted call REACHED at `nonceNext = 4 = K`, counter stays at `u6 = (4, false)`). -/
def rel2ExhibitRngCap : Nat → Nat
  | 0 => 1
  | 1 => 0
  | _ => 8

/-- Per-call, per-attempt, per-draw RNG availability table for the exhibit:
matches `rel2ExhibitRngCap` on slot `0`, and also exhibits a draw-1 failure at `(i=2, k=0, j=1)`. -/
def rel2ExhibitAvail : Nat → Fin 8 → Fin 16 → Bool :=
  fun i k j =>
    if i = 2 ∧ k.val = 0 ∧ j.val = 1 then false
    else decide (k.val < rel2ExhibitRngCap i)

theorem rel2ExhibitAvail_below_slot0 :
    ∀ i (k : Fin 8), k.val < rel2ExhibitRngCap i → rel2ExhibitAvail i k 0 = true := by
  intro i k hlt
  simp [rel2ExhibitAvail, hlt]

theorem rel2ExhibitAvail_fail :
    ∀ i (h : rel2ExhibitRngCap i < 8), rel2ExhibitAvail i ⟨rel2ExhibitRngCap i, h⟩ 0 = false := by
  intro i h
  simp [rel2ExhibitAvail]

theorem rel2ExhibitAvail_eq :
    schedAvail (fun _ _ => true) rel2ExhibitRngCap rel2ExhibitAvail = rel2ExhibitAvail :=
  schedAvail_eq_of_old (fun _ _ => true) rel2ExhibitRngCap rel2ExhibitAvail
    rel2ExhibitAvail_below_slot0 rel2ExhibitAvail_fail

/-- **Five-Regime Reachability Witness**:
On an explicit 6-call allowed campaign (`CBounded C 0 0 6 0`), starting from `PageNonceFileState.empty`
with fixed capacity `K = 4`, `rel2ExhibitWriteFlushOk`, and `rel2ExhibitRngCap`:
1. Call 0 (`rngCap = 1`): `sC0 = 2`, so `some (w0, 1)` is NOT truncated by the store yet IS truncated
   to `none` strictly by `rngCap 0 = 1`; advances to `u1 = (1, false)`.
2. Call 1 (`rngCap = 0`): `sC1 = 1 > 0`, so `some (w1, 0)` is truncated to `none` strictly by
   `rngCap 1 = 0`; leaves `u2 = (1, false)`.
3. Call 2 (`rngCap = 8`, draw-1 failed at `(2, 0, 1)`): `sC2 = 1`, delivering `some (w2, 0)` LIVE
   and advancing to `u3 = (2, false)`.
4. Call 3 (`rngCap = 8`): at slot `2 < K = 4`, `writeFlushOk 2 = false`, so `sC3 = 0`, truncating
   `some (w3, 0)` to `none` strictly by device write/flush failure while NEVERTHELESS consuming slot `2`
   (`u4 = (3, false)`).
5. Call 4 (`rngCap = 8`): at slot `3 < K = 4`, `writeFlushOk 3 = true`, so `sC4 = 1`, delivering
   `some (w4, 0)` LIVE and advancing to `u5 = (4, false)` (capacity reached).
6. Call 5 (`rngCap = 8`): at slot `4 = K`, `writeFlushOk 4 = true` and `stopped = false`, yet
   `ioOk 4 rel2ExhibitWriteFlushOk (4, false) = false` strictly because capacity is used up,
   giving `sC5 = 0`, truncating `some (w5, 0)` to `none`, and keeping `u6 = (4, false)`. -/
theorem rel2Exhibit_regimes_reached_by_allowed_campaign
    {Public Witness Request Q A Ctx : Type}
    (allowedB : Request → Bool)
    (req : Request) (hallow : allowedB req = true)
    (w0 w1 w2 w3 w4 w5 : ManySpend2.AspisPublication.Publication) :
    let ioOk := pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk
    let ioNext := pageNonceFileIoNext rel2ExhibitCapacity
    let aC := aCap (fun _ _ => true)
    let u0 := pageNonceFileAvailState PageNonceFileState.empty
    let sC0 := storeCapFrom ioOk ioNext 8 u0
    let u1 := nextAvailState ioNext (min (rel2ExhibitRngCap 0) aC) sC0 (some (w0, 1)) u0
    let sC1 := storeCapFrom ioOk ioNext 8 u1
    let u2 := nextAvailState ioNext (min (rel2ExhibitRngCap 1) aC) sC1 (some (w1, 0)) u1
    let sC2 := storeCapFrom ioOk ioNext 8 u2
    let u3 := nextAvailState ioNext (min (rel2ExhibitRngCap 2) aC) sC2 (some (w2, 0)) u2
    let sC3 := storeCapFrom ioOk ioNext 8 u3
    let u4 := nextAvailState ioNext (min (rel2ExhibitRngCap 3) aC) sC3 (some (w3, 0)) u3
    let sC4 := storeCapFrom ioOk ioNext 8 u4
    let u5 := nextAvailState ioNext (min (rel2ExhibitRngCap 4) aC) sC4 (some (w4, 0)) u4
    let sC5 := storeCapFrom ioOk ioNext 8 u5
    let u6 := nextAvailState ioNext (min (rel2ExhibitRngCap 5) aC) sC5 (some (w5, 0)) u5
    let C : Campaign Public Witness Request Wire Q A Ctx :=
      .call req true (fun _ =>
        .call req true (fun _ =>
          .call req true (fun _ =>
            .call req true (fun _ =>
              .call req true (fun _ =>
                .call req true (fun _ => .stop true))))))
    let rawObs : Bool × List (Seen Public Request Wire Q A Ctx) :=
      (true, [
        .called req, .reply (some (w0, 1)),
        .called req, .reply (some (w1, 0)),
        .called req, .reply (some (w2, 0)),
        .called req, .reply (some (w3, 0)),
        .called req, .reply (some (w4, 0)),
        .called req, .reply (some (w5, 0))
      ])
    ManySpend.CampaignBound.CBounded C 0 0 6 0 ∧
    sC0 = 2 ∧
    truncateReply sC0 (some (w0, 1)) = some (w0, 1) ∧
    truncateReply (min (min (rel2ExhibitRngCap 0) aC) sC0) (some (w0, 1)) = none ∧
    u1 = (1, false) ∧ sC1 = 1 ∧
    u2 = (1, false) ∧ sC2 = 1 ∧
    u3 = (2, false) ∧ sC3 = 0 ∧
    rel2ExhibitWriteFlushOk 2 = false ∧
    u4 = (3, false) ∧ sC4 = 1 ∧
    u5 = (4, false) ∧ sC5 = 0 ∧
    rel2ExhibitWriteFlushOk 4 = true ∧
    u6 = (4, false) ∧
    rel2ExhibitAvail 2 ⟨0, by decide⟩ ⟨1, by decide⟩ = false ∧
    maskObs allowedB rel2ExhibitRngCap aC ioOk ioNext C 0 u0 rawObs =
      (true, [
        .called req, .reply none,
        .called req, .reply none,
        .called req, .reply (some (w2, 0)),
        .called req, .reply none,
        .called req, .reply (some (w4, 0)),
        .called req, .reply none
      ]) := by
  have haC : aCap (fun _ _ => true) = 8 := rfl
  have hio0 : pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk (0, false) = true := by
    simp [pageNonceFileIoOk, rel2ExhibitCapacity, rel2ExhibitWriteFlushOk]
  have hio1 : pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk (1, false) = true := by
    simp [pageNonceFileIoOk, rel2ExhibitCapacity, rel2ExhibitWriteFlushOk]
  have hio2 : pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk (2, false) = false := by
    simp [pageNonceFileIoOk, rel2ExhibitCapacity, rel2ExhibitWriteFlushOk]
  have hio3 : pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk (3, false) = true := by
    simp [pageNonceFileIoOk, rel2ExhibitCapacity, rel2ExhibitWriteFlushOk]
  have hio4 : pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk (4, false) = false := by
    simp [pageNonceFileIoOk, rel2ExhibitCapacity, rel2ExhibitWriteFlushOk]
  have hnx0 : pageNonceFileIoNext rel2ExhibitCapacity (0, false) = (1, false) := by
    simp [pageNonceFileIoNext, rel2ExhibitCapacity]
  have hnx1 : pageNonceFileIoNext rel2ExhibitCapacity (1, false) = (2, false) := by
    simp [pageNonceFileIoNext, rel2ExhibitCapacity]
  have hnx2 : pageNonceFileIoNext rel2ExhibitCapacity (2, false) = (3, false) := by
    simp [pageNonceFileIoNext, rel2ExhibitCapacity]
  have hnx3 : pageNonceFileIoNext rel2ExhibitCapacity (3, false) = (4, false) := by
    simp [pageNonceFileIoNext, rel2ExhibitCapacity]
  have hnx4 : pageNonceFileIoNext rel2ExhibitCapacity (4, false) = (4, false) := by
    simp [pageNonceFileIoNext, rel2ExhibitCapacity]
  have hsC0 : storeCapFrom (pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk)
      (pageNonceFileIoNext rel2ExhibitCapacity) 8 (pageNonceFileAvailState PageNonceFileState.empty) = 2 := by
    rw [show pageNonceFileAvailState PageNonceFileState.empty = (0, false) from rfl,
      storeCapFrom_succ_of_true _ _ 7 _ hio0, hnx0,
      storeCapFrom_succ_of_true _ _ 6 _ hio1, hnx1,
      storeCapFrom_eq_zero_of_false _ _ 5 _ hio2]
  have hu1 : nextAvailState (pageNonceFileIoNext rel2ExhibitCapacity)
      (min (rel2ExhibitRngCap 0) 8) 2 (some (w0, 1)) (pageNonceFileAvailState PageNonceFileState.empty) = (1, false) := by
    rw [nextAvailState, show usedReservations (min (rel2ExhibitRngCap 0) 8) 2 (some (w0, 1)) = 1 from rfl,
      Function.iterate_one, show pageNonceFileAvailState PageNonceFileState.empty = (0, false) from rfl, hnx0]
  have hsC1 : storeCapFrom (pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk)
      (pageNonceFileIoNext rel2ExhibitCapacity) 8 (1, false) = 1 := by
    rw [storeCapFrom_succ_of_true _ _ 7 _ hio1, hnx1, storeCapFrom_eq_zero_of_false _ _ 6 _ hio2]
  have hu2 : nextAvailState (pageNonceFileIoNext rel2ExhibitCapacity)
      (min (rel2ExhibitRngCap 1) 8) 1 (some (w1, 0)) (1, false) = (1, false) := by
    rw [nextAvailState, show usedReservations (min (rel2ExhibitRngCap 1) 8) 1 (some (w1, 0)) = 0 from rfl,
      Function.iterate_zero, id_eq]
  have hu3 : nextAvailState (pageNonceFileIoNext rel2ExhibitCapacity)
      (min (rel2ExhibitRngCap 2) 8) 1 (some (w2, 0)) (1, false) = (2, false) := by
    rw [nextAvailState, show usedReservations (min (rel2ExhibitRngCap 2) 8) 1 (some (w2, 0)) = 1 from rfl,
      Function.iterate_one, hnx1]
  have hsC3 : storeCapFrom (pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk)
      (pageNonceFileIoNext rel2ExhibitCapacity) 8 (2, false) = 0 := by
    rw [storeCapFrom_eq_zero_of_false _ _ 7 _ hio2]
  have hu4 : nextAvailState (pageNonceFileIoNext rel2ExhibitCapacity)
      (min (rel2ExhibitRngCap 3) 8) 0 (some (w3, 0)) (2, false) = (3, false) := by
    rw [nextAvailState, show usedReservations (min (rel2ExhibitRngCap 3) 8) 0 (some (w3, 0)) = 1 from rfl,
      Function.iterate_one, hnx2]
  have hsC4 : storeCapFrom (pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk)
      (pageNonceFileIoNext rel2ExhibitCapacity) 8 (3, false) = 1 := by
    rw [storeCapFrom_succ_of_true _ _ 7 _ hio3, hnx3, storeCapFrom_eq_zero_of_false _ _ 6 _ hio4]
  have hu5 : nextAvailState (pageNonceFileIoNext rel2ExhibitCapacity)
      (min (rel2ExhibitRngCap 4) 8) 1 (some (w4, 0)) (3, false) = (4, false) := by
    rw [nextAvailState, show usedReservations (min (rel2ExhibitRngCap 4) 8) 1 (some (w4, 0)) = 1 from rfl,
      Function.iterate_one, hnx3]
  have hsC5 : storeCapFrom (pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk)
      (pageNonceFileIoNext rel2ExhibitCapacity) 8 (4, false) = 0 := by
    rw [storeCapFrom_eq_zero_of_false _ _ 7 _ hio4]
  have hu6 : nextAvailState (pageNonceFileIoNext rel2ExhibitCapacity)
      (min (rel2ExhibitRngCap 5) 8) 0 (some (w5, 0)) (4, false) = (4, false) := by
    rw [nextAvailState, show usedReservations (min (rel2ExhibitRngCap 5) 8) 0 (some (w5, 0)) = 1 from rfl,
      Function.iterate_one, hnx4]
  dsimp only
  rw [haC, hsC0, hu1, hsC1, hu2, hsC1, hu3, hsC3, hu4, hsC4, hu5, hsC5, hu6]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [rel2ExhibitAvail], ?_⟩
  · refine ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ =>
      ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩⟩⟩⟩⟩
  · simp only [maskObs, hallow, ↓reduceIte, hsC0, hu1, hsC1, hu2, hu3, hsC3, hu4, hsC4, hu5, hsC5]
    rfl

/-! ## 3. Single Full Two-Real-Payments Release Exhibit (`PTOP.R2L.Rel2.privacy_two_exhibited_payments_browser_page_release`) -/

theorem privacy_two_exhibited_payments_browser_page_release
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zZeroize : ZeroizingArray32ZeroizeRow)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
      ((allSlotsSatRows std.toStdRows3 e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 e1 e2
    let c0 := allSlotsSatWithdrawal std.toStdRows3 e1
    let h0 := allSlotsSatRows_h0 std.toStdRows3 e1 e2
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_returned std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_weights_total std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_evaluation_total std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
        PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
        PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rel2ExhibitRngCap (aCap (fun _ _ => true))
      (pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk)
      (pageNonceFileIoNext rel2ExhibitCapacity)
      C 0 (pageNonceFileAvailState PageNonceFileState.empty)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore
      (fun _ _ => true)
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        PageNonceFileState.empty
        (pageNonceFileStore rel2ExhibitCapacity rel2ExhibitWriteFlushOk rel2ExhibitRecordHitDisk)
        rel2ExhibitAvail failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rel2ExhibitRngCap (aCap (fun _ _ => true))
          (pageNonceFileIoOk rel2ExhibitCapacity rel2ExhibitWriteFlushOk)
          (pageNonceFileIoNext rel2ExhibitCapacity)
          C 0 (pageNonceFileAvailState PageNonceFileState.empty)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p 0 := by
  have hcard0 : (pageNonceFileSeen PageNonceFileState.empty).card = 0 := by
    rw [pageNonceFileSeen_empty]
    rfl
  have h0_real :
      allSlotsSatRealWithdrawal std.toStdRows3 e1 ∈
        allSlotsSatRealRows std.toStdRows3 e1 e2 :=
    List.mem_cons_self
  have hdistinct_real :
      (allSlotsSatRealRows std.toStdRows3 e1 e2).Pairwise
        (fun a b => anyPub a.toCompiledPayment ≠ anyPub b.toCompiledPayment) :=
    (List.pairwise_map (f := RealCompiledPayment.toCompiledPayment)
      (R := fun a b => anyPub a ≠ anyPub b)).mp
      (allSlotsSatRows_hdistinct std.toStdRows3 e1 e2)
  have hbase :=
    privacy_browser_page_release_nonceFile
      (allSlotsSatRealRows std.toStdRows3 e1 e2)
      (allSlotsSatRealWithdrawal std.toStdRows3 e1)
      h0_real hdistinct_real
      harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted
      std.toStdRows3.optBranch revBits tryReserveContents sortTotal dedupTotal
      mt1 mt2 mt3 hclone hopt64 hunwrap zZeroize
      wrap32 wrap64 row32 row64 hasref32
      rel2ExhibitCapacity PageNonceFileState.empty
      rel2ExhibitWriteFlushOk rel2ExhibitRecordHitDisk
      hAlloc57 halloc havail8
      (fun r hr => allSlotsSatRows_weights_total std.toStdRows3 e1 e2
        r.toCompiledPayment (List.mem_map_of_mem hr))
      (fun r hr => allSlotsSatRows_evaluation_total std.toStdRows3 e1 e2
        r.toCompiledPayment (List.mem_map_of_mem hr))
      (fun r hr => allSlotsSatRows_returned std.toStdRows3 e1 e2
        r.toCompiledPayment (List.mem_map_of_mem hr))
      (fun _ _ => true)
      (fun r hr => allSlotsSatRows_hA std.toStdRows3 e1 e2
        r.toCompiledPayment (List.mem_map_of_mem hr))
      rel2ExhibitRngCap rel2ExhibitAvail failure
      ownWallet ownEffects cost charges exposed D q k n p outside tailSeed base program
      C' hclass' test
  refine le_trans (dist_mass_congr_le_rel2Exhibit _ _ _ _ _ ?_ hbase)
    (le_of_eq (congrArg (releasePrivacyBound q k n p) hcard0))
  intro d
  rw [rel2ExhibitAvail_eq]
  rfl

end PTOP.R2L.Rel2
end
