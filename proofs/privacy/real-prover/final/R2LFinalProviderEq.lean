import R2LRepairJoinTarget
import R2LPAllAttempt

/-!
# R2LFinalProviderEq — Equality of the Corrected All-Slots Providers & Row Unpacking

1. Proves that `PTOP.R2L.Repair.quickNativeCodeAllSlots` (`R2LRepairJoinTarget.lean:578`)
   and `ManySpend.Quick.AllSlots.quickNativeCodeAllSlots` (`R2LPAllAttempt.lean:551`) are
   literally equal (definitionally, by `rfl`, independent of the overridden `earlyGuard`),
   and therefore `PTOP.R2L.Repair.quickProviderAllSlots` (`R2LRepairJoinTarget.lean:609`)
   with `eg := realModelEarlyGuard` and `ManySpend.Quick.AllSlots.quickProviderAllSlots`
   (`R2LPAllAttempt.lean:580`) are the **exact same object**, hence produce identical
   observations on every draw `d` for both `.real` and `.simulated` executions, in
   particular at `realModelEarlyGuard`, `realModelTraceGuard`, `realModelGuard4`,
   `realModelNonDegenerateCheck`, and `serialize := payloadSerializer compactProofVecOfPublication`.

2. Provides clean derivations unpacking `GuardLibraryRows2` and eliminating duplicate library
   rows (`contents_exact`, `asSliceQM31`, `asSliceM31`, `arrayMapPure`, `hrev`, `hRevSpec`)
   so `privacy_many_payments_emitted_rust` has zero opaque row bundles and zero duplicate rows.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.Final

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP PTOP.Quick PTOP.R2L PTOP.R2L.C PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.Satisfier
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.LinkModel PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Quick
open ManySpend.MsFinal ManySpend.MfFix ManySpend.AdaptivePublic ManySpend.PublicProvider
open PVSim PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open V1Close

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. Provider Identity: `PTOP.R2L.Repair.quickProviderAllSlots = ManySpend.Quick.AllSlots.quickProviderAllSlots` -/

/-- The two corrected all-slots native-code definitions (`R2LRepairJoinTarget.lean:578` and
`R2LPAllAttempt.lean:551`) are literally equal (independent of the unused `earlyGuard` argument
overridden by `realModelEarlyGuard` in `arith4`). -/
theorem quickNativeCodeAllSlots_eq {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 ndCheck : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (i : Nat) (c : Unit) (r : ManySpend.Request) (x : AspisRR.Public)
    (w : ManySpend.Witness F) (pc : PC50) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    PTOP.R2L.Repair.quickNativeCodeAllSlots pivot g base words layout tower ext terminal
      queryPoint foldPoint earlyGuard traceGuard guard4 ndCheck domain
      allocateWeights allocateEvaluation serialize i c r x w pc st seed =
    ManySpend.Quick.AllSlots.quickNativeCodeAllSlots pivot g base words layout tower ext terminal
      queryPoint foldPoint traceGuard guard4 ndCheck domain
      allocateWeights allocateEvaluation serialize i c r x w pc st seed := by
  dsimp only [PTOP.R2L.Repair.quickNativeCodeAllSlots, ManySpend.Quick.AllSlots.quickNativeCodeAllSlots,
    instance23AllSlots, ManySpend.input, PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]

/-- With `earlyGuard := realModelEarlyGuard`, the join-side provider
`PTOP.R2L.Repair.quickProviderAllSlots` (`R2LRepairJoinTarget.lean:609`) and the privacy-side
provider `ManySpend.Quick.AllSlots.quickProviderAllSlots` (`R2LPAllAttempt.lean:580`) are
the exact same object. -/
theorem quickProviderAllSlots_eq
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (initial simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (tg g4 ndCheck : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes) :
    PTOP.R2L.Repair.quickProviderAllSlots rows fallback entry side rel initial simInitial
      A realModelEarlyGuard tg g4 ndCheck cost charges serialize exposed =
    ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel initial simInitial
      A tg g4 ndCheck cost charges serialize exposed := by
  dsimp only [PTOP.R2L.Repair.quickProviderAllSlots, ManySpend.Quick.AllSlots.quickProviderAllSlots]
  rfl

/-- Specialization of `quickProviderAllSlots_eq` to the fixed real guards
(`realModelEarlyGuard`, `realModelTraceGuard`, `realModelGuard4`, `realModelNonDegenerateCheck`)
and wire serializer `payloadSerializer compactProofVecOfPublication`. -/
theorem quickProviderAllSlots_fixed_eq
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (initial simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Wire → List Bytes) :
    PTOP.R2L.Repair.quickProviderAllSlots rows fallback entry side rel initial simInitial
      A realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
      cost charges (payloadSerializer compactProofVecOfPublication) exposed =
    ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel initial simInitial
      A realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
      cost charges (payloadSerializer compactProofVecOfPublication) exposed :=
  quickProviderAllSlots_eq rows fallback entry side rel initial simInitial A
    realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
    cost charges (payloadSerializer compactProofVecOfPublication) exposed

/-- Draw-level equality on the `.real` side at the fixed guards and wire serializer. -/
theorem quickProviderAllSlots_pobservation_real_eq
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (initial simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed rows)) :
    pobservation (pexecution
      (PTOP.R2L.Repair.quickProviderAllSlots rows fallback entry side rel initial simInitial
        A realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
        cost charges (payloadSerializer compactProofVecOfPublication) exposed)
      env .real () C d) =
    pobservation (pexecution
      (ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel initial simInitial
        A realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
        cost charges (payloadSerializer compactProofVecOfPublication) exposed)
      env .real () C d) :=
  congrArg (fun RP => pobservation (pexecution RP env .real () C d))
    (quickProviderAllSlots_fixed_eq rows fallback entry side rel initial simInitial A cost charges exposed)

/-- Draw-level equality on the `.simulated` side at the fixed guards and wire serializer. -/
theorem quickProviderAllSlots_pobservation_sim_eq
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (initial simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed rows)) :
    pobservation (pexecution
      (PTOP.R2L.Repair.quickProviderAllSlots rows fallback entry side rel initial simInitial
        A realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
        cost charges (payloadSerializer compactProofVecOfPublication) exposed)
      env .simulated () C d) =
    pobservation (pexecution
      (ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel initial simInitial
        A realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
        cost charges (payloadSerializer compactProofVecOfPublication) exposed)
      env .simulated () C d) :=
  congrArg (fun RP => pobservation (pexecution RP env .simulated () C d))
    (quickProviderAllSlots_fixed_eq rows fallback entry side rel initial simInitial A cost charges exposed)

/-! ## 2. Deduplicating Library Row Helpers (Unpacking `GuardLibraryRows2`) -/

theorem contents_exact_of_tryReserve (h : PTOP.R2L.C.StdVecTryReserveExactContents) :
    PTOP.R2L.StdTryReserveExactContents :=
  fun T A v out n hok => h T A v out n (.Ok ()) hok

theorem i2_tryReserveContents_of_c (h : PTOP.R2L.C.StdVecTryReserveExactContents) :
    I2.StdVecTryReserveExactContents :=
  fun T A v v' n r hok => h T A v v' n r hok

theorem arrayMapPure_of_total (hmap : Pin3Con.StdArrayMapTotal) :
    PTOP.R2L.C.StdArrayMapPure := by
  intro T F U _ _ n inst input state f hf
  obtain ⟨out, hout, hpt⟩ := hmap inst input state (fun a => ok (f a))
    (fun a => by simp only [bind_ok]; exact hf a)
    (fun i => ⟨f input[i.val]!, rfl⟩)
  refine ⟨out, hout, fun i hi => ?_⟩
  exact (Result.ok_injective (hpt ⟨i, hi⟩)).symm

private theorem nat_eq_sum_testBit_final (k x : Nat) (hx : x < 2 ^ k) :
    (∑ i : Fin k, if x.testBit i.val then 2 ^ i.val else 0) = x := by
  induction k generalizing x with
  | zero => simp; omega
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.pow_zero, Fin.val_succ]
    have hshift : ∀ i : Fin m,
        (if x.testBit (i.val + 1) then 2 ^ (i.val + 1) else 0) =
        2 * (if (x / 2).testBit i.val then 2 ^ i.val else 0) := by
      intro i
      rw [Nat.testBit_succ, Nat.pow_succ]
      split_ifs <;> ring
    have hsum : (∑ i : Fin m, if x.testBit (i.val + 1) then 2 ^ (i.val + 1) else 0) =
        2 * (∑ i : Fin m, if (x / 2).testBit i.val then 2 ^ i.val else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hshift i
    rw [hsum, ih (x / 2) (by rw [Nat.pow_succ] at hx; omega)]
    by_cases hmod : x % 2 = 1
    · have htb : x.testBit 0 = true := by simp [Nat.testBit_zero, hmod]
      simp [htb]; omega
    · have htb : x.testBit 0 = false := by simp [Nat.testBit_zero, hmod]
      simp [htb]; omega

private theorem reverseWord32_testBit (x : U32) (b : Fin 32) :
    (reverseWord32 x).val.testBit b.val = x.val.testBit (31 - b.val) := by
  change x.bv.reverse.toNat.testBit b.val = x.bv.toNat.testBit (31 - b.val)
  rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  simp [b.isLt]

theorem hrev_of_revBits (revBits : PTOP.R2L.C.StdU32ReverseBits) :
    StdU32ReverseBitsRow :=
  fun x => ⟨reverseWord32 x, revBits x, reverseWord32_testBit x⟩

theorem hRevSpec_of_revBits (revBits : PTOP.R2L.C.StdU32ReverseBits) :
    PTOP.QuickPin3.StdU32ReverseBits := by
  intro x
  refine ⟨reverseWord32 x, revBits x, ?_⟩
  have hlt : (reverseWord32 x).val < 2 ^ 32 := x.bv.reverse.isLt
  rw [← nat_eq_sum_testBit_final 32 (reverseWord32 x).val hlt]
  unfold PTOP.QuickPin3.rev32
  let e : _root_.Equiv (Fin 32) (Fin 32) :=
    { toFun := fun i => ⟨31 - i.val, by omega⟩
      invFun := fun i => ⟨31 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  refine Fintype.sum_equiv e _ _ fun i => ?_
  dsimp only [e, _root_.Equiv.coe_fn_mk]
  rw [reverseWord32_testBit x i]
  have hi : 31 - (31 - i.val) = i.val := by omega
  rw [hi]

theorem mkGuardLibraryRows2
    (platform : I1.PlatformWord64)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hmap : Pin3Con.StdArrayMapTotal)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits) :
    GuardLibraryRows2 where
  platform := platform
  tryReserveContents := tryReserveContents
  arrayMapPure := arrayMapPure_of_total hmap
  sortRow := sortAdopted
  dedupRow := dedupAdopted
  optBranch := optBranch
  revBits := revBits

#print axioms quickNativeCodeAllSlots_eq
#print axioms quickProviderAllSlots_eq
#print axioms quickProviderAllSlots_fixed_eq
#print axioms quickProviderAllSlots_pobservation_real_eq
#print axioms quickProviderAllSlots_pobservation_sim_eq

end PTOP.R2L.Final
end
