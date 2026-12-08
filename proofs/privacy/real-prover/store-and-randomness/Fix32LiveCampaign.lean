import Fix32LivePerCall
import Fix31LiveCampaign

/-!
# Fix32LiveCampaign — Slot-0 `havBelow` Campaign Observation Lockstep & Draw-1 Failure Witness

Re-proves `emittedQuickCampaignObsStore_eq_maskObs_of_fresh_nonzero` with `havBelow` weakened
to slot `0` only (`∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0`), and proves
`draw1FailAvail_satisfies_slot0_rngCap`, certifying that Audit 32's exact per-call draw-1
entropy failure (`Audit32.draw1FailAvail`) satisfies the weakened `(havBelow, havFail)`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

noncomputable section
namespace PTOP.R2L.Fix32

open scoped BigOperators
open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall HonestCall.Rev2 V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicProvider
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3
open PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.Fix31Live
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList PvFinal

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic Compile.publicTemplate CompileB.sourceTerminal
  compactProofVecOfPublication PVSim.Prelude.reserve PTOP.R2L.Repair.modelNonceStore
  PTOP.R2L.FixStore.honestCallStore21 PTOP.R2L.FixStore.emittedRetryReplyAndStoreGen
  PVSim.Causal.honestCallGuarded21

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. Audit 32 Counterexample Witness Satisfies Slot-0 `havBelow` -/

/-- Audit 32's exact per-call draw-1 entropy failure (`Audit32Check.lean:54`):
draw 1 of attempt 0 on call 0 fails while draw 0 succeeds everywhere. -/
def draw1FailAvail : Nat → Fin 8 → Fin 16 → Bool :=
  fun i k j => !(decide (i = 0 ∧ k.val = 0 ∧ j.val = 1))

/-- Positive witness: `draw1FailAvail` satisfies slot-0 `(havBelow, havFail)` with
`rngCap := fun _ => 8` and `A := fun _ _ => true`. -/
theorem draw1FailAvail_satisfies_slot0_rngCap :
    (∀ i (k : Fin 8), k.val < 8 → draw1FailAvail i k 0 = true) ∧
    (∀ i (h : 8 < 8), draw1FailAvail i ⟨8, h⟩ 0 = false) := by
  refine ⟨?_, fun _ h => absurd h (Nat.lt_irrefl 8)⟩
  intro i k _
  simp [draw1FailAvail]

/-! ## 2. Campaign Observation Equality on `KeysFresh ∧ NonZeroTape0Aux` (Slot-0 `havBelow`) -/

/-- **Campaign-Level Equality (Slot-0 `havBelow`, Zero `permDraw`)**:
Matches `Fix31Live.emittedQuickCampaignObsStore_eq_maskObs_of_fresh_nonzero`, weakened to
slot-0-only `havBelow`. -/
theorem emittedQuickCampaignObsStore_eq_maskObs_of_fresh_nonzero {S U : Type}
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide (compiledRows (anyTable U')) fallback entry mu nu epsChk)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (A : Nat → Fin 16 → Bool)
    (hA' : ∀ c ∈ U', ∀ t, (c.effects.data t).available = A t)
    (tg : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (availState : S → U)
    (ioOk : U → Bool) (ioNext : U → U)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (returned : ∀ c ∈ U', I3.CompileReturn32 c.payment c.compiled)
    (htg : ∀ c ∈ U', c.effects.traceGuard = realModelTraceGuard)
    (haw : ∀ c ∈ U', ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ c ∈ U', ∀ q, c.effects.allocateEvaluation q = true)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (q k n p : Nat)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U'))))
    (hcf : CampaignFresh (seen s0) n d)
    (hnz : ∀ i : Fin n, BatchNonZeroTape0 (d.samplerCoins i.val).realCoins) :
    let rows := compiledRows (anyTable U')
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      tg realModelGuard4 realModelNonDegenerateCheck cost charges (payloadSerializer compactProofVecOfPublication) exposed
    emittedQuickCampaignObsStore U' fallback entry rel s0 stStore avail failure dupAbort env C d =
      maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
        (pobservation (pexecution RPq env .real () C_mask d)) := by
  intro rows allowedB C_mask RPq
  let callS : Nat → Unit → ManySpend.Request → AspisRR.Public → Hash →
      WireMulti.Seed rows → S → Reply Wire × S :=
    fun i _ _ x H sc store =>
      if dupAbort && decide (∃ a b : Fin 8, a ≠ b ∧
          (publicCoins sc.realCoins a.val).1 = (publicCoins sc.realCoins b.val).1) then
        (none, store)
      else
        let idx := Multi.lookup rows fallback x
        emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
          (compiledPubOf U' idx) (compiledOfTable U' idx)
          (avail i) (failure i) x H sc.realCoins store
  let callM : Nat → Unit → ManySpend.Request → AspisRR.Public → Hash →
      WireMulti.Seed rows → Store → Reply Wire × Store :=
    fun _ _ _ x H sc store =>
      let idx := Multi.lookup rows fallback x
      let z := AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21
          (withCoins50 (quickNDModel (rowQuickInputAllSlots rows realModelGuard4 idx)
            realModelNonDegenerateCheck) sc.realCoins) store)
      (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x sc.realCoins z.2, z.2.store)
  let priorNonces : Nat → Finset State := fun i =>
    (Finset.range i).biUnion fun t => batchNonces (d.samplerCoins t).realCoins
  let Inv : Nat → S → Store → Prop := fun i st ms =>
    seen st ⊆ seen s0 ∪ priorNonces i ∧ pairStoreSeen ms ⊆ priorNonces i
  have hInv0 : Inv 0 s0 ([] : Store) := by
    refine ⟨?_, ?_⟩
    · simp [priorNonces]
    · simp [pairStoreSeen]
  have hprior_sub : ∀ i, priorNonces i ⊆ priorNonces (i + 1) := by
    intro i x hx
    rcases Finset.mem_biUnion.mp hx with ⟨t, ht, hxt⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), hxt⟩
  have hprior_succ : ∀ i, priorNonces (i + 1) = priorNonces i ∪ batchNonces (d.samplerCoins i).realCoins := by
    intro i
    ext x
    simp only [priorNonces, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨t, ht, hxt⟩
      by_cases hti : t = i
      · exact Or.inr (hti ▸ hxt)
      · exact Or.inl ⟨t, by omega, hxt⟩
    · rintro (⟨t, ht, hxt⟩ | hxi)
      · exact ⟨t, by omega, hxt⟩
      · exact ⟨i, by omega, hxi⟩
  have hbatchFresh : ∀ i (hi : i < n) st ms, Inv i st ms →
      BatchFresh (seen st ∪ pairStoreSeen ms) (d.samplerCoins i).realCoins := by
    intro i hi st ms hInv
    refine ⟨?_, ?_⟩
    · intro k hm
      rcases Finset.mem_union.mp hm with hmS | hmM
      · rcases Finset.mem_union.mp (hInv.1 hmS) with hm0 | hmp
        · exact hcf.1 ⟨i, hi⟩ k hm0
        · rcases Finset.mem_biUnion.mp hmp with ⟨t, ht, hxt⟩
          have htlt : t < i := Finset.mem_range.mp ht
          rcases Finset.mem_image.mp hxt with ⟨j, _, hj⟩
          exact hcf.2 ⟨i, hi⟩ ⟨t, by omega⟩ k j (by intro h; have := congrArg (fun p => p.1.val) h; dsimp at this; omega) hj.symm
      · rcases Finset.mem_biUnion.mp (hInv.2 hmM) with ⟨t, ht, hxt⟩
        have htlt : t < i := Finset.mem_range.mp ht
        rcases Finset.mem_image.mp hxt with ⟨j, _, hj⟩
        exact hcf.2 ⟨i, hi⟩ ⟨t, by omega⟩ k j (by intro h; have := congrArg (fun p => p.1.val) h; dsimp at this; omega) hj.symm
    · intro a b hab heq
      exact hcf.2 ⟨i, hi⟩ ⟨i, hi⟩ a b (by intro h; exact hab (congrArg Prod.snd h)) heq
  have hnodup : ∀ i (hi : i < n),
      decide (∃ a b : Fin 8, a ≠ b ∧
        (publicCoins (d.samplerCoins i).realCoins a.val).1 =
        (publicCoins (d.samplerCoins i).realCoins b.val).1) = false := by
    intro i hi
    rw [decide_eq_false_iff_not]
    rintro ⟨a, b, hab, heq⟩
    exact hcf.2 ⟨i, hi⟩ ⟨i, hi⟩ a b (by intro h; exact hab (congrArg Prod.snd h)) heq
  have hloop_eq := campaignLoopGen_eq_maskObs_of_inv
    (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
    allowedB
    (fun _ r => by simp [allowedB])
    rel.relation callS callM availState rngCap (aCap A) ioOk ioNext n Inv env d
    (by
      intro i hi c req st ms hall hInv
      let idx := Multi.lookup rows fallback req.publicInput
      let cp := (anyTable U')[idx]
      have hcp : cp ∈ U' := anyTable_mem U' idx
      have hidx : idx = entry req.note := Multi.allowed_lookup rows fallback entry (anyTable_distinct U') req hall
      have hx : req.publicInput = (rows idx).publicInput := by rw [hall.2, hidx]
      have hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 cp.payment cp.compiled)) = true := by
        have h1 : sourcePublicCheck (rows idx).publicInput = true := hx ▸ hall.1
        exact h1
      have hvalid : WitnessValid Compile.maskPivot (rows idx).protocol.g (rows idx).protocol.base
          (protocolLayout (rows idx).protocol) (rows idx).protocol.words (rows idx).protocol.tower
          (rows idx).protocol.terminal (rows idx).publicInput (rows idx).witness := by
        have hv := side.familyValid req hall
        dsimp only [Multi.scheduleFamily] at hv
        rw [← hidx] at hv
        change WitnessValid Compile.maskPivot (rows idx).protocol.g (rows idx).protocol.base
          (protocolLayout (rows idx).protocol) (rows idx).protocol.words (rows idx).protocol.tower
          (rows idx).protocol.terminal req.publicInput (rows idx).witness at hv
        rw [hx] at hv
        exact hv
      have hstep := PTOP.R2L.Fix32.oneCall_live_step_general cp stStore seen availState ioOk ioNext wc
        platform mapRow contents_exact reserve72
        hco htz hrange hpair sortTotal sortAdopted
        dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
        hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
        wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
        A (haw cp hcp) (hae cp hcp) (returned cp hcp) (htg cp hcp)
        (fun kf => hA' cp hcp kf.val) hwf hvalid
        (rngCap i) (avail i) (havBelow i) (havFail i) (failure i)
        req.publicInput d.oracle (d.samplerCoins i).realCoins st ms
        (hbatchFresh i hi st ms hInv) (hnz ⟨i, hi⟩)
      have hcallS_eq : callS i c req req.publicInput d.oracle (d.samplerCoins i) st =
          emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
            (I3.publicOf32 cp.payment cp.compiled) cp.compiled
            (avail i) (failure i) req.publicInput d.oracle (d.samplerCoins i).realCoins st := by
        dsimp only [callS]
        rw [hnodup i hi, Bool.and_false]
        rfl
      have hcallM_eq : callM i c req req.publicInput d.oracle (d.samplerCoins i) ms =
          (let z := AspisV8R19.MemoizedProgramLaw.eval d.oracle
            (honestCallGuarded21
              (withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
                (d.samplerCoins i).realCoins) ms)
          (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication)
            req.publicInput (d.samplerCoins i).realCoins z.2, z.2.store)) := by
        have hrow_eq : rowQuickInputAllSlots rows realModelGuard4 idx = rowOf cp realModelGuard4 := rfl
        have hqnd_eq : quickNDModel (rowOf cp realModelGuard4) realModelNonDegenerateCheck =
            { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } := rfl
        dsimp only [callM]
        rw [hrow_eq, hqnd_eq]
      dsimp only
      rw [hcallS_eq, hcallM_eq]
      refine ⟨hstep.1, hstep.2.1, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_union.mp (hstep.2.2.1 hy) with hst | hbn
        · rcases Finset.mem_union.mp (hInv.1 hst) with h0 | hpr
          · exact Finset.mem_union_left _ h0
          · exact Finset.mem_union_right _ (hprior_sub i hpr)
        · exact Finset.mem_union_right _ (by rw [hprior_succ i]; exact Finset.mem_union_right _ hbn)
      · intro y hy
        rcases Finset.mem_union.mp (hstep.2.2.2 hy) with hms | hbn
        · exact hprior_sub i (hInv.2 hms)
        · rw [hprior_succ i]; exact Finset.mem_union_right _ hbn)
    (by
      intro i st ms hInv
      exact ⟨hInv.1.trans (Finset.union_subset_union_right (hprior_sub i)),
        hInv.2.trans (hprior_sub i)⟩)
    C () s0 ([] : Store) 0 0 0 q k n p (by omega) hclass hInv0
  have hreal_rhs := ManySpend.Quick.AllSlots.real_quickProviderAllSlots_obs_eq_with_call rows fallback entry
    (anyTable_distinct U') side rel blankStore blankStore A tg realModelGuard4
    realModelNonDegenerateCheck cost charges (payloadSerializer compactProofVecOfPublication)
    exposed
    (fun idx x H pc store =>
      let z := AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21
          (withCoins50 (quickNDModel (rowQuickInputAllSlots rows realModelGuard4 idx)
            realModelNonDegenerateCheck) pc) store)
      (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x pc z.2, z.2.store))
    (fun _ _ _ _ _ => rfl)
    env C_mask d
  change campaignLoopGen _ _ _ callS env d C () s0 0 0 0 = _
  rw [hloop_eq]
  exact congrArg (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)) hreal_rhs

end PTOP.R2L.Fix32
end
