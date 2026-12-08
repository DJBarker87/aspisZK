import R2LRepairJoinTarget
import QuickRealUncond
import AspisRRIdxGameModel
import AspisRRIdxGameQuick

/-! Step (2a) of job jn1/jn1b: Per-call equality between the emitted Rust prover (`Femitted`)
and the corrected all-slots model call (`FmodelAllSlots`) on every allowed request of a
compiled schedule under the quick-check guard4 setting, using
`R2LRepairJoinTarget.emittedRetryReplyAndStore_eq_model_quick_allSlots`,
`QuickRealUncond.quickSufficient_real_uncond`, and
`AspisRRIdxGame.honestCallGuarded21_quick_nativeReply`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRREmit

open Classical
open V1Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Prelude PVSim.Causal
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.Quick
open HonestCall HonestCall.Rev2
open AspisRRIdxGame

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication

/-- Corrected all-slots functional model call for a table of rows: identical to
`AspisRRIdxGame.Fmodel`, except `helper` uses `helperAllSlots23` and `arith4` uses
`realModelEarlyGuard` (matching `R2LRepairHelperModel.rowQuickInputAllSlots`). -/
def FmodelAllSlots {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (serialize : PVSim.Causal.Serializer8) : IdxHonestFn :=
  fun r H pc store =>
    let x := r.publicInput
    let w := Multi.scheduleFamily rows entry r.note
    let j := Multi.lookup rows fallback x
    let row := rows j
    let P := row.protocol
    let baseInput := ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
      P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      row.aw row.ae w x row.wallet.history
    let allSlotsInput :=
      { baseInput with
        helper := helperAllSlots23 pivot P.g (protocolLayout P)
          (canonicalRep22 P.base P.words P.tower) w.pre w.index w.variant
        arith4 := arithmetic423 pivot P.g P.base (protocolLayout P)
          P.words P.tower (canonicalRep22 P.base P.words P.tower)
          w.pre w.index w.variant P.terminal realModelEarlyGuard }
    let z := AspisV8R19.MemoizedProgramLaw.eval H
      (honestCallGuarded21 (withCoins50 allSlotsInput pc) store)
    (ManySpend.AttProvider.nativeReply serialize x pc z.2, z.2.store)

private theorem rowQuickInputAllSlots_with_guard4
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (j : Fin m)
    (g4₁ g4₂ : PublicChallenges7 → Bool) :
    { rowQuickInputAllSlots rows g4₁ j with guard4 := g4₂ } =
      { ManySpend.input pivot (rows j).protocol.g (rows j).protocol.base
          (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
          (rows j).protocol.ext (rows j).protocol.terminal (rows j).protocol.domain
          (rows j).protocol.queryPoint (rows j).protocol.foldPoint
          (rows j).protocol.earlyGuard (rows j).protocol.traceGuard g4₂
          (rows j).aw (rows j).ae (rows j).witness (rows j).publicInput
          (rows j).wallet.history with
        helper := helperAllSlots23 pivot (rows j).protocol.g
          (protocolLayout (rows j).protocol)
          (canonicalRep22 (rows j).protocol.base (rows j).protocol.words (rows j).protocol.tower)
          (rows j).witness.pre (rows j).witness.index (rows j).witness.variant
        arith4 := arithmetic423 pivot (rows j).protocol.g (rows j).protocol.base
          (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
          (canonicalRep22 (rows j).protocol.base (rows j).protocol.words (rows j).protocol.tower)
          (rows j).witness.pre (rows j).witness.index (rows j).witness.variant
          (rows j).protocol.terminal realModelEarlyGuard } := rfl

/-- Emitted Rust prover per row for a compiled payment schedule, returning `(Reply WireI × Store)`. -/
def Femitted
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (stStore : StateOnlyMaskNonceStore Store)
    (failure : Fin schedule.length → Fin 8 → Fin 16 → getrandom_1.error.Error) : IdxHonestFn :=
  fun r H pc store =>
    let j := Multi.lookup (compiledRows schedule) fallback r.publicInput
    let c := schedule[j]
    emittedRetryReplyAndStore stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      (I3.publicOf32 c.payment c.compiled) c.compiled
      (fun k : Fin 8 => (c.effects.data k.val).available) (failure j)
      r.publicInput H pc store

/-- The `I2` try-reserve-exact contents row implies the narrower `Ok ()`-only contents
row consumed by the emitted-prover bridge theorems. -/
theorem weakReserve_of_i2 (h : I2.StdVecTryReserveExactContents) :
    PTOP.R2L.StdTryReserveExactContents :=
  fun T A v out n hok => h T A v out n (.Ok ()) hok

/-- On every allowed request of a compiled schedule with distinct public inputs and the
quick-check guard setting (`traceGuard = realModelTraceGuard` and
`guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch`), the emitted Rust
prover `Femitted` equals the corrected all-slots model call `FmodelAllSlots`. -/
theorem Femitted_eq_FmodelAllSlots
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore Store)
    -- Platform
    (platform : I1.PlatformWord64)
    -- Adopted 64-bit Rust stdlib rows (`I1`/`I2`/`I3`/AspisContracts)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    
    
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    -- Named monomorphic Rust stdlib, `zeroize`, and nonce-store trait rows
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
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (PTOP.R2L.sourceState digest) (PTOP.R2L.sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (PTOP.R2L.sourceState digest) (PTOP.R2L.sourceState nonce) = ok (true, ns))
    -- Finite host allocation success & model allocation flags
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, schedule[i].effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, schedule[i].effects.allocateEvaluation q = true)
    -- Payment compilation & quick-check effect settings
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (htg : ∀ i : Fin schedule.length, schedule[i].effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      schedule[i].effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (failure : Fin schedule.length → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (r : ManySpend.Request)
    (hallow : Allowed (Multi.schedulePolicy (compiledRows schedule) entry) r)
    (H : Hash) (pc : PC50) (store : Store) :
    Femitted schedule fallback stStore failure r H pc store =
      FmodelAllSlots (compiledRows schedule) fallback entry
        (payloadSerializer compactProofVecOfPublication) r H pc store := by
  let rows := compiledRows schedule
  let j := Multi.lookup rows fallback r.publicInput
  let c := schedule[j]
  have hidx : j = entry r.note :=
    Multi.allowed_lookup rows fallback entry distinct r hallow
  have hx : r.publicInput = (rows j).publicInput := by
    rw [hallow.2, hidx]
  have hw : Multi.scheduleFamily rows entry r.note = (rows j).witness := by
    change (rows (entry r.note)).witness = (rows j).witness
    rw [hidx]
  have hemit := emittedRetryReplyAndStore_eq_model_quick_allSlots c stStore platform
      mapRow (weakReserve_of_i2 contents_exact) reserve72  hco htz 
      hrange hpair  sortTotal sortAdopted dedupTotal dedupAdopted intoIter
    mt1 mt2 mt3  zRow hrev  htry_arr  hmap hclone hopt64 hunwrap guard2
    hmapQ hRevSpec  wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc
    havail8 (haw j) (hae j) (returned j) (htg j) (failure j) r.publicInput H pc store
  have himp : ∀ ch,
      (rowOf c realModelGuard4).traceGuard ch = true →
      (rowOf c realModelGuard4).guard4 ch = true →
      realModelNonDegenerateCheck ch = true →
      (rowOf c realModelGuard4).publicCheck ch = true := by
    intro ch htgCh hg4Ch hndCh
    have htg' : realModelTraceGuard ch = true := by
      have htgEq : (rowOf c realModelGuard4).traceGuard = realModelTraceGuard :=
        (rowOf_traceGuard c realModelGuard4).trans (htg j)
      simpa [htgEq] using htgCh
    exact quickSufficient_real_uncond schedule c (List.getElem_mem j.isLt)
      (compiledRow c).witness (compiledRow c).publicInput (compiledRow c).wallet.history
      ch htg' hg4Ch hndCh
  have hquick := honestCallGuarded21_quick_nativeReply (rowOf c realModelGuard4)
    realModelNonDegenerateCheck himp (payloadSerializer compactProofVecOfPublication)
    r.publicInput H pc store
  change emittedRetryReplyAndStore stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
    (I3.publicOf32 c.payment c.compiled) c.compiled
    (fun k : Fin 8 => (c.effects.data k.val).available) (failure j)
    r.publicInput H pc store = _
  rw [hemit, hquick]
  unfold FmodelAllSlots
  dsimp only
  change (let z := eval H (honestCallGuarded21 (withCoins50
      { rowOf c realModelGuard4 with
        guard4 := fun ch => (rowOf c realModelGuard4).guard4 ch && realModelNonDegenerateCheck ch } pc) store)
    (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) r.publicInput pc z.2, z.2.store)) = _
  have hrow_in :
      { rowOf c realModelGuard4 with
        guard4 := fun ch => (rowOf c realModelGuard4).guard4 ch && realModelNonDegenerateCheck ch } =
      { ManySpend.input Compile.maskPivot (rows j).protocol.g (rows j).protocol.base
          (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
          (rows j).protocol.ext (rows j).protocol.terminal (rows j).protocol.domain
          (rows j).protocol.queryPoint (rows j).protocol.foldPoint
          (rows j).protocol.earlyGuard (rows j).protocol.traceGuard (rows j).protocol.guard4
          (rows j).aw (rows j).ae (Multi.scheduleFamily rows entry r.note) r.publicInput
          (rows j).wallet.history with
        helper := helperAllSlots23 Compile.maskPivot (rows j).protocol.g
          (protocolLayout (rows j).protocol)
          (canonicalRep22 (rows j).protocol.base (rows j).protocol.words (rows j).protocol.tower)
          (Multi.scheduleFamily rows entry r.note).pre
          (Multi.scheduleFamily rows entry r.note).index
          (Multi.scheduleFamily rows entry r.note).variant
        arith4 := arithmetic423 Compile.maskPivot (rows j).protocol.g (rows j).protocol.base
          (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
          (canonicalRep22 (rows j).protocol.base (rows j).protocol.words (rows j).protocol.tower)
          (Multi.scheduleFamily rows entry r.note).pre
          (Multi.scheduleFamily rows entry r.note).index
          (Multi.scheduleFamily rows entry r.note).variant
          (rows j).protocol.terminal realModelEarlyGuard } := by
    rw [hx, hw]
    have hg4j : (rows j).protocol.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch :=
      hg4 j
    rw [hg4j]
    exact rowQuickInputAllSlots_with_guard4 rows j realModelGuard4
      (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
  rw [hrow_in]

#check @FmodelAllSlots
#check @Femitted
#check @Femitted_eq_FmodelAllSlots
#print axioms Femitted_eq_FmodelAllSlots

end AspisRREmit
