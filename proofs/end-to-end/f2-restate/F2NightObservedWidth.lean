import F2NightWidthContact

/-! Apply the metered width-16 witness to the exact supported branch of
the concrete F2 law. Keep the absent output on unsupported tapes. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open Classical HonestCall HonestCall.Rev2
open AspisE2E.F2Law AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.F2Count (forget)
open AspisE2E.F2CountExt (PState inducedKDF extFastQ)
open AspisE2E.F2Fac (routed)
open AspisRR.RealAssemble (cTbl)
open AspisWX (firstContactPos)
open AspisRR.RealWitnessGame (pubOracle wview)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisRefine.Stage2 (EntryContext)
open AspisR1 AspisWideTower CompPoly
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRRIdxGame AspisRRIdxFinal AspisRRIdxLaw
open AspisRRPageOut3Final7 (walletPostProg7Map)
open AspisRRPageOut2Call (pageOutMaskWrap2)
open AspisRR.TableEnv (modelEnvT)
open AspisRREnv AspisRRRustCtx AspisRRFastDec
open PTOP.R2L.Fix31Live (aCap)
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.Quick ManySpend.PublicCampaign
open AspisRRPage (RplWire)
open AspisRROwnFree
open AspisRRPageOut (i2_tryReserveContents_of_c pageOutBudget)
open ManySpend.RrFix (TypedPublic publicSchedule fixedFallback fixedEntry)
open PTOP.Satisfier (F walletMu walletNu wallet_product)
open PTOP.R2L.Asm2 (payloadSerializer)
open PTOP.R2L.S8 (compactProofVecOfPublication)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] compactProofVecOfPublication

section Observe

variable {I S UA W Aux : Type}
variable (Phi : HonestCall.Law I)
variable (sched : I → List CompiledPayment)
variable (hnonempty : ∀ i : I, 0 < (sched i).length)
variable (aux : I → Aux)
variable (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
variable (s0 : S)
variable (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
variable (htz : I3.StdU16TrailingZerosAdopted16Nov)
variable (A_avail : Nat → Fin 16 → Bool)
variable (rngCap : Nat → Nat)
variable (initial simInitial : WalletStore)
variable (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
variable (exposed : AspisRRPage.RplWire → List Bytes)
variable (D : LiteralByteProtocol.Decoder) (d0 : Input)
variable (x0 : AspisRR.Public)
variable (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp)
variable (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
variable (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
variable (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
variable (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
variable (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
variable (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
variable (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
variable (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
variable (s : Equiv.Perm State) (c' : Bank.Coins)
variable (ω : Σ i, TapeDraw sched i)

def observeWidth :=
  let i := ω.1
  if hi : i ∈ Phi.weights.map Prod.fst then
    let rows := compiledRows (sched i)
    let fb := fixedFallback (sched i).length (hnonempty i)
    let en := fixedEntry (sched i).length (hnonempty i)
    let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
      platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
      (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
    let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
    let side_s := sideTag side0 s
    let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let A' := pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
    let Cmod_s := wrappedModel (V := ManySpend.Witness F)
      (own (publicSchedule (sched i)) (aux i)) (fun x => (tag s x).val) (pubOf d0) adm A'
    (widthWitness RPL_s Env realSourceParser () x0 Cmod_s ω.2
      (ManySpend.RplPrem.toInput rustParser) D interp hok c').map
      (fun z => (z.1, z.2.1.journal, z.2.2))
  else .ret (([], []), [], (0, 0))

set_option hygiene false in
local notation "Tree" => observeWidth Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
  A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
  hdistinct hreturned hwt het hmu hnu s c' ω

set_option hygiene false in
local notation "Original" => observe Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
  A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
  hdistinct hreturned hwt het hmu hnu s c' ω

theorem observeWidth_eq :
    (run R0P.poseidonPermutation Tree).1 = ((Original).cands, (Original).handed) := by
  by_cases hi : ω.1 ∈ Phi.weights.map Prod.fst
  · simp only [observeWidth, observe, dite_eq_left hi, run_map]
    exact (widthWitness_observation _ _ _ _ _ _ _ _ _ _ _ _).1
  · simp only [observeWidth, observe, dite_eq_right hi]
    rfl

theorem observeWidth_queries_le (F : PState → PState) :
    (qs F Tree).length ≤ 8000 := by
  by_cases hi : ω.1 ∈ Phi.weights.map Prod.fst
  · simp only [observeWidth, dite_eq_left hi, qs_map]
    apply widthWitness_queryCount
  · simp only [observeWidth, dite_eq_right hi]
    exact Nat.zero_le _

/-- Charge the wallet post block to the original caller budget and retain the
simulator, verifier, and patch comparison charges on that same campaign. -/
theorem observeWidth_campaignCosts (π : PState → PState)
    (b : Budget) (dom : Finset Bytes)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (hD : ω.2 ∈ (drawLaw sched rest b dom s c' ω.1).weights.map Prod.fst)
    (hC : ω.1 ∈ Phi.weights.map Prod.fst →
      OwnInClass (own (publicSchedule (sched ω.1)) (aux ω.1)) b
        (camp (publicSchedule (sched ω.1)) (aux ω.1))) :
    let z := run π Tree
    let work := (pageOutBudget b).work
    let reads := work + 1252 * b.calls + 1111 * b.submissions
    let attempts := 120 * b.calls
    let baseline := (readJournalMeter z.2.1 OracleState.empty).2 +
      (patchJournalMeter z.2.1 OracleState.empty).2
    z.2.2.1 ≤ work ∧
      readsFrom (entries z.2.1) (fun _ => true) ≤ reads ∧
      baseline + z.2.2.2 ≤ attempts * (3 * reads + attempts) + 3 * attempts * work := by
  by_cases hi : ω.1 ∈ Phi.weights.map Prod.fst
  · let rows := compiledRows (sched ω.1)
    let fb := fixedFallback (sched ω.1).length (hnonempty ω.1)
    let en := fixedEntry (sched ω.1).length (hnonempty ω.1)
    let side0 := finite_compiled_schedule_side (sched ω.1) fb en (hdistinct ω.1 hi)
      platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
      (hreturned ω.1 hi) (hwt ω.1 hi) (het ω.1 hi) walletMu walletNu
      (hmu ω.1 hi) (hnu ω.1 hi) wallet_product 0 (le_refl 0)
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
    let side := sideTag side0 s
    let RPL := MultiRpl.provider rows fb en side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let own0 := own (publicSchedule (sched ω.1)) (aux ω.1)
    let A0 := camp (publicSchedule (sched ω.1)) (aux ω.1)
    let A' := pageOutMaskWrap2 walletPostProg7Map (sched ω.1) fb RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A0 0 (availState s0)
    let p := explicitModel (wrappedModel (V := ManySpend.Witness F)
      own0 (fun x => (tag s x).val) (pubOf d0) adm A')
    have hb : AspisRREnv.InClass (pageOutBudget b) (forget (inducedKDF π) p) := by
      rw [show forget (inducedKDF π) p = _ from forget_explicitModel _ _]
      exact wrappedModel_inClass own0 _ _ _ walletPostProg7Map (sched ω.1) fb
        RP.base.allowed RP.base.allowedDecidable rngCap (aCap A_avail) ioOk ioNext b
        A0 0 (availState s0) (hC hi)
    let wallet := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s)
    have ha := campaignPhase_table_directComparisons_le rows fb en side initial simInitial
      cost charges serialize exposed D x0 p π (pageOutBudget b) ω.2 hb
    have hr := campaignPhase_table_total_reads rows fb en side initial simInitial
      cost charges serialize exposed dom (rest ω.1) wallet D x0 p π (pageOutBudget b) ω.2 hb hD
    have hc := campaignPhase_table_allComparisons_le rows fb en side initial simInitial
      cost charges serialize exposed dom (rest ω.1) wallet D x0 p π (pageOutBudget b) ω.2 hb hD
    have hj := congrArg (fun z => z.1.journal) (campaignPhaseDirect_run RPL Env () x0
      (pubOracle RPL.base ω.2.family) (wview ω.2) p π)
    dsimp only at ha hc hj
    rw [← hj] at hr hc
    simp only [observeWidth, dite_eq_left hi, run_map, widthWitness, F2WitnessIdeal.run_bind]
    exact ⟨ha.1, hr, hc.2⟩
  · simp only [observeWidth, dite_eq_right hi]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- On a supported tape, trace the selected publication back to its first
matching handed compiler row. The row already identifies the private
input cells, without a roster attribution premise. -/
theorem observeWidth_selectedSource (hi : ω.1 ∈ Phi.weights.map Prod.fst) :
    let rows := compiledRows (sched ω.1)
    let fb := fixedFallback (sched ω.1).length (hnonempty ω.1)
    let en := fixedEntry (sched ω.1).length (hnonempty ω.1)
    let side0 := finite_compiled_schedule_side (sched ω.1) fb en (hdistinct ω.1 hi)
      platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
      (hreturned ω.1 hi) (hwt ω.1 hi) (het ω.1 hi) walletMu walletNu
      (hmu ω.1 hi) (hnu ω.1 hi) wallet_product 0 (le_refl 0)
    let RPL := MultiRpl.provider rows fb en (sideTag side0 s) initial simInitial cost charges
      (payloadSerializer compactProofVecOfPublication) exposed
    let z := run R0P.poseidonPermutation Tree
    match firstContactPos RPL.base realSourceParser (entries z.2.1) with
    | none => qs R0P.poseidonPermutation Tree = []
    | some pos =>
      ∃ (j : Nat) (pub : WrappedWire) (submitted source : RealStatementTy)
        (request : Request) (k : Nat) (x : AspisRR.Public),
        let row := fixedEntry (sched ω.1).length (hnonempty ω.1) request.note
        (entries z.2.1)[pos]? = some (.event (.submitted j pub true)) ∧
        realSourceParser.parse pub.statement = some submitted ∧
        z.1.2[k]? = some x ∧
        ((z.1.2).take k).filterMap (matchingParse (sharedWith submitted)) = [] ∧
        realSourceParser.parse x = some source ∧
        x = routed (sched ω.1) (hnonempty ω.1) request.note ∧
        submitted.nullifier =
          R0P.nullifierHash (traceInputKey (sched ω.1)[row].compiled) (traceInputSalt (sched ω.1)[row].compiled) ∧
        qs R0P.poseidonPermutation Tree = qs R0P.poseidonPermutation
          (extFastQ (ManySpend.RplPrem.toInput rustParser) D interp hok c' (cTbl z.2.1 (pos + 1)) pub) := by
  simp only [observeWidth, dite_eq_left hi, run_map, qs_map]
  split
  · rename_i hs
    exact widthWitness_noContact_queries _ _ _ _ _ _ _ _ _ _ _ hs
  · rename_i pos hs
    obtain ⟨j, pub, submitted, source, h, hsub, hparse, hroute, hnf, hqs⟩ :=
      widthWitness_contact_source _ _ _ _ _ _ _ _ _ _ _ (sched ω.1) (hnonempty ω.1) pos hs
        (F2Fac.actual_eq _ _ _ _ _ _ _ _ _) (hreturned ω.1 hi)
    refine ⟨j, pub, submitted, source, h.request, h.handedIndex, h.publicInput,
      hsub, hparse, ?_, ?_, h.parsed, hroute, hnf, hqs⟩
    · rw [widthWitness_handed]
      exact h.getHanded
    · rw [widthWitness_handed]
      exact h.earlierHanded

end Observe

#print axioms observeWidth_eq
#print axioms observeWidth_queries_le
#print axioms observeWidth_campaignCosts
#print axioms observeWidth_selectedSource
end AspisE2E.F2Night
