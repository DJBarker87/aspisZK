import F2AverageOnline
import F2AverageSiteScan

/-! Actual extractor sites and the caller submission budget. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Average
open AspisE2E.F2Night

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

set_option hygiene false in
local notation "Tree" => observeWidth Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
  A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
  hdistinct hreturned hwt het hmu hnu s c' ω

set_option hygiene false in
local notation "Original" => observe Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
  A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
  hdistinct hreturned hwt het hmu hnu s c' ω


attribute [local irreducible] observe observeWidth widthWitness R0P.poseidonPermutation

theorem observed_site (x : AspisRR.Public) (w : SpendRelation.Wspend)
    (h : (x,w) ∈ (Original).cands) :
    ∃ r ∈ journalSites (run R0P.poseidonPermutation Tree).2.1,
      decodeSite (ManySpend.RplPrem.toInput rustParser) D interp hok c' R0P.poseidonPermutation r =
        some w.sk := by
  have hm : (x,w) ∈ (run R0P.poseidonPermutation Tree).1.1 := by
    rw [observeWidth_eq]
    exact h
  rw [observeWidth] at hm ⊢
  by_cases hi : ω.1 ∈ Phi.weights.map Prod.fst
  · simp only [dite_eq_left hi,run_map] at hm ⊢
    exact width_site _ _ _ _ _ _ _ _ _ _ _ _ _ x w hm
  · simp only [dite_eq_right hi,run,List.not_mem_nil] at hm

theorem observed_sites_le (π : PState → PState) (b : Budget)
    (hC : ω.1 ∈ Phi.weights.map Prod.fst →
      OwnInClass (own (publicSchedule (sched ω.1)) (aux ω.1)) b
        (camp (publicSchedule (sched ω.1)) (aux ω.1))) :
    (journalSites (run π Tree).2.1).length ≤ b.submissions := by
  apply (sites_le _ _).trans
  rw [← journalUnits_verifySubmission]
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
    have h := campaignPhase_submissions_le RPL Env () x0 p π ω.2 (pageOutBudget b) hb
    have hj := congrArg (fun z => z.1.journal) (campaignPhaseDirect_run RPL Env () x0
      (pubOracle RPL.base ω.2.family) (wview ω.2) p π)
    dsimp only at hj
    rw [← hj] at h
    simp only [observeWidth, dite_eq_left hi, run_map, widthWitness, F2WitnessIdeal.run_bind]
    exact h
  · simp only [observeWidth, dite_eq_right hi]
    exact Nat.zero_le _

#print axioms observed_site
#print axioms observed_sites_le
end Observe
end AspisE2E.F2Average
