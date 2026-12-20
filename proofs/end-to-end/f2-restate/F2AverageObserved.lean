import F2AverageContact

/-! The exact campaign, public schedule, first-contact position and
oracle table of F2Law.observe. No draw is conditioned on success. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall HonestCall.Rev2
open AspisE2E.F2Night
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

variable (s : Equiv.Perm State) (ω : Σ i, TapeDraw sched i)

def observationWords : Received :=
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
    let A_s := AspisRRIdxGame.untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
      (own (publicSchedule (sched i)) (aux i)) () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := AspisRR.RustGame.toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    firstWords (ManySpend.RplPrem.toInput rustParser) D RPL_s Env realSourceParser () x0 Cmod_s ω.2
  else 0

attribute [local irreducible] observe observationWords firstObservation firstWords keySet

theorem observed_key (coins : Bank.Coins) (x : AspisRR.Public) (w : AspisR1.SpendRelation.Wspend)
    (h : (x,w) ∈ (observe Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
      A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
      hdistinct hreturned hwt het hmu hnu s coins ω).cands) :
    w.sk ∈ keySet (observationWords Phi sched hnonempty aux availState ioOk ioNext s0
      contents_exact htz A_avail rngCap initial simInitial cost charges exposed D d0 x0 own camp
      hdistinct hreturned hwt het hmu hnu s ω) := by
  rw [observe] at h
  rw [observationWords]
  by_cases hi : ω.1 ∈ Phi.weights.map Prod.fst
  · simp only [dite_eq_left hi] at h ⊢
    exact first_key _ _ interp hok _ _ _ _ _ _ _ coins x w h
  · simp only [dite_eq_right hi,List.not_mem_nil] at h

#print axioms observed_key
end AspisE2E.F2Average
