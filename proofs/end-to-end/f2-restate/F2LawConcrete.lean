import F2KeyedE2EConstructed
import F2HOne

/-! The tagged draw law is total without any side conditions on unsupported tapes. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisE2E.F2Law

open AspisRRPageOut3Final7 AspisRRPageOut3Contract
open AspisE2E.WitnessHardnessN1 AspisE2E.F2WitnessIdeal AspisE2E.F2Keyed AspisE2E.F2Reduction
open AspisE2E.IdealKeyRecovery (qs)
open AspisE2E.UtxoConservation (epsP2Coll)
open ManySpend.RrFinalM2 (tableLawExp)
open AspisR1.SpendRelation (Wspend)

open Classical
open scoped BigOperators
open V1Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling (mean)
open PVSim PVSim.Prelude PVSim.Causal
open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.R2L.FixWrap PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem
open ManySpend.RrFinalM2 ManySpend.RrFix ManySpend.Quick.AllSlots
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableRoot AspisRR.TableGlue AspisRREnv
open AspisRR.TableEnv (modelEnvT)
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRRRustMass AspisWX
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage
open AspisRRAvgDom AspisRRFastDec AspisRRAux
open AspisRRPageOut
open AspisRRPageOut2 (real_rare_union_mass_pageout2)
open AspisRRPageOut2Sim (B_pageout2_base B_pageout2_explicit)
open AspisRRPageOut2Call (pageOutMaskWrap2 pageOutMaskWrap2_inClass)
open AspisRRPageOut3Call (Fwallet walletPostReply walletPostProg
  evalProgram_walletPostProg queries_walletPostProg_le
  fnLog_wallet_redirect_iff_allSlots_of_keysFresh_nz
  freshNonDeadPairs)
open AspisRRPageOut3FreshSim (callerFreshLiveBelow_pageOutMaskWrap2)
open AspisRRPageOut3PrepProg (walletPostProg7 evalProgram_walletPostProg7 queries_walletPostProg7_le)
open AspisRRPageOut3Sim7 (redirect_resistance_table_wallet_7_of_pf)
open AspisRRPageOut3Sim7Inv (walletPostProg7_freshNonDead_le_42 callerFreshLive_pageOutMaskWrap2_7_of_no_pf)
open AspisRRPageOut3Final (walletRareEventBound walletExplicitError)
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisBlitzRustBad (circleCeiling)

attribute [-instance] Subtype.instDecidableEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card

open AspisE2E.F2HOne AspisE2E.F2KeyedE2EConstructed
open AspisRR.Indep AspisRR.RealAssemble

abbrev TapeDraw {I : Type} (sched : I → List CompiledPayment) (i : I) :=
  HonestCall.Draw Unit Bytes State (MultiTable.Seed (compiledRows (sched i)))

/-- The product-law proof supplied by the schedule side can be replaced by
the unconditional wallet proof. The extractor coins do not affect the law. -/
def drawLaw {I : Type} (sched : I → List CompiledPayment)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (s : Equiv.Perm State) (_ : Bank.Coins) (i : I) : Law (TapeDraw sched i) :=
  MultiRpl.lawInd (MultiTable.protocols (compiledRows (sched i))) dom b.calls (rest i)
    (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))

/-- The joint law never reads a tape outside the list used by the redirect theorem.
This also handles repeated tapes and entries with weight zero. -/
theorem joint_support {I : Type} {D : I → Type} (Phi : Law I) (L : ∀ i, Law (D i))
    (ω : Σ i, D i) (hω : ω ∈ (Law.sigmaD Phi L).weights.map Prod.fst) :
    ω.1 ∈ Phi.weights.map Prod.fst ∧ ω.2 ∈ (L ω.1).weights.map Prod.fst := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hω
  obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact ⟨List.mem_map_of_mem ha, List.mem_map_of_mem hy⟩

structure Observation where
  handed : List AspisRR.Public
  cands : List (AspisRR.Public × Wspend)
  one : cands.length ≤ 1

section Evaluation

variable {Secrets Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}

def firstObservation
    (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    [DecidableEq Q]
    (E : Environment AspisRR.Public Witness Publication Q A Ctx Seed)
    (V : PublicParser AspisRR.Public Statement Nullifier) (ctx : Ctx) (x0 : AspisRR.Public)
    (C : Campaign AspisRR.Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := Wspend) (Publication := Publication) (Q := Q) (A := A))
    (d : Draw Secrets Q A Seed) : Observation :=
  let adv := witnessAdversaryFirst RP E V ctx x0 C extract
  let run := qeval (pubOracle RP.base d.family) (adv (wview d))
  ⟨run.2, run.1, witnessAdversaryFirst_cands_le_one RP E V ctx x0 C extract d⟩

theorem firstObservation_mass
    (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    [DecidableEq Q]
    (E : Environment AspisRR.Public Witness Publication Q A Ctx Seed)
    (V : PublicParser AspisRR.Public Statement Nullifier) (ctx : Ctx) (x0 : AspisRR.Public)
    (C : Campaign AspisRR.Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := Wspend) (Publication := Publication) (Q := Q) (A := A))
    (Rel : AspisRR.Public → Wspend → Prop) (law : Law (Draw Secrets Q A Seed)) :
    witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryFirst RP E V ctx x0 C extract) =
      law.mass (fun d => WitnessWinAnyX V Rel
        (firstObservation RP E V ctx x0 C extract d).handed
        (firstObservation RP E V ctx x0 C extract d).cands) :=
  witnessAdvantageAnyX_unfold RP.base V Rel law _

end Evaluation

/-- Execute the witness game once and retain both projections of that same run.
The empty value is for unsupported tapes only. -/
def observe {I S UA W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (A_avail : Nat → Fin 16 → Bool)
    (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (s : Equiv.Perm State) (c' : Bank.Coins) (ω : Σ i, TapeDraw sched i) : Observation :=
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
    let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
      (own (publicSchedule (sched i)) (aux i)) () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    let extract := extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'
    firstObservation RPL_s Env realSourceParser () x0 Cmod_s extract ω.2
  else ⟨[], [], by simp⟩

/-- The exact witness term of the redirect chain for each supported tape. -/
theorem witness_mass {I S UA W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (A_avail : Nat → Fin 16 → Bool)
    (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (s : Equiv.Perm State) (c' : Bank.Coins) (i : I) (hi : i ∈ Phi.weights.map Prod.fst) :
    let obs := observe Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz A_avail rngCap
      initial simInitial cost charges exposed D d0 x0 interp hok own camp hdistinct hreturned hwt het hmu hnu s c'
    (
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
      let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
        (own (publicSchedule (sched i)) (aux i)) () A'
      let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
      let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
      let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
      let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
      witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
        (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
          (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))
    ) = (drawLaw sched rest b dom s c' i).mass (fun d =>
      WitnessWinAnyX realSourceParser RelS (obs ⟨i, d⟩).handed (obs ⟨i, d⟩).cands) := by
  dsimp only
  simp only [observe, dite_eq_left hi]
  exact firstObservation_mass _ _ _ _ _ _ _ _ _

#print axioms drawLaw
#print axioms joint_support
#print axioms firstObservation
#print axioms firstObservation_mass
#print axioms observe
#print axioms witness_mass

end AspisE2E.F2Law
end
