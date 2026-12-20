import F2AverageBrowserLaw

/-! Project the fixed consumer configuration and compiler return through
the binding update. The assertions here concern the model effects. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisE2E.F2Average
open F2Morning

open AspisE2E.F2Law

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


attribute [local irreducible] scheduleTraceKey drawLaw observe

namespace Browser
variable {n : Nat} (A_avail : Nat → Fin 16 → Bool) (Phi : HonestCall.Law (Ready A_avail n))
local notation "sched" => entries A_avail (n := n)

theorem hA_avail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (k : Fin 8),
      (((sched i)[j.val]'j.isLt).effects.data k.val).available = A_avail k.val := by
  intro i _ j
  obtain ⟨q,he⟩ := config A_avail i.val j
  change (entries A_avail i)[j.val].effects = _ at he
  rw [he]
  intro k; rfl

theorem hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled := by
  exact fun i _ => success A_avail i

theorem hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true := by
  intro i _ j
  obtain ⟨q,he⟩ := config A_avail i.val j
  change (entries A_avail i)[j.val].effects = _ at he
  rw [he]
  intro m k; rfl

theorem het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true := by
  intro i _ j
  obtain ⟨q,he⟩ := config A_avail i.val j
  change (entries A_avail i)[j.val].effects = _ at he
  rw [he]
  intro q; rfl

theorem hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu := by
  intro i _ j
  obtain ⟨q,he⟩ := config A_avail i.val j
  change (entries A_avail i)[j.val].effects = _ at he
  rw [he]
  rfl

theorem hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu := by
  intro i _ j
  obtain ⟨q,he⟩ := config A_avail i.val j
  change (entries A_avail i)[j.val].effects = _ at he
  rw [he]
  rfl

theorem hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
      ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
      ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch := by
  intro i _ j
  obtain ⟨q,he⟩ := config A_avail i.val j
  change (entries A_avail i)[j.val].effects = _ at he
  rw [he]
  exact ⟨rfl,rfl,rfl⟩

#print axioms hA_avail
#print axioms hreturned
#print axioms hwt
#print axioms het
#print axioms hmu
#print axioms hnu
#print axioms hguards
end Browser
end AspisE2E.F2Average
end
