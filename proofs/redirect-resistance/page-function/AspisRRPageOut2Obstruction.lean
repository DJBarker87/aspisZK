import AspisRRPageOutCore
import AspisRRPageDom
import AspisRRRustMassSq2
import AspisRRBlitzLevelBridge
import AspisRRRealKSBridge2
import AspisRRRealNativeDead
import AspisRRAvgDomTable

/-!
# AspisRRPageOut2Obstruction — Rare-Event & Read-Cap Accounting for Full Page Output
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut2

open Classical
open V1Close
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisBlitzRustBad (circleCeiling circleCeiling_eq circleCeiling_nonneg)
open AspisPerStep.RowStarts (capMax)
open AspisRR.BlitzLevelBridge (Klevel)
open AspisRR.RealNativeDead (DeadAddr)
open AspisRR.RoundKSW4 (NodeDec)
open AspisRR.RealStatement (realLog)
open AspisRR.TableEnv (modelEnvT)
open AspisRREnv (InClass)
open AspisRR.RustGame
open AspisRRRustCtx (rustParser)
open AspisRRRustMass (logReads realNtot realNsq providerSqueezeCap providerSqueezeCap_le_4000000
  real_rare_union_mass_sq realLog_squeeze_le CircleStepHit)
open AspisRRPageOut (pageOutBudget)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.RrFinalM2
open ManySpend.Capacity (providerReadCap providerReadCap_eq)
open HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate50P (PC50 CoinCoord50)
open PTOP.R2L.Fix32Core (pubFinishQueriesCore)

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-! ## 1. Positive Steps: Rare-Event Divergence & Transport Read-Cap Delta -/

private theorem combined_coeff_pageout2_le :
    (6 * (2 : ℚ) ^ 112 * 28424742) / (256 ^ 32 : ℚ) + 4000000 * (2 * circleCeiling) ≤
      1 / (2 : ℚ) ^ 101 := by
  norm_num [circleCeiling_eq]

/-- Rare-event arithmetic at `Ntot = work + 28,424,742 * calls + 1,111 * submissions` and
`Nsq = work + (928 + 1526) * calls + 1,111 * submissions`: ALREADY bounded by
`(work + submissions + calls) / 2^101` without charging the 1,526 post-retry reads to attacker work. -/
theorem rare_events_num_pageout2
    (work submissions calls : Nat)
    (hw : work ≤ 2 ^ 100) (hs : submissions ≤ 2 ^ 100) (hc : calls ≤ 2 ^ 20) :
    let Ntot := work + calls * (providerReadCap + 1526) + submissions * 1111
    let Nsq := work + calls * (providerSqueezeCap + 1526) + submissions * 1111
    BinCombinedMerkleCollision.kappa Ntot + (Nsq : ℚ) * (2 * circleCeiling) ≤
      ((work + submissions + calls : Nat) : ℚ) / (2 : ℚ) ^ 101 := by
  dsimp only
  rw [providerReadCap_eq]
  set Ntot : Nat := work + calls * (28423216 + 1526) + submissions * 1111
  set Nsq : Nat := work + calls * (providerSqueezeCap + 1526) + submissions * 1111
  set S : ℚ := ((work + submissions + calls : Nat) : ℚ)
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have hNtot_nat_cap : Ntot ≤ 2 ^ 112 := by
    have h2 : calls * (28423216 + 1526) ≤ 2 ^ 20 * 28424742 := Nat.mul_le_mul_right _ hc
    have h3 : submissions * 1111 ≤ 2 ^ 100 * 1111 := Nat.mul_le_mul_right _ hs
    have h4 : 2 ^ 100 + 2 ^ 20 * 28424742 + 2 ^ 100 * 1111 ≤ 2 ^ 112 := by norm_num
    omega
  have hNtot_cap : (Ntot : ℚ) ≤ (2 : ℚ) ^ 112 := by exact_mod_cast hNtot_nat_cap
  have hNtot_lin_nat : Ntot ≤ 28424742 * (work + submissions + calls) := by omega
  have hNtot_lin : (Ntot : ℚ) ≤ 28424742 * S := by dsimp only [S]; exact_mod_cast hNtot_lin_nat
  have hNtot_sq : (Ntot : ℚ) ^ 2 ≤ (2 : ℚ) ^ 112 * (28424742 * S) := by
    have h0 : (0 : ℚ) ≤ (Ntot : ℚ) := Nat.cast_nonneg _
    have hcap0 : (0 : ℚ) ≤ (2 : ℚ) ^ 112 := by positivity
    nlinarith
  have hkappa : BinCombinedMerkleCollision.kappa Ntot ≤
      ((6 * (2 : ℚ) ^ 112 * 28424742) / (256 ^ 32 : ℚ)) * S := by
    unfold BinCombinedMerkleCollision.kappa
    have hden : (0 : ℚ) < (256 ^ 32 : ℚ) := by positivity
    rw [show ((6 * (2 : ℚ) ^ 112 * 28424742) / (256 ^ 32 : ℚ)) * S =
      (6 * ((2 : ℚ) ^ 112 * (28424742 * S))) / (256 ^ 32 : ℚ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have hsqCap : providerSqueezeCap + 1526 ≤ 4000000 := by
    unfold providerSqueezeCap; decide
  have hNsq_lin_nat : Nsq ≤ 4000000 * (work + submissions + calls) := by
    dsimp only [Nsq]
    have h1 : calls * (providerSqueezeCap + 1526) ≤ 4000000 * calls := by
      rw [Nat.mul_comm 4000000]; exact Nat.mul_le_mul_left calls hsqCap
    have h2 : work ≤ 4000000 * work := Nat.le_mul_of_pos_left work (by decide)
    have h3 : submissions * 1111 ≤ 4000000 * submissions := by
      rw [Nat.mul_comm 4000000]; exact Nat.mul_le_mul_left submissions (by decide)
    calc work + calls * (providerSqueezeCap + 1526) + submissions * 1111
        ≤ 4000000 * work + 4000000 * calls + 4000000 * submissions :=
          Nat.add_le_add (Nat.add_le_add h2 h1) h3
      _ = 4000000 * (work + submissions + calls) := by ring
  have hNsq_lin : (Nsq : ℚ) ≤ 4000000 * S := by dsimp only [S]; exact_mod_cast hNsq_lin_nat
  have hcirc : (Nsq : ℚ) * (2 * circleCeiling) ≤ (4000000 * (2 * circleCeiling)) * S := by
    have hc2 : 0 ≤ 2 * circleCeiling := by linarith [circleCeiling_nonneg]
    calc (Nsq : ℚ) * (2 * circleCeiling)
        ≤ (4000000 * S) * (2 * circleCeiling) := mul_le_mul_of_nonneg_right hNsq_lin hc2
      _ = (4000000 * (2 * circleCeiling)) * S := by ring
  have hsum : BinCombinedMerkleCollision.kappa Ntot + (Nsq : ℚ) * (2 * circleCeiling) ≤
      ((6 * (2 : ℚ) ^ 112 * 28424742) / (256 ^ 32 : ℚ) + 4000000 * (2 * circleCeiling)) * S := by
    linarith
  calc BinCombinedMerkleCollision.kappa Ntot + (Nsq : ℚ) * (2 * circleCeiling)
      ≤ ((6 * (2 : ℚ) ^ 112 * 28424742) / (256 ^ 32 : ℚ) + 4000000 * (2 * circleCeiling)) * S := hsum
    _ ≤ (1 / (2 : ℚ) ^ 101) * S := mul_le_mul_of_nonneg_right combined_coeff_pageout2_le hS0
    _ = S / (2 : ℚ) ^ 101 := by ring

/-- Lifted rare-event union bound for `pageOutBudget b`: EVEN with `pageOutMaskWrap`'s campaign
budget `b' = pageOutBudget b`, the rare-event mass (`Coll ∨ CircleStepHit`) is ALREADY bounded by
`(b.work + b.submissions + b.calls) / 2^101` (not `(b.work + b.submissions + 1527*b.calls) / 2^101`). -/
theorem real_rare_union_mass_pageout2 {F E Sub : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (pad : Input) (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (pubOf : Sub → RplWire) (adm : Sub → Bool)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWire Sub Bytes State Unit)
    (hw : b.work ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100) (hc : b.calls ≤ 2 ^ 20)
    (hC : CtxInClass (pageOutBudget b) C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest (pageOutBudget b) (toModel (Witness := ManySpend.Witness F) pubOf adm C) ⊆ dom) :
    let b' := pageOutBudget b
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    let C' := toModel (Witness := ManySpend.Witness F) pubOf adm C
    lawB.mass (fun d =>
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
        (realNtot b') (logReads (realLog RP Env () C' d), ()) ∨
      CircleStepHit (logReads (realLog RP Env () C' d))) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 101 := by
  dsimp only
  let b' := pageOutBudget b
  have hC' : InClass b' (toModel (Witness := ManySpend.Witness F) pubOf adm C) :=
    inClass_toModel pubOf adm b' C hC
  have hsq := real_rare_union_mass_sq rows fallback entry side initial simInitial cost charges
    serialize exposed D parse pad rest b' dom (toModel (Witness := ManySpend.Witness F) pubOf adm C)
    hC' hdom (realNsq b')
    (fun d _ H => realLog_squeeze_le rows fallback entry side initial simInitial cost charges
      serialize exposed D parse b' (toModel (Witness := ManySpend.Witness F) pubOf adm C) hC' d H)
  have hNtot_eq : realNtot b' = b.work + b.calls * (providerReadCap + 1526) + b.submissions * 1111 := by
    unfold realNtot b' pageOutBudget
    dsimp only [pubFinishQueriesCore]
    ring
  have hNsq_eq : realNsq b' = b.work + b.calls * (providerSqueezeCap + 1526) + b.submissions * 1111 := by
    unfold realNsq b' pageOutBudget
    dsimp only [pubFinishQueriesCore]
    ring
  have hnum := rare_events_num_pageout2 b.work b.submissions b.calls hw hs hc
  dsimp only at hsq hnum
  have hnum' :
      BinCombinedMerkleCollision.kappa (realNtot b') + (realNsq b' : ℚ) * (2 * circleCeiling) ≤
        ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 101 := by
    rw [hNtot_eq, hNsq_eq]
    exact hnum
  exact le_trans hsq hnum'

/-- Raising `providerReadCap` by `1,526` inside `ManySpend.Arithmetic.progTerm` (real-to-sim
transport `eps0Unrounded`) adds at most `1,526 * calls * (epsPProved + epsCProved) ≤ calls / 2^175`. -/
theorem term6_pageout2_readCap_delta_le (calls : Nat) :
    (1526 * calls : ℚ) * (ManySpend.SimFresh.epsPProved + ManySpend.SimCons.epsCProved) ≤
      (calls : ℚ) / (2 : ℚ) ^ 175 := by
  rw [ManySpend.SimFresh.epsPProved_eq, ManySpend.SimCons.epsCProved_eq]
  have hc0 : (0 : ℚ) ≤ (calls : ℚ) := Nat.cast_nonneg _
  have hcoeff :
      (1526 : ℚ) * ((1 : ℚ) / 2 ^ 186 + 107080 / 2 ^ 256 + 28676024 / 2 ^ 256) ≤
        1 / (2 : ℚ) ^ 175 := by
    norm_num
  nlinarith

/-! ## 2. Compiled Counterexamples: Exact Failing Step in `Klevel` / `SimLiveBelow` -/

private theorem Klevel_ge_live_mul_capMax (Qc N Qt k : Nat) :
    ((Qc : ℚ) + (N : ℚ)) * capMax ≤ Klevel Qc N Qt k := by
  unfold Klevel BinCombinedMerkleCollision.kappa
  have hv : (0 : ℚ) ≤ AspisRowStarts40.verifierCharge40 :=
    le_trans (by norm_num) AspisNumeric.verifierCharge40_ge
  have h1 : (0 : ℚ) ≤ 2 * (k : ℚ) * AspisRowStarts40.verifierCharge40 := by
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
    nlinarith
  have h2 : (0 : ℚ) ≤ 6 * ((Qt + (k + 1) * 1111 : Nat) : ℚ) ^ 2 / (2 : ℚ) ^ 256 := by positivity
  have h3 : (0 : ℚ) ≤ 6 * ((Qt + (k + 1) * 1111 : Nat) : ℚ) ^ 2 / (256 ^ 32 : ℚ) := by positivity
  have h4 : (0 : ℚ) ≤ (k : ℚ) / (2 : ℚ) ^ 126 := by positivity
  linarith

/-- **Counterexample 1 (Attacker-work route, Step 1 `pageOutMaskWrap`)**:
At `(work, submissions, calls) = (0, 0, 1)`, charging the 1,526 post-retry reads to attacker work
(`Qc = 1526, N = 1`) makes `Klevel` ALONE strictly exceed `43 / 2^100` (hence `> 1 / 2^100`),
even before `uniform_101bit_multi_nr`. -/
theorem Klevel_pageOut_attackerWork_gt :
    (43 : ℚ) / (2 : ℚ) ^ 100 < Klevel 1526 1 (1526 + 1252) 0 := by
  have hge := Klevel_ge_live_mul_capMax 1526 1 (1526 + 1252) 0
  have hc := AspisNumeric.capMax_ge
  norm_num at hc hge ⊢
  linarith

/-- **Counterexample 2 (Honest-call route with uncharacterized `OracleBounded ... 1526`)**:
At `(work, submissions, calls) = (0, 0, 1)`, moving post-processing into `RP_pageout.sim`
(`Qc = 0`) with only the generic query-count bound `N = 1 + 1526 = 1527` gives the EXACT SAME
`> 43 / 2^100` failure in `Klevel`. -/
theorem Klevel_pageOut_simLive_1527_gt :
    (43 : ℚ) / (2 : ℚ) ^ 100 < Klevel 0 1527 (1252 + 1526) 0 := by
  have hge := Klevel_ge_live_mul_capMax 0 1527 (1252 + 1526) 0
  have hc := AspisNumeric.capMax_ge
  norm_num at hc hge ⊢
  linarith

/-- **Counterexample 3 (`final_sumcheck_rounds` 21 queries alone)**:
Even if all 1,390 queries of `one_tx::verify_unobserved` and all 115 queries of
`final_sumcheck_vectors` were eliminated, leaving ONLY the 21 `final_sumcheck_rounds` queries
of `one_tx::pack` (`N = 1 + 21 = 22`), `Klevel` STILL strictly exceeds `1 / 2^101` (`> 6/10 / 2^100`). -/
theorem Klevel_pageOut_finalSumcheck_21_gt_2pow101 :
    (1 : ℚ) / (2 : ℚ) ^ 101 < Klevel 0 22 (1252 + 21) 0 := by
  have hge := Klevel_ge_live_mul_capMax 0 22 (1252 + 21) 0
  have hc := AspisNumeric.capMax_ge
  norm_num at hc hge ⊢
  linarith

/-- **Counterexample 4 (Sharp `SimLiveBelow` threshold `N ≤ 4` per call)**:
Against `term6_linear_bound_29`'s `0.36 / 2^100` per-call transport budget, `N = 5` live
simulator reads at `(0, 0, 1)` already exceeds `1 / 2^101`. Thus `SimLiveBelow` MUST be
proved down to `N ≤ 4 * b.calls` (at most 3 non-dead unpatched reads per call out of all 1,526). -/
theorem Klevel_simLive_threshold_5_gt :
    (1 : ℚ) / (2 : ℚ) ^ 101 < Klevel 0 5 (1252 + 1526) 0 + (36 / 100 : ℚ) / (2 : ℚ) ^ 100 := by
  have hge := Klevel_ge_live_mul_capMax 0 5 (1252 + 1526) 0
  have hc := AspisNumeric.capMax_ge
  norm_num at hc hge ⊢
  linarith

end AspisRRPageOut2

#check @AspisRRPageOut2.rare_events_num_pageout2
#check @AspisRRPageOut2.real_rare_union_mass_pageout2
#check @AspisRRPageOut2.term6_pageout2_readCap_delta_le
#check @AspisRRPageOut2.Klevel_pageOut_attackerWork_gt
#check @AspisRRPageOut2.Klevel_pageOut_simLive_1527_gt
#check @AspisRRPageOut2.Klevel_pageOut_finalSumcheck_21_gt_2pow101
#check @AspisRRPageOut2.Klevel_simLive_threshold_5_gt

#print axioms AspisRRPageOut2.rare_events_num_pageout2
#print axioms AspisRRPageOut2.real_rare_union_mass_pageout2
#print axioms AspisRRPageOut2.term6_pageout2_readCap_delta_le
#print axioms AspisRRPageOut2.Klevel_pageOut_attackerWork_gt
#print axioms AspisRRPageOut2.Klevel_pageOut_simLive_1527_gt
#print axioms AspisRRPageOut2.Klevel_pageOut_finalSumcheck_21_gt_2pow101
#print axioms AspisRRPageOut2.Klevel_simLive_threshold_5_gt
