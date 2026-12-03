import MultiRplWithheldTerm1
import MultiRplWithheldCore
import MultiRplHiddenWPrefix
import RplInstHiddenWFinalCore
import AspisRRFixBProv

/-! Final withheld-call hidden-read premise `inst_hWithheld` on `AspisRR.FixB.WithheldOnlyPointRead`
for `ManySpend.MultiRpl.provider` under `MultiRpl.lawInd`.
Explicit bound: `ManySpend.RplHiddenW.B3w b S_reads I_reads` — **ZERO `m`-dependence**. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRpl

open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.FiniteLaw ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.LocalReservation ManySpend.Rpl ManySpend.RplCoupling ManySpend.RplHiddenW
open ManySpend.FiniteTree ManySpend.TraceFold ManySpend.SimFresh
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap AspisRR.FixB

private theorem withheldOnlyPointRead_imp_hiddenReadWithheld
    {Public Request Publication Q A Ctx : Type}
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    WithheldOnlyPointRead J → HiddenReadWithheld J :=
  fun ⟨o, q, owner, pub, hpr, hret⟩ => ⟨o, q, owner, hpr, some pub, hret⟩

section WithheldFinal
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
variable (dom : Finset Bytes) (n : Nat)
variable (rest : MultiCampaign.Rest (MultiTable.protocols rows))
variable (wallet : HonestCall.Law PC50)

local notation "P_all" => MultiTable.protocols rows
local notation "Wire" => ManySpend2.AspisPublication.Publication
local notation "TSeed" => MultiTable.Seed rows

set_option hygiene false in
local notation "RPL_m" => MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed

set_option hygiene false in
local notation "law_m" => MultiRpl.lawInd (P_all) dom n rest wallet

theorem cleanHit_lawInd_expectation_le
    (hN : NonceAtom wallet)
    (hcover : ∀ j : Fin m,
      let P := (rows j).protocol
      attemptAddressCarrier pivot P.g P.base P.words P.tower P.ext P.terminal P.queryPoint P.foldPoint ⊆ dom)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (b_calls M : Nat) (hb : b_calls ≤ n) (hC : CallsBelow b_calls C)
    (kn : Fin n) (hkn : kn.val < b_calls) :
    expectation law_m (fun d => indicator (
      HiddenW.MultiCleanHitAt rows fallback serialize d.oracle (d.simSamplerCoins kn.val)
        (runCleanCap M d.oracle
          (HiddenW.cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
            kn.val Env d C () initial simInitial 0 0 0) OracleState.empty))) ≤
      ((M + 120 * b_calls : Nat) : ℚ) * epsPProved +
      ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
  rw [MultiRpl.lawInd_expectation]
  let SL := Multi.tableSeedLaw (P_all) wallet
  have hsel_rw : ∀ table real,
      expectation (tapeLaw SL n) (fun sim => indicator (
        let d := MultiRpl.drawOfInd (P_all) dom n rest table real sim
        HiddenW.MultiCleanHitAt rows fallback serialize d.oracle (d.simSamplerCoins kn.val)
          (runCleanCap M d.oracle
            (HiddenW.cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
              kn.val Env d C () initial simInitial 0 0 0) OracleState.empty))) =
      expectation (tapeLaw SL n) (fun orig =>
        expectation SL (fun sk => indicator (
          let d := MultiRpl.drawOfInd (P_all) dom n rest table real (replaceSeed orig kn sk)
          HiddenW.MultiCleanHitAt rows fallback serialize d.oracle sk
            (runCleanCap M d.oracle
              (HiddenW.cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
                kn.val Env d C () initial simInitial 0 0 0) OracleState.empty)))) := by
    intro table real
    rw [tapeLaw_selected SL n kn]
    congr 1; funext orig; congr 1; funext sk
    dsimp only
    have hsk : (MultiRpl.drawOfInd (P_all) dom n rest table real (replaceSeed orig kn sk)).simSamplerCoins kn.val = sk := by
      have hlt : kn.val < n := lt_of_lt_of_le hkn hb
      unfold MultiRpl.drawOfInd MultiCampaign.seedAt replaceSeed
      dsimp only
      rw [dif_pos hlt]
      exact Function.update_self kn sk orig
    rw [hsk]
  dsimp only [SL] at hsel_rw
  simp_rw [hsel_rw]
  rw [expectation_comm]
  apply expectation_le_const; intro real
  rw [expectation_comm]
  apply expectation_le_const; intro orig
  exact HiddenW.cleanHit_expectation_le rows fallback entry side initial simInitial cost charges serialize exposed
    dom n rest wallet hN hcover Env C b_calls M hb hC kn hkn real orig

theorem hiddenReadWithheld_bound_raw
    (hN : NonceAtom wallet)
    (hcover : ∀ j : Fin m,
      let P := (rows j).protocol
      attemptAddressCarrier pivot P.g P.base P.words P.tower P.ext P.terminal P.queryPoint P.foldPoint ⊆ dom)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (b : HonestCall.Budget) (S_reads I_reads : Nat)
    (hb : b.calls ≤ n) (hC : CallsBelow b.calls C)
    (hbudget : ∀ d ∈ (law_m).weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal (RPL_m) Env () C { d with oracle := H })))
    (hSI : ∀ d ∈ (law_m).weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal (RPL_m) Env () C { d with oracle := H })) simSide ≤ S_reads ∧
      readsFrom (entries (simJournal (RPL_m) Env () C { d with oracle := H })) verOrigin ≤ I_reads) :
    (law_m).mass (fun d => HiddenReadWithheld (simJournal (RPL_m) Env () C d)) ≤ B3w b S_reads I_reads := by
  let M := b.work + S_reads + I_reads
  rw [ManySpend.FiniteLaw.mass_expectation]
  have hunion : ∀ d,
      indicator (HiddenReadWithheld (simJournal (RPL_m) Env () C d)) ≤
      ∑ k : Fin b.calls, indicator (HiddenReadWithheldAt k.val (simJournal (RPL_m) Env () C d)) := by
    intro d
    refine le_trans (Core.ind_mono ?_) (Core.ind_exists_fin_le (fun k : Fin b.calls => HiddenReadWithheldAt k.val (simJournal (RPL_m) Env () C d)))
    rintro ⟨o, q, k, hpr, hw⟩
    have hk_lt : k < b.calls :=
      HiddenW.simJournal_patchedRead_owner_lt rows fallback entry side initial simInitial cost charges serialize exposed
        Env C b.calls hC d o q k hpr
    exact ⟨⟨k, hk_lt⟩, o, q, hpr, hw⟩
  have hper_call : ∀ k : Fin b.calls,
      expectation law_m (fun d => indicator (HiddenReadWithheldAt k.val (simJournal (RPL_m) Env () C d))) ≤
      (((b.calls - 1 : Nat) : ℚ) * 64) / (2 : ℚ)^190 +
      ((M + 120 * b.calls : Nat) : ℚ) * (1 / (2 : ℚ)^186 + 107080 / (2 : ℚ)^256) +
      ((8 * 1188 * 1188 : Nat) : ℚ) / (2 : ℚ)^256 := by
    intro k
    let kn : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt hb⟩
    have hsup : ∀ d ∈ (law_m).weights.map Prod.fst,
        indicator (HiddenReadWithheldAt k.val (simJournal (RPL_m) Env () C d)) ≤
        indicator (∃ m' : Fin n, m'.val < b.calls ∧ m' ≠ kn ∧
          ∃ w, SelectedKeys (d.simSamplerCoins k.val).simCoins w ∧ SelectedKeys (d.simSamplerCoins m'.val).simCoins w) +
        indicator (HiddenW.MultiCleanHitAt rows fallback serialize d.oracle (d.simSamplerCoins k.val)
          (runCleanCap M d.oracle
            (HiddenW.cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
              k.val Env d C () initial simInitial 0 0 0) OracleState.empty)) := by
      intro d hd
      refine le_trans (Core.ind_mono ?_) (Core.ind_or_le _ _)
      intro hhw
      by_cases hcl : ∃ m' : Fin n, m'.val < b.calls ∧ m' ≠ kn ∧
          ∃ w, SelectedKeys (d.simSamplerCoins k.val).simCoins w ∧ SelectedKeys (d.simSamplerCoins m'.val).simCoins w
      · exact Or.inl hcl
      · right
        have hcap : totalReads (entries (simJournal (RPL_m) Env () C d)) ≤ M := by
          have hb_d := hbudget d hd d.oracle
          have hsi_d := hSI d hd d.oracle
          have hnoR := HiddenW.simJournal_no_real_reads rows fallback entry side initial simInitial cost charges serialize exposed
            Env C d
          exact totalReads_le_of_budget b S_reads I_reads _ hnoR hb_d hsi_d.1 hsi_d.2
        exact HiddenW.hiddenReadWithheldAt_implies_cleanHit rows fallback entry side initial simInitial cost charges serialize exposed
          b.calls M Env C hC d k.val
          (fun m' hm1 hm2 hw => hcl ⟨⟨m', lt_of_lt_of_le hm2 hb⟩, hm2, fun h => Nat.ne_of_gt hm1 (congrArg Fin.val h), hw⟩)
          hcap hhw
    have hstep1 := expectation_mono_support law_m _ _ hsup
    rw [ManySpend.FiniteLaw.expectation_add] at hstep1
    have hterm1 := HiddenW.keyClash_lawInd_expectation_le rows dom n rest wallet fallback hN b.calls hb kn k.isLt
    have hterm2 := cleanHit_lawInd_expectation_le rows fallback entry side initial simInitial cost charges serialize exposed
      dom n rest wallet hN hcover Env C b.calls M hb hC kn k.isLt
    have hcard : (Fintype.card State : ℚ) = (2 : ℚ)^256 := by rw [card_State]; norm_cast
    rw [← epsPProved_eq, ← hcard, add_assoc]
    exact le_trans hstep1 (add_le_add hterm1 hterm2)
  calc expectation law_m (fun d => indicator (HiddenReadWithheld (simJournal (RPL_m) Env () C d)))
      ≤ expectation law_m (fun d => ∑ k : Fin b.calls, indicator (HiddenReadWithheldAt k.val (simJournal (RPL_m) Env () C d))) :=
        expectation_mono law_m _ _ hunion
    _ = ∑ k : Fin b.calls, expectation law_m (fun d => indicator (HiddenReadWithheldAt k.val (simJournal (RPL_m) Env () C d))) :=
        expectation_sum_finset law_m Finset.univ _
    _ ≤ ∑ _k : Fin b.calls, ((((b.calls - 1 : Nat) : ℚ) * 64) / (2 : ℚ)^190 +
          ((M + 120 * b.calls : Nat) : ℚ) * (1 / (2 : ℚ)^186 + 107080 / (2 : ℚ)^256) +
          ((8 * 1188 * 1188 : Nat) : ℚ) / (2 : ℚ)^256) :=
        Finset.sum_le_sum (fun k _ => hper_call k)
    _ = B3w b S_reads I_reads := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B3w, M]

theorem inst_hWithheld
    (hN : NonceAtom wallet)
    (hcover : ∀ j : Fin m,
      let P := (rows j).protocol
      attemptAddressCarrier pivot P.g P.base P.words P.tower P.ext P.terminal P.queryPoint P.foldPoint ⊆ dom)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (b : HonestCall.Budget) (S_reads I_reads : Nat)
    (hb : b.calls ≤ n) (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ (law_m).weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal (RPL_m) Env () C { d with oracle := H })))
    (hReads : ∀ d ∈ (law_m).weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal (RPL_m) Env () C { d with oracle := H })) simSide ≤ S_reads ∧
      readsFrom (entries (simJournal (RPL_m) Env () C { d with oracle := H })) verOrigin ≤ I_reads) :
    (law_m).mass (fun d => WithheldOnlyPointRead (simJournal (RPL_m) Env () C d)) ≤
      B3w b S_reads I_reads :=
  le_trans
    (ManySpend.RplHiddenW.law_mass_mono_w law_m _ _ (fun d => withheldOnlyPointRead_imp_hiddenReadWithheld _))
    (hiddenReadWithheld_bound_raw rows fallback entry side initial simInitial cost charges serialize exposed
      dom n rest wallet hN hcover Env C b S_reads I_reads hb hCalls hBudget hReads)

end WithheldFinal
end ManySpend.MultiRpl
end
#print axioms ManySpend.MultiRpl.hiddenReadWithheld_bound_raw
#print axioms ManySpend.MultiRpl.inst_hWithheld
