import AspisWXRrFinalM2Core
import RrFinalM2Avg

/-! Statement (3) with ONE extraction and an arbitrary dominating extractor `X'`:
averaged model-level redirect resistance over random tables (`Phi : HonestCall.Law I`),
with a SINGLE secret-free one-extraction witness adversary `A (pd i)` depending ONLY on
public table data `pd i : PD` (no extractor-coin parameter, no mean over extractor coins).
Reuses `tableLawExp`, `tableUnionCarrier`, `avgRowAt`, `avgRows`, and `avgRpl_samePublicFace`
from `RrFinalM2Avg` unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace AspisWX

open Classical V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.BlitzBoundary AspisRR.BlitzEvent AspisRR.Indep AspisRR.TableEnv AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)

private abbrev RplWire := ManySpend2.AspisPublication.Publication

section AveragedOverTablesFirst

variable {F E I PD : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable (pivot : PD → Fin 10 → Bool) (m : PD → Nat)
variable (prot : ∀ p : PD, Fin (m p) → PublicProtocol (pivot p) F E)
    (pubIn : ∀ p : PD, Fin (m p) → AspisRR.Public)
    (ready : ∀ p : PD, Fin (m p) → AspisRR.Public → Nat → Fin 16 → Bool)
    (fallback : ∀ p : PD, Fin (m p)) (entry : ∀ p : PD, Nat → Fin (m p))
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)

/-- Statement (3) at any unified finite carrier `dom ⊇ tableUnionCarrier ...`:
averaged model-level redirect resistance with ONE secret-free adversary `A (pd i)`
running the arbitrary dominating extractor `X'` at most once (no coin mean).

The theorem holds for any dominating extractor, also for the unbounded classical one, for which the last term can be 1; it becomes a number only for an extractor with a running time, together with the one-wayness assumption.
A complete list decoder is satisfied by enumeration; that a fast published decoder computes the required polynomial is taken from the literature and is not proved in Lean. -/
theorem redirect_resistance_table_averaged_of_dom_first
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput parse) D X')
    (rest : ∀ p : PD, MultiCampaign.Rest (prot p))
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (Phi : HonestCall.Law I)
    (pd : I → PD)
    (wit : ∀ i : I, Fin (m (pd i)) → ManySpend.Witness F)
    (wal : ∀ i : I, Fin (m (pd i)) → WalletStore)
    (side : ∀ i : I, i ∈ Phi.weights.map Prod.fst →
      Multi.ScheduleSide (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
        (fallback (pd i)) (entry (pd i)) mu nu 0)
    (camp : PD → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, m (pd i) ≤ 2^20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst, Function.Injective (pubIn (pd i)))
    (hrowsTag : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (m (pd i)), (pubIn (pd i) j).tag = 2)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst, InClass b (camp (pd i)))
    (hdom : tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        rrTableCarrier (avgRows pivot m prot pubIn ready aw ae pd wit wal i')
          (fallback (pd i')) (entry (pd i')) (side i' hi')
          initial simInitial cost charges serialize exposed D parse pad (rest (pd i')) b (camp (pd i'))
      else ∅) ⊆ dom) :
    let A : ∀ (p : PD),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State (Multi.TableSeed (prot p)) :=
      fun p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pd j = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : pd j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryFirst
            (MultiRpl.provider (avgRows pivot m prot pubIn ready aw ae pd wit wal j)
              (fallback (pd j)) (entry (pd j)) (side j hj) initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (Multi.TableSeed (prot (pd j))) D parse)
            realSourceParser () x0 (camp (pd j)) X'
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows pivot m prot pubIn ready aw ae pd wit wal i
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
        let RP := MultiTable.provider rows (fallback (pd i)) (entry (pd i)) (side i hi)
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu (side i hi).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i)) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () (camp (pd i)) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows pivot m prot pubIn ready aw ae pd wit wal i
        let RPL := MultiRpl.provider rows (fallback (pd i)) (entry (pd i)) (side i hi)
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu (side i hi).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i)) wallet
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB (A (pd i))
      else 0) := by
  intro A
  apply tableLawExp_le_const_add
  intro i hi
  simp only [hi, ↓reduceDIte]
  have hsub : rrTableCarrier (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
      (fallback (pd i)) (entry (pd i)) (side i hi)
      initial simInitial cost charges serialize exposed D parse pad (rest (pd i)) b (camp (pd i)) ⊆ dom := by
    have hmem := subset_tableUnionCarrier (Phi.weights.map Prod.fst)
      (fun i' => if hi' : i' ∈ Phi.weights.map Prod.fst then
        rrTableCarrier (avgRows pivot m prot pubIn ready aw ae pd wit wal i')
          (fallback (pd i')) (entry (pd i')) (side i' hi')
          initial simInitial cost charges serialize exposed D parse pad (rest (pd i')) b (camp (pd i'))
      else ∅) i hi
    simp only [hi, ↓reduceDIte] at hmem
    exact Finset.Subset.trans hmem hdom
  have hpt := redirect_resistance_table_of_dom_first
    (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
    (fallback (pd i)) (entry (pd i)) (side i hi)
    initial simInitial cost charges serialize exposed
    D parse pad x0 X' hDom (rest (pd i)) b dom (camp (pd i))
    (hdistinct i hi) (hrowsTag i hi) hpos hw hs hc (hm i hi) hinit (hC i hi) hsub
  have hAeq :
      witnessAdversaryFirst
        (MultiRpl.provider (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
          (fallback (pd i)) (entry (pd i)) (side i hi) initial simInitial cost charges serialize exposed)
        (modelEnvT (F := F) (MultiTable.Seed (avgRows pivot m prot pubIn ready aw ae pd wit wal i)) D parse)
        realSourceParser () x0 (camp (pd i)) X' =
      A (pd i) := by
    have hex : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pd j = pd i := ⟨i, hi, rfl⟩
    dsimp only [A]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hgen : ∀ (p₁ p₂ : PD) (hp : p₁ = p₂)
        (w₁ : Fin (m p₁) → ManySpend.Witness F) (w₂ : Fin (m p₂) → ManySpend.Witness F)
        (wl₁ : Fin (m p₁) → WalletStore) (wl₂ : Fin (m p₂) → WalletStore)
        (s₁ : Multi.ScheduleSide (avgRowAt pivot m prot pubIn ready aw ae p₁ w₁ wl₁)
          (fallback p₁) (entry p₁) mu nu 0)
        (s₂ : Multi.ScheduleSide (avgRowAt pivot m prot pubIn ready aw ae p₂ w₂ wl₂)
          (fallback p₂) (entry p₂) mu nu 0),
        witnessAdversaryFirst
          (MultiRpl.provider (avgRowAt pivot m prot pubIn ready aw ae p₂ w₂ wl₂)
            (fallback p₂) (entry p₂) s₂ initial simInitial cost charges serialize exposed)
          (modelEnvT (F := F) (Multi.TableSeed (prot p₂)) D parse)
          realSourceParser () x0 (camp p₂) X' =
        Eq.ndrec (motive := fun q => WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State (Multi.TableSeed (prot q)))
          (witnessAdversaryFirst
            (MultiRpl.provider (avgRowAt pivot m prot pubIn ready aw ae p₁ w₁ wl₁)
              (fallback p₁) (entry p₁) s₁ initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (Multi.TableSeed (prot p₁)) D parse)
            realSourceParser () x0 (camp p₁) X')
          hp := by
      intro p₁ p₂ hp
      subst hp
      intro w₁ w₂ wl₁ wl₂ s₁ s₂
      exact table_witnessAdversaryFirst_eq_of_samePublicFace
        (Multi.TableSeed (prot p₁)) _ _ realSourceParser D parse x0 (camp p₁) X'
        (avgRpl_samePublicFace pivot m prot pubIn ready fallback entry aw ae serialize
          initial simInitial cost charges exposed p₁ w₂ w₁ wl₂ wl₁ s₂ s₁)
    exact hgen (pd hex.choose) (pd i) hex.choose_spec.2
      (wit hex.choose) (wit i) (wal hex.choose) (wal i)
      (side hex.choose hex.choose_spec.1) (side i hi)
  dsimp only at hpt
  rw [hAeq] at hpt
  exact hpt

/-- Statement (3) instantiated at the canonical union carrier `dom := tableUnionCarrier ...`.

The theorem holds for any dominating extractor, also for the unbounded classical one, for which the last term can be 1; it becomes a number only for an extractor with a running time, together with the one-wayness assumption.
A complete list decoder is satisfied by enumeration; that a fast published decoder computes the required polynomial is taken from the literature and is not proved in Lean. -/
theorem redirect_resistance_table_averaged_first
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput parse) D X')
    (rest : ∀ p : PD, MultiCampaign.Rest (prot p))
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (b : HonestCall.Budget)
    (Phi : HonestCall.Law I)
    (pd : I → PD)
    (wit : ∀ i : I, Fin (m (pd i)) → ManySpend.Witness F)
    (wal : ∀ i : I, Fin (m (pd i)) → WalletStore)
    (side : ∀ i : I, i ∈ Phi.weights.map Prod.fst →
      Multi.ScheduleSide (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
        (fallback (pd i)) (entry (pd i)) mu nu 0)
    (camp : PD → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, m (pd i) ≤ 2^20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst, Function.Injective (pubIn (pd i)))
    (hrowsTag : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (m (pd i)), (pubIn (pd i) j).tag = 2)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst, InClass b (camp (pd i))) :
    let dom := tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        rrTableCarrier (avgRows pivot m prot pubIn ready aw ae pd wit wal i')
          (fallback (pd i')) (entry (pd i')) (side i' hi')
          initial simInitial cost charges serialize exposed D parse pad (rest (pd i')) b (camp (pd i'))
      else ∅)
    let A : ∀ (p : PD),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State (Multi.TableSeed (prot p)) :=
      fun p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pd j = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : pd j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryFirst
            (MultiRpl.provider (avgRows pivot m prot pubIn ready aw ae pd wit wal j)
              (fallback (pd j)) (entry (pd j)) (side j hj) initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (Multi.TableSeed (prot (pd j))) D parse)
            realSourceParser () x0 (camp (pd j)) X'
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows pivot m prot pubIn ready aw ae pd wit wal i
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
        let RP := MultiTable.provider rows (fallback (pd i)) (entry (pd i)) (side i hi)
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu (side i hi).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i)) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () (camp (pd i)) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows pivot m prot pubIn ready aw ae pd wit wal i
        let RPL := MultiRpl.provider rows (fallback (pd i)) (entry (pd i)) (side i hi)
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu (side i hi).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i)) wallet
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB (A (pd i))
      else 0) :=
  redirect_resistance_table_averaged_of_dom_first pivot m prot pubIn ready fallback entry aw ae
    serialize initial simInitial cost charges exposed D parse pad x0 X' hDom rest mu nu b _ Phi
    pd wit wal side camp hpos hw hs hc hinit hm hdistinct hrowsTag hC Finset.Subset.rfl

end AveragedOverTablesFirst

end AspisWX
end

#print axioms AspisWX.redirect_resistance_table_averaged_of_dom_first
#print axioms AspisWX.redirect_resistance_table_averaged_first
