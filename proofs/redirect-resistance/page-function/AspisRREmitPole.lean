import R2LPAllPoleSplit
import AspisRRAvgDomTable

/-! HVZK pin, step 3: the per-call all-slots pole mass is ZERO.  The emitted prover never refuses at a pole,
so the event `TablePoleAt` (a reached call whose guarded run hits `hasAllSlotsPoleTrace`, which is the
constant `false`) is empty.  `Kpole b = 0`; `tablePoleAt_mass_le` and `tablePole_union_mass_le` keep their
earlier statements and are proved by emptiness of the event.  Earlier value:
`Kpole b = allSlotsCallExtra (phase b.work b.submissions b.calls 0)`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRREmit

open Classical V1Close
open scoped BigOperators
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.Satisfier
open PTOP.ComposeArithmetic22P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.ComposeReadback50P PTOP.ComposeStaged32P PTOP.ComposeReplayX
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive PTOP.T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.FiniteLaw ManySpend.FiniteTree ManySpend.PublicProvider
open ManySpend.PublicCampaign ManySpend.PublicSampler ManySpend.PublicCut ManySpend.AdaptivePublic
open ManySpend.PrefixCandidates ManySpend.CampaignSplice ManySpend.TraceFold
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiCut
open ManySpend.RrFinalM2
open ManySpend.Quick.AllSlots
open AspisRR.RealStatement AspisRR.RealKSBridge AspisRR.Table AspisRR.TableRoot AspisRR.TableGlue
open AspisRR.TableEnv AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRRAvgDom

attribute [-instance] Subtype.instDecidableEq

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- HVZK pin, step 3: the per-call all-slots pole bound for redirect budget `b` is `0`.  (Earlier:
`allSlotsCallExtra (phase b.work b.submissions b.calls 0)`.) -/
def Kpole (_b : HonestCall.Budget) : ℚ := 0

theorem Kpole_nonneg (b : HonestCall.Budget) : 0 ≤ Kpole b := le_rfl

theorem Kpole_eq_zero (b : HonestCall.Budget) : Kpole b = 0 := rfl

section TablePole

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Per-call all-slots pole event for `MultiTable.provider` at honest call index `kF`. -/
def TablePoleAt
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : RplWire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit (MultiTable.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    {n : Nat} (kF : Fin n) (d : Draw Unit Bytes State (MultiTable.Seed rows)) : Prop :=
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  ∃ r deliver next st' ss' j' o',
    ((seek RP env (fun _ => .real) kF.val d C () initial simInitial 0 0 0).runFrom
      d.oracle OracleState.empty).result = .selected () r deliver next st' ss' kF.val j' o' ∧
    Allowed (Multi.schedulePolicy rows entry) r ∧
    let s := MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩
    hasAllSlotsPoleTrace s.pre s.index s.variant (canonicalRep22 s.base s.words s.tower)
      (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s d.oracle)
        (guarded33 (withCoins50 s.s (d.samplerCoins kF.val).realCoins) s.store)) = true

theorem tablePoleAt_false
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : RplWire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit (MultiTable.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    {n : Nat} (kF : Fin n) (d : Draw Unit Bytes State (MultiTable.Seed rows)) :
    ¬ TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed env C kF d := by
  unfold TablePoleAt
  rintro ⟨r, deliver, next, st', ss', j', o', _, _, h⟩
  simp [hasAllSlotsPoleTrace] at h

/-- Per-call all-slots pole mass on `MultiRpl.lawInd` at any carrier `dom`: zero. -/
theorem tablePoleAt_mass_le
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom)
    (kF : Fin b.calls) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed Env C kF) ≤
      Kpole b := by
  intro RP Env wallet lawB
  have h0 := law_mass_mono lawB
    (TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed Env C kF)
    (fun _ => False) (fun d hd => (tablePoleAt_false rows fallback entry side initial simInitial cost charges
      serialize exposed Env C kF d hd).elim)
  have h1 : lawB.mass (fun _ => False) = 0 := by
    unfold HonestCall.Law.mass
    simp
  rw [h1] at h0
  exact h0

/-- Union bound over all `b.calls` honest calls: zero. -/
theorem tablePole_union_mass_le
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => ∃ kF : Fin b.calls,
      TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed Env C kF d) ≤
      (b.calls : ℚ) * Kpole b := by
  intro RP Env wallet lawB
  have h0 := law_mass_mono lawB
    (fun d => ∃ kF : Fin b.calls,
      TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed Env C kF d)
    (fun _ => False) (fun d hd => by
      obtain ⟨kF, hk⟩ := hd
      exact (tablePoleAt_false rows fallback entry side initial simInitial cost charges
        serialize exposed Env C kF d hk).elim)
  have h1 : lawB.mass (fun _ => False) = 0 := by
    unfold HonestCall.Law.mass
    simp
  rw [h1] at h0
  have : (b.calls : ℚ) * Kpole b = 0 := by simp [Kpole]
  rw [this]
  exact h0

end TablePole

#check @Kpole
#check @TablePoleAt
#print axioms Kpole_eq_zero
#print axioms tablePoleAt_mass_le
#print axioms tablePole_union_mass_le

end AspisRREmit
