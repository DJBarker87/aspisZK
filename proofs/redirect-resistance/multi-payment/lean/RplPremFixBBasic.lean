import RplPremFixBDefs

/-! Discharges FixB provider premises (1)–(3) for `ManySpend.Rpl.provider` in the
exact texts of archive `aspis/blitz-split-20261202` at `1263312ec53`
(`lean/refine/AspisRRFixBProv.lean`):
1. `noPatchOnFailure`: `NoPatchOnFailure (RP exposed) StmtOK calls` (unconditional).
2. `patchAnswersCoinOnly`: `PatchAnswersCoinOnly (RP exposed) calls 960 (rplLabels ...)`
   with `rplLabels _ sc _ := allAttemptLabels ... sc.publicTape` (unconditional).
3. `deliveredPatchGrammarOK`: `DeliveredPatchGrammarOK (RP exposed) (toInput parse) (fun x => x.tag = 2) calls`
   (unconditional).
4. `honestStatementsOK`: `HonestStatementsOK (RP exposed).base law (fun x => x.tag = 2)`
   under `hpolicy : ∀ r, policy r → r.publicInput.tag = 2` (satisfied by every
   `SelectedTranscriptParams.publicStatement` via `source_public_tag`). -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem.FixB
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.Rpl
open ManySpend.RplPrem ManySpend.RplPrem.B2a ManySpend.RplPrem.Grammar ManySpend.RplPrem.Labels
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

private theorem allOut_and {Q A R : Type} {P₁ P₂ : R → Prop} {p : HonestCall.Program Q A R}
    (h1 : AllOut P₁ p) (h2 : AllOut P₂ p) : AllOut (fun r => P₁ r ∧ P₂ r) p := by
  induction p with
  | done r => exact ⟨h1, h2⟩
  | ask q next ih => intro a; exact ih a (h1 a) (h2 a)

private theorem allOut_mono {Q A R : Type} {P₁ P₂ : R → Prop} {p : HonestCall.Program Q A R}
    (h : AllOut P₁ p) (himp : ∀ r, P₁ r → P₂ r) : AllOut P₂ p := by
  induction p with
  | done r => exact himp r h
  | ask q next ih => intro a; exact ih a (h a)

section Basic
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)

/-- Exact coin-only label function in the FixB signature `Nat → Seed → Seed → List State`. -/
def rplLabels (_i : Nat)
    (sc _cc : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    List State :=
  allAttemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint sc.publicTape

variable (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (family : Nat → Witness F) (policy : Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

private theorem allOut_to_realReuse {Q A R : Type} {P : R → Prop} {p : HonestCall.Program Q A R}
    (h : AllOut P p) : AspisRR.RealReuse.AllOut P p := by
  induction p with
  | done r => exact h
  | ask q next ih => intro a; exact ih a (h a)

/-- FixB premise (1): `NoPatchOnFailure` for `ManySpend.Rpl.provider` (unconditional). -/
theorem noPatchOnFailure (exposed : Wire → List Bytes) (StmtOK : Pub → Prop) (calls : Nat) :
    NoPatchOnFailure (RP exposed) StmtOK calls := by
  intro i _ c r x _ m ss cc
  exact allOut_to_realReuse
    (provider_failed_empty_patch pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      i c r x m ss cc)

/-- FixB premise (2): `PatchAnswersCoinOnly` at `P = 960` with `rplLabels` (unconditional). -/
theorem patchAnswersCoinOnly (exposed : Wire → List Bytes) (calls : Nat) :
    PatchAnswersCoinOnly (RP exposed) calls 960
      (rplLabels pivot g base words layout tower ext terminal queryPoint foldPoint) := by
  constructor
  · intro i _ sc cc
    rw [rplLabels, allAttemptLabels_length]
  · intro i _ c r x ss sc cc
    change AspisRR.RealReuse.AllOut (fun w : (HonestCall.Reply Wire × Patch Bytes State) × WalletStore =>
        ∀ qa ∈ w.1.2, qa.2 ∈ allAttemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint sc.publicTape)
      ((RP exposed).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss cc)
    have hfail := provider_failed_empty_patch pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      i c r x (sc.simCoins, sc.publicTape) ss cc
    have hpub := provider_publish_labels_coin_only pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      i c r x (sc.simCoins, sc.publicTape) ss cc
    refine allOut_to_realReuse (allOut_mono (allOut_and hfail hpub) ?_)
    intro w ⟨hf, hp⟩ qa hqa
    cases hrep : w.1.1 with
    | none =>
      rw [hf hrep] at hqa
      cases hqa
    | some pub =>
      exact hp pub hrep qa hqa

/-- FixB premise (3a): `DeliveredPatchGrammarOK` with `StmtOK x := x.tag = 2` (unconditional). -/
theorem deliveredPatchGrammarOK (exposed : Wire → List Bytes)
    (parse : ManySpend2.AspisPublication.FullProofParser) (calls : Nat) :
    DeliveredPatchGrammarOK (RP exposed) (toInput parse) (fun x => x.tag = 2) calls := by
  intro i _ c r x htag m ss cc
  apply allOut_to_realReuse
  convert deliveredPatchGrammar_at_x pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges
    exposed parse i c r x htag m ss cc
  rename_i w
  cases w.1.1 <;> exact Iff.rfl

/-- FixB premise (3b): `HonestStatementsOK` with `StmtOK x := x.tag = 2`, under
`hpolicy : ∀ r, policy r → r.publicInput.tag = 2`. -/
theorem honestStatementsOK (exposed : Wire → List Bytes)
    (law : HonestCall.Law (Draw Unit Bytes State
      (S pivot g base words layout tower ext terminal queryPoint foldPoint)))
    (hpolicy : ∀ r, policy r → r.publicInput.tag = 2) :
    HonestStatementsOK (RP exposed).base law (fun x => x.tag = 2) := by
  intro d _ c r hall
  exact hpolicy r hall.2

end Basic
end ManySpend.RplPrem.FixB
end
#print axioms ManySpend.RplPrem.FixB.noPatchOnFailure
#print axioms ManySpend.RplPrem.FixB.patchAnswersCoinOnly
#print axioms ManySpend.RplPrem.FixB.deliveredPatchGrammarOK
#print axioms ManySpend.RplPrem.FixB.honestStatementsOK
