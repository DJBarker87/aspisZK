import RplRoot3Defs

/-! Delivery-keyed `ProviderRootDataCleanD` for `ManySpend.Rpl.provider`
(`archive/aspis/blitz-split-20261202` at `762a2d6dfaf`, `AspisRRMergeARoot.lean:106-124`).
Proves `ProviderRootDataCleanD` from `rpl_provider_root_data_clean` (`RplRootData.lean:184-221`)
under explicit named coupling hypotheses (`hCallMatch` and `hRawLog`). -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.Root3
open HonestCall HonestCall.Rev2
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
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2 ManySpend.PublicSampler

section RplCleanD
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

theorem rpl_provider_root_data_cleanD_interface
    {Draw : Type}
    (withOracle : Draw → (Bytes → State) → Draw)
    (support : List Draw)
    (shownByD : Draw → Nat → Prop)
    (installedBy : Draw → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (patchesBeforeCall : Draw → Nat → List (Bytes × State × Nat))
    (rawLog : (Bytes → State) → Draw → List (Bytes × State))
    (tgt : Draw → List State)
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hCallMatch : ∀ d ∈ support, ∀ (H : Bytes → State) (owner : Nat) (addr : Bytes),
      let dH := withOracle d H
      shownByD dH owner →
      installedBy dH owner addr →
      rootShape addr →
      ∃ v pc dig tape j pub replay s t,
        callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)) ∧
        call dH H owner addr =
          rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint
            tape j pub H s t ∧
        addr = (rootPatch (execute (HonestCall.Rev2.effective s.patches H) (treeTasks pub)
          (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries)
            (tape j).tr)).1 t).1 ∧
        s.patches = patchesBeforeCall dH owner ∧
        (∀ x ∈ fixedCallTargets pivot g base words layout tower ext terminal queryPoint foldPoint tape,
          x ∈ tgt d))
    (hRawLog : ∀ d ∈ support, ∀ (H : Bytes → State) (owner : Nat) (addr : Bytes),
      let dH := withOracle d H
      shownByD dH owner →
      installedBy dH owner addr →
      rootShape addr →
      ∀ a,
        (∃ p ∈ (call dH H owner addr).ownPaths,
          a ∈ p.reads node (call dH H owner addr).oracle) →
        findPatch (patchesBeforeCall dH owner) a = none →
        (a, H a) ∈ rawLog H d) :
    ProviderRootDataCleanD withOracle support shownByD installedBy rootShape patchesBeforeCall rawLog tgt call := by
  intro d hd H owner addr dH hshown hinst hroot
  obtain ⟨v, pc, dig, tape, j, pub, replay, s, t, hdraw, hrc, haddr, hpatches, hTgt⟩ :=
    hCallMatch d hd H owner addr hshown hinst hroot
  have hraw : ∀ a,
      (∃ p ∈ (rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint
        tape j pub H s t).ownPaths,
        a ∈ p.reads node (HonestCall.Rev2.effective s.patches H)) →
      findPatch s.patches a = none → (a, H a) ∈ rawLog H d := by
    intro a ha hnone
    rw [hpatches] at hnone
    have ha' : ∃ p ∈ (call dH H owner addr).ownPaths,
        a ∈ p.reads node (call dH H owner addr).oracle := by
      rw [hrc]; exact ha
    exact hRawLog d hd H owner addr hshown hinst hroot a ha' hnone
  have clean := rpl_provider_root_data_clean pivot g base words layout tower ext terminal
    queryPoint foldPoint earlyGuard traceGuard guard4 v pc dig tape j pub replay hdraw H s t
    (tgt d) hTgt (rawLog H d) hraw
  dsimp only
  rw [hrc]
  refine ⟨?_, clean.2.1, clean.2.2.1, ?_, clean.2.2.2.2.1, clean.2.2.2.2.2.1,
    clean.2.2.2.2.2.2.1, clean.2.2.2.2.2.2.2.1, clean.2.2.2.2.2.2.2.2⟩
  · rw [haddr]; exact clean.1
  · intro hno p hp a ha
    have hno' : NoEarlierBelowRootPatch s.patches
        (rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint
          tape j pub H s t) := by
      simpa only [hpatches] using hno
    exact clean.2.2.2.1 hno' p hp a ha

end RplCleanD

#print axioms rpl_provider_root_data_cleanD_interface
end ManySpend.Rpl.Root3
