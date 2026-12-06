import RplRoot3Defs
import RplRoot2Inventory

/-! Delivery-keyed `ProviderCallInventoryD` for `ManySpend.Rpl.provider`
(`archive/aspis/blitz-split-20261202` at `762a2d6dfaf`, `AspisRRMergeARoot.lean:149-160`).
Uses `rplInvOf`, `rplInvOf_card_le_264`, and `pullback_mono` from `RplRoot2Inventory`. -/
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

section RplInventoryD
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

theorem rpl_provider_call_inventoryD
    {Draw : Type}
    (withOracle : Draw → (Bytes → State) → Draw)
    (support : List Draw)
    (shownByD : Draw → Nat → Prop)
    (installedBy : Draw → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (n : Nat)
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (pubOf : Draw → Fin n → PVSim.Causal.Publication)
    (hPub : ∀ d ∈ support, ∀ (owner : Fin n),
      ∃ v pc dig tape j replay,
        callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pubOf d owner, replay)))
    (hOpenedSub : ∀ d ∈ support, ∀ (owner : Fin n) (k : Fin 3) (H : Bytes → State) (addr : Bytes),
      let dH := withOracle d H
      shownByD dH owner.val →
      installedBy dH owner.val addr →
      rootShape addr →
      (call dH H owner.val addr).opened ⊆ opened (pubOf d owner) k) :
    ProviderCallInventoryD withOracle support shownByD installedBy rootShape n call
      (fun d owner k => rplInvOf (pubOf d owner) k) := by
  intro d hd owner k
  obtain ⟨v, pc, dig, tape, j, replay, hdraw⟩ := hPub d hd owner
  refine ⟨?_, ?_⟩
  · exact rplInvOf_card_le_264 pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape j (pubOf d owner) replay hdraw (fun _ => default) k
  · intro H addr dH hshown hinst hroot
    exact pullback_mono (hOpenedSub d hd owner k H addr hshown hinst hroot)

end RplInventoryD

#print axioms rpl_provider_call_inventoryD
end ManySpend.Rpl.Root3
