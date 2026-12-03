import PublicCampaignKeys

noncomputable section
open Classical
namespace ManySpend.PublicKeys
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
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate62

open ManySpend.PublicProvider ManySpend.LocalReservation

/-- Only a reached later call is constrained. Unused ordinal seeds do not
enter the event or this consequence. -/
theorem later_keys_disjoint (mode : Nat → World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (k j : Nat) (real sim : WalletStore)
    (log : Log (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
      (Q := Bytes) (A := State) (Ctx := Unit)) (r : Request) (x : AspisRR.Public)
    (ne : j ≠ k) (reached : Entry.event (.request j r x) ∈ log)
    (hj : mode j = .simulated)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (batch pivot g base words layout tower ext terminal queryPoint foldPoint mode)
      (initial pivot g base words layout tower ext terminal queryPoint foldPoint real sim) k d log) :
    ∀ n, SelectedKeys (d.simSamplerCoins j).simCoins n →
      ¬ SelectedKeys (coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k) n := by
  intro n hn hk
  apply off
  refine ⟨n,(mem_batch pivot g base words layout tower ext terminal queryPoint foldPoint mode d k n).mpr hk,
    Or.inr ⟨j,r,x,ne,reached,?_⟩⟩
  apply (mem_batch pivot g base words layout tower ext terminal queryPoint foldPoint mode d j n).mpr
  simpa only [coins,hj] using hn

end Simulator
end ManySpend.PublicKeys
end
#print axioms ManySpend.PublicKeys.later_keys_disjoint
