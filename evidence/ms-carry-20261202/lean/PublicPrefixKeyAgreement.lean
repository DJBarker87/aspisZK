import PublicCampaignKeys
import NativePrefixOwnership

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

open ManySpend.NativeProvenance

/-- Earlier native ownership plus actual reached requests discharges the
foreign-reservation origin premise of off_keyClash_foreign. -/
theorem prefix_same_at (mode : Nat → World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (k : Nat) (real sim st ss : WalletStore)
    (log : Log (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
      (Q := Bytes) (A := State) (Ctx := Unit))
    (before : ∀ j, j < k → mode j = .real)
    (owned : OwnedExtension (EarlierKeys (fun j => (d.samplerCoins j).realCoins) k) real.nonces st.nonces)
    (simStore : ss.nonces = sim.nonces)
    (requests : ∀ j, j < k → ∃ r x, Entry.event (.request j r x) ∈ log)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (batch pivot g base words layout tower ext terminal queryPoint foldPoint mode)
      (initial pivot g base words layout tower ext terminal queryPoint foldPoint real sim) k d log) :
    SameAt (SelectedKeys (coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k))
      st.nonces ss.nonces := by
  have realOrigin : ∀ e ∈ st.nonces,
      e.2 ∈ initial pivot g base words layout tower ext terminal queryPoint foldPoint real sim d ∨
      ∃ j r x, j ≠ k ∧ Entry.event (.request j r x) ∈ log ∧
        e.2 ∈ batch pivot g base words layout tower ext terminal queryPoint foldPoint mode d j := by
    obtain ⟨extra,eq,own⟩ := owned
    intro e he
    rw [eq] at he
    rcases List.mem_append.mp he with old | added
    · left
      exact List.mem_append_left _ (List.mem_map.mpr ⟨e,old,rfl⟩)
    · obtain ⟨j,hj,key⟩ := own e added
      obtain ⟨r,x,req⟩ := requests j hj
      right
      refine ⟨j,r,x,by omega,req,?_⟩
      apply (mem_batch pivot g base words layout tower ext terminal queryPoint foldPoint mode d j e.2).mpr
      simpa only [coins,before j hj] using key
  have simOrigin : ∀ e ∈ ss.nonces,
      e.2 ∈ initial pivot g base words layout tower ext terminal queryPoint foldPoint real sim d ∨
      ∃ j r x, j ≠ k ∧ Entry.event (.request j r x) ∈ log ∧
        e.2 ∈ batch pivot g base words layout tower ext terminal queryPoint foldPoint mode d j := by
    intro e he
    left
    rw [simStore] at he
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  have realNo := off_keyClash_foreign pivot g base words layout tower ext terminal queryPoint foldPoint
    mode d k real sim log st.nonces realOrigin off
  have simNo := off_keyClash_foreign pivot g base words layout tower ext terminal queryPoint foldPoint
    mode d k real sim log ss.nonces simOrigin off
  intro key selected
  constructor
  · rintro ⟨e,he,eq⟩
    exact False.elim (realNo e he (eq ▸ selected))
  · rintro ⟨e,he,eq⟩
    exact False.elim (simNo e he (eq ▸ selected))

end Simulator
end ManySpend.PublicKeys
end
#print axioms ManySpend.PublicKeys.prefix_same_at
