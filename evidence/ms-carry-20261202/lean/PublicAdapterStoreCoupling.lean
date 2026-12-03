import PublicCallStoreCoupling
import PublicSimAdapter
noncomputable section
open Classical
namespace ManySpend.PublicSampler
open V1Close PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.AspisPrivacyCertificate50P
open PTOP.ComposeChallenge40P PTOP.ProtocolRecords PTOP.SpecAttemptPivot
open PTOP.LateRowsPivot PTOP.T1AssemblyPivot
open ManySpend.LocalReservation ManySpend.PublicStore
attribute [local irreducible] Finset.univ callExpectation callDraw callStore

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

open PTOP.AspisPrivacyCertificate62

/-- The actual adapter's reply and complete programming list are identical
under the selected-key store relation. Availability remains an explicit
wallet-local equality, rather than a consequence of key disjointness. -/
theorem adapter_visible_same_at
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (x : AspisRR.Public) (st ss : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (hav : available x st = available x ss)
    (same : SameAt (SelectedKeys pc) st.nonces ss.nonces) :
    (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).1 =
    (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x ss pc tape dig).1 := by
  have obs := callDraw_same_at pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x st) (adapterView variant available x ss)
    pc dig rfl rfl hav same id tape
  simp only [adapterResult_visible,obs]

/-- The returned adapter stores retain their different incoming nonce lists
plus the same owned suffix, including failure and exhaustion outcomes. -/
theorem adapter_common_extension
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (x : AspisRR.Public) (st ss : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (hav : available x st = available x ss)
    (same : SameAt (SelectedKeys pc) st.nonces ss.nonces) :
    ∃ extra,
      (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).2.nonces = st.nonces ++ extra ∧
      (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant available serialize x ss pc tape dig).2.nonces = ss.nonces ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2 := by
  exact callStore_common_extension pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x st) (adapterView variant available x ss)
    pc dig rfl rfl hav same id tape

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.adapter_visible_same_at
#print axioms ManySpend.PublicSampler.adapter_common_extension
