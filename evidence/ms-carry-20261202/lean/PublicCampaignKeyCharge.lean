import PublicCampaignKeyAtoms
import ProgrammedKeyEventBinding

noncomputable section
open Classical
namespace ManySpend.PublicCampaign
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
open ManySpend.PublicProvider ManySpend.FiniteLaw
open scoped BigOperators
open PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PTOP.AspisPrivacyCertificate62


open HonestCall.RevPublic

/-- Exact coordinate-pair charge for the NEW campaign law and provider keys.
Both schedules and both retained initial stores are included. The sole event
coverage premise is the reached horizon in the two actual logs. -/
theorem key_union_bound (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (k : Fin n) (modes : Fin 2 → Nat → World) (initial simInitial : WalletStore)
    (logs : Fin 2 → Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      Log (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
        (Q := Bytes) (A := State) (Ctx := Unit))
    (horizon : ∀ t d j r x, Entry.event (.request j r x) ∈ logs t d → j < n) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest (walletLaw mu nu keys)).mass
      (fun d => ∃ t, KeyClash
        (PublicKeys.batch pivot g base words layout tower ext terminal queryPoint foldPoint (modes t))
        (PublicKeys.initial pivot g base words layout tower ext terminal queryPoint foldPoint initial simInitial)
        k.val d (logs t d)) ≤
      (2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K +
        2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) /
          (2 : ℚ)^190 := by
  have bound := keyClash_mass
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest (walletLaw mu nu keys))
    n PTOP.CallLawPivot.K k.val k.isLt
    (fun t d i a => PublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint (modes t) d i (a,.nonce))
    (initial.nonces.map Prod.snd ++ simInitial.nonces.map Prod.snd) logs horizon
    (1 / (2 : ℚ)^190)
    (by
      intro t j hj a b
      have jlt := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      have ne : (⟨j,jlt⟩ : Fin n) ≠ k := by
        intro eq
        exact (Finset.mem_erase.mp hj).1 (congrArg Fin.val eq)
      exact law_cross_key_atom pivot g base words layout tower ext terminal queryPoint foldPoint
        D n rest mu nu keys k ⟨j,jlt⟩ ne (modes t) a b)
    (by
      intro t a b
      exact law_initial_key_atom pivot g base words layout tower ext terminal queryPoint foldPoint
        D n rest mu nu keys k (modes t) a _)
  unfold PublicKeys.batch PublicKeys.initial
  simpa only [List.length_append,List.length_map,div_eq_mul_inv,one_mul] using bound

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.key_union_bound
