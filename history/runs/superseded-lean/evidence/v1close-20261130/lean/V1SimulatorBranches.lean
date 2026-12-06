import V1Simulator
import V1RefusalKernel
import V1GuardRefusal

noncomputable section
open Classical
namespace V1Close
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

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- A fixed early guard refusing every length-ten alpha makes the public
simulator attempt independent of all late tapes and field records. -/
theorem simAttemptExpect_declines {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi) (k : Nat) (test : Outcome31 (Pi × List (Bytes × State)) → ℚ)
    (noPass : ∀ alpha : List Q4, alpha.length = 10 → earlyGuard alpha = false) :
    simAttemptExpect pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 k test =
      test (declineOutcome ((publicEnvironment v pc pv k).prelude ())) := by
  have hr (tc : Reader40)
      (emit : (URecord F 22 × V F E 10 64 22) → Unit → Pi × List (Bytes × State))
      (sampled : Option (Option (URecord F 22 × V F E 10 64 22))) :
      render32 (publicEnvironment v pc pv k) (gatesAt (publicChallengeGates earlyGuard traceGuard guard4) tc)
        emit () () () sampled = declineOutcome ((publicEnvironment v pc pv k).prelude ()) :=
    render32_declines _ _ _ _ _ _ _ (public_guard_refuses earlyGuard traceGuard guard4 noPass tc)
  unfold simAttemptExpect
  simp_rw [hr,publicFieldExpect_const]
  have mix (a b : ℚ) : a*b+(1-a)*b = b := by ring
  simp only [mix,average_const]

/-- A public prelude terminal likewise removes every later tape. -/
theorem simAttemptExpect_terminal {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi) (k : Nat) (test : Outcome31 (Pi × List (Bytes × State)) → ℚ)
    (tag : Terminal21) (hterm : (publicEnvironment v pc pv k).prelude () = some tag) :
    simAttemptExpect pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 k test = test (.inl tag) := by
  have hr (tc : Reader40)
      (emit : (URecord F 22 × V F E 10 64 22) → Unit → Pi × List (Bytes × State))
      (sampled : Option (Option (URecord F 22 × V F E 10 64 22))) :
      render32 (publicEnvironment v pc pv k) (gatesAt (publicChallengeGates earlyGuard traceGuard guard4) tc)
        emit () () () sampled = .inl tag := by
    simp only [render32,hterm,Option.elim_some]
  unfold simAttemptExpect
  simp_rw [hr,publicFieldExpect_const]
  have mix (a b : ℚ) : a*b+(1-a)*b = b := by ring
  simp only [mix,average_const]
end Simulator
#print axioms simAttemptExpect_declines
#print axioms simAttemptExpect_terminal
end V1Close
