import PublicCallSampler
import PublicRetryTerminal
import PublicRenderTerminal

noncomputable section
open Classical
namespace ManySpend.PublicSampler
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

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




/-- Every terminal of the public sampler is exactly its public environment
terminal; total allocation is built into publicEnvironment. -/
theorem attemptDraw_terminal_iff {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (tag : Terminal21) :
    attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 k seed = .inl tag ↔
      (publicEnvironment v pc pv k).prelude () = some tag := by
  unfold attemptDraw
  exact render_terminal_iff _ _ _ () () () _ rfl rfl tag

/-- Recover reservations from the complete observable model outcome. Terminal
indices are recovered by a public scan, not guessed or sampled again. -/
def observedAttempts {Pi : Type} (env : Nat → Option Terminal21) : Observation31 Pi → Nat
  | .inl _ => ((firstTerminal env PTOP.CallLawPivot.K 0).map (fun z => z.1+1)).getD PTOP.CallLawPivot.K
  | .inr none => PTOP.CallLawPivot.K
  | .inr (some (i,_)) => i.val+1

theorem retry_observedAttempts {S Pi : Type} (step : Nat → S → Outcome31 Pi)
    (env : Nat → Option Terminal21)
    (terminal : ∀ k seed tag, step k seed = .inl tag ↔ env k = some tag)
    (tape : Fin PTOP.CallLawPivot.K → S) :
    observedAttempts env (modelOutput31 (runRetry step retry31 PTOP.CallLawPivot.K 0 tape)) =
      (runRetry step retry31 PTOP.CallLawPivot.K 0 tape).elim PTOP.CallLawPivot.K (fun p => p.1.val+1) := by
  cases hr : runRetry step retry31 PTOP.CallLawPivot.K 0 tape with
  | none => rfl
  | some z =>
    obtain ⟨i,o⟩ := z
    cases o with
    | inl tag =>
      have h := runRetry_terminal_index step env terminal _ 0 tape i tag hr
      simp only [modelOutput31,observedAttempts,h,Option.map_some,Option.getD_some,
        Option.elim_some,Nat.zero_add]
    | inr p =>
      cases p with
      | none => exact False.elim ((runRetry_nonretry step retry31 _ 0 tape i (.inr none) hr) trivial)
      | some p => rfl

theorem callStore_from_observation {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    callStore pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 tape =
    publicStoreAt v pc pv (observedAttempts (fun k => (publicEnvironment v pc pv k).prelude ())
      (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc pv publish0 tape)) := by
  unfold callStore callDraw callOutcome
  rw [retry_observedAttempts _ _ (fun k seed tag =>
    attemptDraw_terminal_iff pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 k seed tag)]

end Simulator
end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.attemptDraw_terminal_iff
#print axioms ManySpend.PublicSampler.retry_observedAttempts
#print axioms ManySpend.PublicSampler.callStore_from_observation
