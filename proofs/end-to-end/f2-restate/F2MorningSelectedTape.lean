import F2MorningChronologicalSelector

/-! The selected public protocol tag also determines the exact normalized
simulator tape law. The tape is sampled after selection at this interface. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall F2Night F2Average Aeneas.Std
open PTOP.R2L PTOP.Satisfier PVSim.Causal
open PTOP.AspisPrivacyCertificate50P (PC50)
open AspisRR.RealWitnessGame ManySpend ManySpend.FiniteLaw ManySpend.RrFix ManySpend.PublicSampler

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-- The tag and its normalized law travel together, retaining the
dependent terminal and layout of each row tape. -/
def taggedReplayLaw (wallet : Law PC50) (n : Nat) (P : ProtSig) :
    Σ S : ProtSig, Law (Fin n → ReplayCoin S.2) :=
  ⟨P, tapeLaw (replayCoinLaw P.2 wallet) n⟩

theorem chronological_tape_law {I : Type} (Phi : Law I) (H : I → List U8 → DeliveryDigest)
    (ctrl : Native.Policy) (choose : Live.Propose) (n : Nat) (hist : List Native.Receipt)
    (raw : I → Native.Tape n) (fb : Fin (2^20) → PreparedWalletPlan)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool) (wallet : Law PC50) (calls : Nat) :
    let issued := fun i => Live.output (H i) ctrl choose n hist (raw i)
    let sched := fun i => Live.rows (issued i)
    let tags := fun i => Live.tag (issued i)
    ∀ (hn : ∀ i, 0 < (sched i).length) (u : Fin (2^20)) (i : I),
    let p := Live.plans sched hn H tags fb u i
    let nfs := p.salts.map (R0P.nullifierHash (scheduleTraceKey sched hn i u))
    (∀ j : Fin (sched i).length, I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled) →
    (∀ j : Fin (sched i).length, (sched i)[j].effects.earlyGuard = eg ∧
      (sched i)[j].effects.traceGuard = tg ∧ (sched i)[j].effects.guard4 = g4) →
    taggedReplayLaw wallet calls (restoreProtocols eg tg g4 p nfs) =
      taggedReplayLaw wallet calls (Sim.protocolsAt sched i) := by
  intro issued sched tags hn u i p nfs hReturn hGuards
  exact congrArg (taggedReplayLaw wallet calls)
    ((chronological_selector Phi H ctrl choose n hist raw fb eg tg g4 hn u i hReturn hGuards).2)

#print axioms chronological_tape_law
end AspisE2E.F2Morning.Probe
