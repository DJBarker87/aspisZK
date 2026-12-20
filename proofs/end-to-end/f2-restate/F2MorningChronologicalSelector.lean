import F2MorningPreparedRoster
import F2AverageViewProduction

/-! Receipt-backed prepared plans select the exact typed schedule and
protocol tag of the original conditional simulator draw. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall Classical F2Night
open F2Average
open ManySpend ManySpend.Multi ManySpend.RrFix
open Aeneas.Std PTOP.R2L PTOP.Satisfier PVSim.Causal

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-- The selected tag is the protocol tag used by the exact conditional
draw law, with receipt pairing supplied by chronology. It is computed
after the already allowed salt-nullifier challenge values are present. -/
theorem chronological_selector {I : Type} (Phi : Law I) (H : I → List U8 → DeliveryDigest)
    (ctrl : Native.Policy) (choose : Live.Propose) (n : Nat) (hist : List Native.Receipt)
    (raw : I → Native.Tape n) (fb : Fin (2^20) → PreparedWalletPlan)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool) :
    let issued := fun i => Live.output (H i) ctrl choose n hist (raw i)
    let sched := fun i => Live.rows (issued i)
    let tags := fun i => Live.tag (issued i)
    ∀ (hn : ∀ i, 0 < (sched i).length) (u : Fin (2^20)) (i : I),
    let p := Live.plans sched hn H tags fb u i
    let nfs := p.salts.map (R0P.nullifierHash (scheduleTraceKey sched hn i u))
    (∀ j : Fin (sched i).length, I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled) →
    (∀ j : Fin (sched i).length, (sched i)[j].effects.earlyGuard = eg ∧
      (sched i)[j].effects.traceGuard = tg ∧ (sched i)[j].effects.guard4 = g4) →
    restoreRows p nfs = publicSchedule (sched i) ∧
      restoreProtocols eg tg g4 p nfs = Sim.protocolsAt sched i := by
  dsimp only
  have hc := (Live.chronological Phi H ctrl choose n hist raw fb).2
  intro hn u i hReturn hGuards
  rw [(hc hn).1]
  exact ⟨restoreRows_traceMask _ _ _ hReturn, restoreProtocols_traceMask eg tg g4 _ _ _ hReturn hGuards⟩

#print axioms chronological_selector
end AspisE2E.F2Morning.Probe
