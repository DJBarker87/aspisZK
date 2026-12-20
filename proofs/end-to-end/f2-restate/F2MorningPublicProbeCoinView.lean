import F2MorningCountedPostChallenge
import F2MorningProbeCallTail

/-! The public reduction fills unused seed fields from its common
coins without borrowing the original private tail seed. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisRR.RealSwap
open ManySpend ManySpend.Multi
open PTOP.R2L PTOP.Satisfier PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open PVSim.Causal
open AspisE2E.F2Count AspisE2E.F2Reduction
open AspisE2E.WitnessHardnessN1 (Key)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private abbrev Pub := ManySpend2.AspisPublication.Publication

/-- Conditional equality of the full original replay result at the real
KDF function, including its ordered handed statements. Only the oracle
background is retained as a separate operand. -/
theorem publicProbeView_exec_eq {m n : Nat} (rows : Fin m → Row Compile.maskPivot F E)
    (fallback : Fin m) (serialize : Serializer8)
    (RP : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) Request Pub Bytes State Unit
      WalletStore WalletStore (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows))
    (hPhase : RP.simulateP = MultiRpl.phases rows fallback serialize)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Pub Bytes State Unit (MultiTable.Seed rows))
    (hOwn : ∀ c x w sd, env.ownProve c x w sd = .done none)
    (dom : Finset Bytes) (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (H : ↥dom → State) (seed : Fin n → ReplayCoin (MultiTable.protocols rows)) (hn : 0 < n)
    (x0 : AspisRR.Public) (p : Explicit AspisRR.Public (ManySpend.Witness F) Request Pub Bytes State Unit)
    (F : Point → Key) (hCalls : CallsBelow n (forget F p)) :
    let P := MultiTable.protocols rows
    let v := restoreView P dom n rest H seed
    let w := publicProbeView P seed hn v.oracle
    let O := pubOracle RP.base ()
    (advTree RP env () x0 v p).eval (Function.uncurry O) F =
      (advTree RP env () x0 w p).eval (Function.uncurry O) F := by
  intro P v w O
  rw [← qeval_erase O F, ← qeval_erase O F]
  simp only [advTree, erase_compileJ]
  have hs (i : Nat) (hi : i < n) (c : Unit) (r : Request) (x : AspisRR.Public) (ss : WalletStore) :
      simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i) =
        simPhaseCall RP i c r x ss (w.simSamplerCoins i) (w.simCodeCoins i) := by
    unfold simPhaseCall
    rw [hPhase]
    simp only [v, w, restoreView, publicProbeView, hi, dite_eq_left, MultiRpl.phases]
  rw [qrunJ_view_callsBelow RP env v w x0 n rfl hs
    (fun c x witness _ => by rw [hOwn, hOwn]) (forget F p) () RP.base.initial RP.base.simInitial
    0 0 0 OracleState.empty hCalls]

#print axioms publicProbeView_exec_eq
end AspisE2E.F2Morning.Probe
