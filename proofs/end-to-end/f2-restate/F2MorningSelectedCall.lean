import F2MorningPreparedSimulator

/-! The original counted simulator call is the selected public adapter
with the original phase marks and patch installation. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2
open ManySpend ManySpend.Multi ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate50P (PC50)
open PVSim.Causal
open V1Close (PublicProtocol)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E] {pivot : Fin 10 → Bool}

/-- The full call trace generated using only one chosen row tape. -/
def selectedCall (P : PublicProtocol pivot K E) (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (i : Nat) (x : AspisRR.Public) (ss : WalletStore)
    (pc : PC50) (tape : SimulatorTape P) :
    PTrace AspisRR.Public Request ManySpend2.AspisPublication.Publication Bytes State Unit
      (Reply ManySpend2.AspisPublication.Publication × WalletStore) :=
  .mark (.samplerStarts i) (.mark (.codeStarts i)
    ((plift (.simulator i .code) (publicCode P ready serialize x ss pc tape)).bind fun w =>
      .program i w.1.2 (.done (w.1.1, w.2))))

theorem simPhaseCall_selected {m : Nat} (rows : Fin m → Row pivot K E)
    (fallback : Fin m) (entry : Nat → Fin m)
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (serialize : Serializer8) (i : Nat) (r : Request) (ss : WalletStore)
    (h : Allowed (schedulePolicy rows entry) r)
    (RP : ProgProvider Unit AspisRR.Public (ManySpend.Witness K) Request
      ManySpend2.AspisPublication.Publication Bytes State Unit WalletStore WalletStore
      (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows))
    (hPhase : RP.simulateP = MultiRpl.phases rows fallback serialize)
    (sc cc : MultiTable.Seed rows) :
    let j := entry r.note
    let row := rows j
    simPhaseCall RP i () r r.publicInput ss sc cc =
      selectedCall row.protocol row.ready serialize i r.publicInput ss sc.simCoins (sc.tapes j) := by
  have hc := simulatorCode_allowed rows fallback entry hdistinct serialize r i ss h (sc.simCoins, sc.tapes) cc
  unfold simPhaseCall
  rw [hPhase]
  change PTrace.mark _ (PTrace.mark _
    ((plift _ ((MultiRpl.phases rows fallback serialize).code i () r r.publicInput
      (sc.simCoins, sc.tapes) ss cc)).bind _)) = _
  rw [hc]
  rfl

#print axioms simPhaseCall_selected
end AspisE2E.F2Morning.Probe
