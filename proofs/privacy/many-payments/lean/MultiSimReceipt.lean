import MultiProvider
import PublicAdapterRelation
import PublicStoreProvenance

noncomputable section
open Classical
namespace ManySpend.MultiTable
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

open HonestCall HonestCall.Rev2 ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open PTOP.AspisPrivacyCertificate62
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)

variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
local notation "Wire" => ManySpend2.AspisPublication.Publication
set_option hygiene false in
local notation "RP" => provider rows fallback entry side initial simInitial cost charges serialize exposed
open ManySpend.LocalReservation HonestCall.RevPublic

/-- Public-only selected-row adapter; common coins, one selected tape. -/
def adapterAt (x : AspisRR.Public) (st : WalletStore) (seed : Seed rows) (dig : State) :=
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  PublicSampler.adapterResult pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    (fun _ => sourceVariant P row.aw row.ae ⟨row.witness,row.publicInput,row.wallet⟩)
    (fun x _ => row.ready x) serialize x st seed.simCoins (seed.tapes j) dig

/-- The actual simulator asks the public anchor, installs every patch, then
returns the reply. Its code seed is unused. -/
theorem simPhase_trace (i : Nat) (r : Request) (x : AspisRR.Public)
    (st : WalletStore) (sc cc : Seed rows) :
    simPhaseCall RP i () r x st sc cc =
    .mark (.samplerStarts i) (.mark (.codeStarts i)
      (.read (.simulator i .code) x.pubBytes (fun dig =>
        let z := adapterAt rows fallback serialize x st sc dig
        .program i z.1.2 (.done (z.1.1,z.2))))) := rfl

/-- Equal selected-key stores give equal visible adapter outputs and preserve
any store relation covering those keys. Readiness is store-free by construction. -/
theorem adapterAt_relation (x : AspisRR.Public) (st ss : WalletStore)
    (sc : Seed rows) (dig : State) (keys : State → Prop)
    (same : SameAt keys st.nonces ss.nonces)
    (used : ∀ n, SelectedKeys sc.simCoins n → keys n) :
    let left := adapterAt rows fallback serialize x st sc dig
    let right := adapterAt rows fallback serialize x ss sc dig
    left.1 = right.1 ∧ SameAt keys left.2.nonces right.2.nonces := by
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  exact PublicSampler.adapter_relation pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    (fun _ => sourceVariant P row.aw row.ae ⟨row.witness,row.publicInput,row.wallet⟩)
    (fun x _ => row.ready x) serialize x st ss sc.simCoins (sc.tapes j) dig keys same used rfl

/-- Every reservation returned by the selected adapter is old or call-owned. -/
theorem adapterAt_reservations (x : AspisRR.Public) (st : WalletStore)
    (sc : Seed rows) (dig : State) :
    ∃ extra, (adapterAt rows fallback serialize x st sc dig).2.nonces = st.nonces ++ extra ∧
      ∀ e ∈ extra, SelectedKeys sc.simCoins e.2 := by
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  exact PublicSampler.adapterResult_reservations pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    (fun _ => sourceVariant P row.aw row.ae ⟨row.witness,row.publicInput,row.wallet⟩)
    (fun x _ => row.ready x) serialize x st sc.simCoins (sc.tapes j) dig

/-- Full programmed-phase coupling: wire reply, journal and final oracle are
identical; returned nonce stores preserve the stated selected-key relation. -/
theorem simPhase_relation (i : Nat) (r : Request)
    (x : AspisRR.Public) (st ss : WalletStore) (sc cc : Seed rows)
    (H : Bytes → State) (state : OracleState Bytes State)
    (keys : State → Prop) (same : SameAt keys st.nonces ss.nonces)
    (used : ∀ n, SelectedKeys sc.simCoins n → keys n) :
    let left := (simPhaseCall RP i () r x st sc cc).runFrom H state
    let right := (simPhaseCall RP i () r x ss sc cc).runFrom H state
    left.result.1 = right.result.1 ∧ left.journal = right.journal ∧ left.final = right.final ∧
      SameAt keys left.result.2.nonces right.result.2.nonces := by
  have h := adapterAt_relation rows fallback serialize x st ss sc
    (effective state.patches H x.pubBytes) keys same used
  dsimp only at h ⊢
  rw [simPhase_trace,simPhase_trace]
  simp only [PTrace.runFrom]
  exact ⟨congrArg Prod.fst h.1,by rw [congrArg Prod.snd h.1],by rw [congrArg Prod.snd h.1],h.2⟩

/-- A selected simulated call changes its nonce store only on its own keys. -/
theorem simPhase_frame (i : Nat) (r : Request) (x : AspisRR.Public)
    (ss : WalletStore) (sc cc : Seed rows) (H : Bytes → State) (state : OracleState Bytes State) :
    SameAt (fun n => ¬ SelectedKeys sc.simCoins n)
      ((simPhaseCall RP i () r x ss sc cc).runFrom H state).result.2.nonces ss.nonces := by
  rw [simPhase_trace]
  simp only [PTrace.runFrom]
  obtain ⟨extra,eq,owned⟩ := adapterAt_reservations rows fallback serialize x ss sc
    (effective state.patches H x.pubBytes)
  rw [eq]
  exact sameAt_remove_foreign _ ss.nonces extra (fun e he hn => hn (owned e he))

end ManySpend.MultiTable
end
#print axioms ManySpend.MultiTable.simPhase_trace
#print axioms ManySpend.MultiTable.adapterAt_relation
#print axioms ManySpend.MultiTable.adapterAt_reservations
#print axioms ManySpend.MultiTable.simPhase_relation
#print axioms ManySpend.MultiTable.simPhase_frame
