import MultiProvider
import AspisPrefixCandidatesRA

noncomputable section
open Classical
namespace ManySpend.MultiCandidates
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
open ManySpend.FiniteTree ManySpend.CampaignSplice
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)

def fallbackStart : Start F :=
  ⟨(rows fallback).witness,(rows fallback).publicInput,(rows fallback).wallet⟩

def protocolAt (s : Start F) := (rows (Multi.lookup rows fallback s.publicInput)).protocol

def dataAt (s : Start F) :=
  let row := rows (Multi.lookup rows fallback s.publicInput)
  candidateData row.protocol row.aw row.ae s.witness s.publicInput s.wallet

variable (distinct : Function.Injective (fun i => (rows i).publicInput))
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)

include distinct side in
/-- Pure binding of fallback/allowed starts to the original per-payment facts. -/
theorem hypotheses_at_start (s : Start F)
    (hs : s = fallbackStart rows fallback ∨
      ∃ r st, Allowed (Multi.schedulePolicy rows entry) r ∧
        s = ⟨Multi.scheduleFamily rows entry r.note,r.publicInput,st⟩) :
    StatementHypotheses (dataAt rows fallback s) epsChk := by
  rcases hs with h | ⟨r,st,hr,h⟩
  · subst s
    unfold dataAt fallbackStart
    rw [Multi.lookup_entry rows fallback distinct fallback]
    exact side.stmtFallback
  · subst s
    exact side.stmtAllowed r st hr

variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
set_option hygiene false in
local notation "RP" => MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
set_option hygiene false in
local notation "Seed" => MultiTable.Seed rows
variable (env : Environment AspisRR.Public (ManySpend.Witness F) ManySpend2.AspisPublication.Publication
    Bytes State Unit Seed) (k : Nat) (d : Draw Unit Bytes State Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
set_option hygiene false in
local notation "p" => prefixProgram RP env k d C ()
set_option hygiene false in
local notation "starts" => startRA RP env k d C () (Multi.scheduleFamily rows entry) (fallbackStart rows fallback)

include distinct in
/-- Every actual finite prefix candidate satisfies the one-payment predicates;
denied and finished cuts use the valid fallback rather than a malformed input. -/
theorem prefix_hypotheses (i : Candidate p) :
    StatementHypotheses (dataAt rows fallback (starts i)) epsChk := by
  apply hypotheses_at_start rows fallback entry distinct side
  rcases startRA_cases RP env k d C () (Multi.scheduleFamily rows entry) (fallbackStart rows fallback) i with
    h | ⟨ctx,r,st,hr,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨r,st,hr,h⟩

end ManySpend.MultiCandidates
end
#print axioms ManySpend.MultiCandidates.hypotheses_at_start
#print axioms ManySpend.MultiCandidates.prefix_hypotheses
