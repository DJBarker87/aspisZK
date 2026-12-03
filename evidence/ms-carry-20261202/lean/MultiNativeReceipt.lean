import MultiProvider
import PublicNativeProvenance
import ProgrammedEmbeddedReadBudget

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
open ManySpend.LocalReservation ManySpend.NativeProvenance HonestCall.RevPublic

/-- Native code selected by the PUBLIC statement, with the selected dependent
seed coordinate. No equality between protocols at different rows is used. -/
def nativeAt (i : Nat) (r : Request) (x : AspisRR.Public) (w : Witness F)
    (pc : PC50) (st : WalletStore) (seed : Seed rows) :=
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  PublicProvider.nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
    i () r x w pc st (Multi.projectSeed (protocols rows) j seed)

/-- Selected-row execution receipt for the actual sampler and code phases. -/
theorem native_phase_trace (i : Nat) (r : Request) (x : AspisRR.Public)
    (st : WalletStore) (sc cc : Seed rows) :
    phaseCall ((RP).base.honest ()) (.sampler i) (.code i) i () r x st sc cc =
      .mark (.samplerStarts i) (.mark (.codeStarts i)
        (HonestCall.lift (.code i)
          (nativeAt rows fallback serialize i r x (Multi.scheduleFamily rows entry r.note)
            sc.realCoins st cc))) := rfl

/-- Scalar native ownership, specialized at the selected row. -/
theorem nativeAt_owned (i : Nat) (r : Request) (x : AspisRR.Public) (w : Witness F)
    (pc : PC50) (st : WalletStore) (seed : Seed rows) (H : Bytes → State) :
    OwnedExtension (SelectedKeys pc) st.nonces
      (((HonestCall.lift (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
        (Ctx := Unit) (.code i) (nativeAt rows fallback serialize i r x w pc st seed)).run H).1.2.nonces) := by
  let row := rows (Multi.lookup rows fallback x)
  let P := row.protocol
  exact PublicProvider.nativeCode_owned pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
    i r x w pc st (Multi.projectSeed (protocols rows) (Multi.lookup rows fallback x) seed) H

/-- Real checked calls add only nonce keys from their actual real sampler,
including refusal and failure branches and an arbitrary programmed oracle. -/
theorem checked_real_owned
    (d : Draw Unit Bytes State (Seed rows))
    (i : Nat) (r : Request) (st ss : WalletStore) (H : Bytes → State) (state : OracleState Bytes State) :
    OwnedExtension (SelectedKeys (d.samplerCoins i).realCoins) st.nonces
      ((pcheckedCall RP .real d i () r st ss).runFrom H state).result.2.1.nonces := by
  rw [pcheckedCall,(runFrom_embed_effective H _ state).1]
  simp only [checkedCall,Trace.run]
  split
  · simp only [Trace.run,run_bind]
    rw [show d.family = () from Subsingleton.elim _ _,native_phase_trace]
    simp only [Trace.run]
    exact nativeAt_owned rows fallback serialize i r r.publicInput
      (Multi.scheduleFamily rows entry r.note) (d.samplerCoins i).realCoins st (d.codeCoins i) _
  · exact extension_refl _ _

end ManySpend.MultiTable
end
#print axioms ManySpend.MultiTable.native_phase_trace
#print axioms ManySpend.MultiTable.nativeAt_owned
#print axioms ManySpend.MultiTable.checked_real_owned
