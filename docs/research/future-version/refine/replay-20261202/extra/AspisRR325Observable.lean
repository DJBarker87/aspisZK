import AspisRR324NodeFresh
import AspisRRKS83Extractor
import AspisRR165TerminalEnd

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round325
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round320 AspisRR.Round322
attribute [local instance] Classical.propDecidable

/-- Executable frame replay is retained; only recorded node recovery is parameterised. -/
def recordedWords (node : NodeAddress) (r : RawCutProverCompiler.RunView) :
    CanonicalCutEnrichedTranscript.Words :=
  let f0 := RawCommitmentFrameReplay.frameFromView r 0
  let f2 := RawCommitmentFrameReplay.frameFromView r 2
  let f30 := RawCommitmentFrameReplay.frameFromView r 30
  CanonicalCutEnrichedTranscript.wordsFromMaps
    (fun i => RoundKS79.cutMap (childrenNode node) 0x71 480 r.1 f0
      (RawCutWordsFromView.rootFrom 8 f0) i.val)
    (fun i => RoundKS79.cutMap (childrenNode node) 0xf1 128 r.1 f2
      (RawCutWordsFromView.rootFrom 8 f2) i.val)
    (fun i => RoundKS79.cutMap (childrenNode node) 0x72 128 r.1 f30
      (RawCutWordsFromView.rootFrom 9 f30) i.val)

def extract (node : NodeAddress) (r : Run) (coins : HonestIdeal.Coins) :
    Option SpendRelation.Wspend :=
  RoundKS83.extractWords r.2.1.forgery.statement (recordedWords node (extractorView r)) coins

def KSFailure (node : NodeAddress) (r : Run) (coins : HonestIdeal.Coins) : Prop :=
  r.2.2 = true ∧ extract node r coins = none

def WinRR (node : NodeAddress) (r : Run) (coins : HonestIdeal.Coins) : Prop :=
  r.2.2 = true ∧ NewStatement r ∧ extract node r coins = none

def weakMass (node : NodeAddress) (P : Program Bytes State (Outcome × Bool)) : ℚ :=
  lazyMean P emptyTable (fun r => mean (fun coins : HonestIdeal.Coins =>
    if WinRR node r coins then 1 else 0))

/-- Both execution and extraction use the selected format. -/
def terminalMass (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (G : Trace SRun Outcome) : ℚ :=
  weakMass node (erase (VisitTrace.experiment D d G))

/-- The observer used by the root split is computed at this same node function. -/
def reused (node : NodeAddress) (T : Trace SRun (Outcome × Bool))
    (coins : HonestIdeal.Coins) (z : Round56.Observation) : Prop :=
  RootSplit.ReusedAccept (Round321.own node T) (z.1,z.2.1) coins

def FreshKS (node : NodeAddress) (produced : Run → List State)
    (r : Run) (coins : HonestIdeal.Coins) : Prop :=
  KSFailure node r coins ∧ ¬ RootSplit.Reused produced r

/-- No event equality across formats is used by these instance results. -/
theorem childrenNode_old : childrenNode Fixed.nodeAddress = BinMerkle32Path.nodeInput := by
  funext c
  rfl

theorem recordedWords_old (r : RawCutProverCompiler.RunView) :
    recordedWords Fixed.nodeAddress r = RawCutWordsFromRunExecutableBin.wordsFromRun r := by
  unfold recordedWords RawCutWordsFromRunExecutableBin.wordsFromRun
  rw [RawCutRecordedWordsExecutableBin.wordsFromRecordedCutsExec_eq_wordsFromRawCuts]
  unfold BinCanonicalCutWords.wordsFromRawCuts BinCanonicalCutWords.rawC1Map
    BinCanonicalCutWords.rawC2Map BinCanonicalCutWords.rawFoldedMap
    BinRawByteCutStability.recoverAt RoundKS79.cutMap
  simp only [childrenNode_old, RoundKS62.nodes_old]

theorem extract_old (r : Run) (coins : HonestIdeal.Coins) :
    extract Fixed.nodeAddress r coins =
      RawRecordedPublicSpendExtractorBin.extract (extractorView r) coins := by
  unfold extract
  rw [recordedWords_old]
  exact RoundKS83.extractWords_recorded (extractorView r) coins

theorem KSFailure_old (r : Run) (coins : HonestIdeal.Coins) :
    KSFailure Fixed.nodeAddress r coins ↔ HonestIdeal.KSFailure r coins := by
  simp only [KSFailure, HonestIdeal.KSFailure, extract_old]

theorem WinRR_old (r : Run) (coins : HonestIdeal.Coins) :
    WinRR Fixed.nodeAddress r coins ↔ AspisRR.WinRR r coins := by
  simp only [WinRR, AspisRR.WinRR, extract_old]

theorem weakMass_old (P : Program Bytes State (Outcome × Bool)) :
    weakMass Fixed.nodeAddress P = AspisRR.weakMass P := by
  simp only [weakMass, AspisRR.weakMass, WinRR_old]
  rfl

theorem terminalMass_old (D : LiteralByteProtocol.Decoder) (G : Trace SRun Outcome) :
    terminalMass Fixed.nodeAddress D AspisR33.dV_aspisR33 G =
      AspisRR.weakMass (erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) :=
  weakMass_old _

theorem reused_old (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (z : Round56.Observation) :
    reused Fixed.nodeAddress T coins z ↔ Round154.reused T coins z := by
  simp only [reused, Round154.reused, Round321.own_old]

/-- The same run and coins split into fresh failure or accepted root reuse. -/
theorem failure_root_split (node : NodeAddress) (produced : Run → List State)
    (r : Run) (coins : HonestIdeal.Coins) (win : WinRR node r coins) :
    FreshKS node produced r coins ∨ RootSplit.ReusedAccept produced r coins := by
  by_cases hr : RootSplit.Reused produced r
  · exact Or.inr ⟨win.1,win.2.1,hr⟩
  · exact Or.inl ⟨⟨win.1,win.2.2⟩,hr⟩

/-- Replay and protocol frames agree on their covered proof-row domain. -/
theorem recordedWords_eq (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (r : RawCutProverCompiler.RunView) (valid : RawCutWordsFromRunExecutableBin.ValidPrefix r) :
    recordedWords node r = RoundKS79.wordsFromRun (childrenNode node) D r := by
  obtain ⟨h0,h2,h30⟩ := RawCommitmentFrameReplayCorrect.frameFromView_commitments_eq D r valid
  simp only [RawCutWordsFromView.frameFromView] at h0 h2 h30
  unfold recordedWords RoundKS79.wordsFromRun
  rw [h0,h2,h30]
  rfl

#print axioms childrenNode_old
#print axioms recordedWords_old
#print axioms extract_old
#print axioms KSFailure_old
#print axioms WinRR_old
#print axioms weakMass_old
#print axioms terminalMass_old
#print axioms reused_old
#print axioms failure_root_split
#print axioms recordedWords_eq
end AspisRR.Round325
end
