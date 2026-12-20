import F2MorningSharedTableGuard
import AspisRRTableRoot

/-! Apply the existing FixD fresh-extraction theorem on the exact
shared transcript law and transfer its full result back. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 1400
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall HonestCall.Rev2 ManySpend ManySpend.FiniteLaw
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisR1.BinCombinedMerkleCollision (kappa)
open PTOP PTOP.AspisPrivacyCertificate50P
open PTOP.T1AssemblyPivot (indicator)
open AspisRR.BlitzAll4 AspisRR.SplitA
open AspisRR.BlitzBoundary (extPub)
open AspisRR.BlitzB2aW2 (ParserByBytes)
open AspisRR.Table AspisRR.TableRoot AspisRR.TablePrefix AspisRR.TableB4
open AspisRR.BlitzAll5 AspisRR.BlitzGlue AspisRR.BlitzEvent
open AspisRR.FixB AspisRR.FixD AspisRR.RealCaseR AspisRR.RealReuseKS
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.RealReuse AspisRR.RealSwap AspisRR.MergeA

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

theorem table_fresh_bound_sharedTranscript
    (rows : Fin m → Multi.Row pivot F E) (serialize : PVSim.Causal.Serializer8)
    (dom : Finset Bytes) (n kSub N : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50)
    (fallback : Fin m) (entry : Nat → Fin m) {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : RplWire → List Bytes) (Env : EnvP F (MultiTable.Seed rows)) (C : CampP F)
    {Statement Nullifier : Type} (V : PublicParser AspisRR.Public Statement Nullifier)
    (D : Decoder) (toIn : RplWire → Input) (pad : Input) (iv : State)
    (StmtOK : AspisRR.Public → Prop) (B1 B3 B4 : ℚ) :
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
    let prm := multiRowParams rows serialize
    let original := MultiRpl.lawInd (MultiTable.protocols rows) dom n rest wallet
    let olaw := MultiRpl.oracleLawInd (MultiTable.protocols rows) dom rest
    let prog := progOf RPL Env () D toIn C pad kSub
    ∀ (_hver : ∀ p, Env.verify p = verifyI D (toIn p))
      (_hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
      (_parser : ParserByBytes V) (_hCalls : CallsBelow n C)
      (_hStmtOK : HonestStatementsOK RPL.base original StmtOK)
      (_hGram : DeliveredPatchGrammarOK RPL toIn StmtOK n)
      (_hNoFail : NoPatchOnFailure RPL StmtOK n)
      (_hPred : DeliveredTranscriptPred RPL toIn StmtOK n (absLabels prm RPL rd) [])
      (_hBudget : ∀ d ∈ original.weights.map Prod.fst, ∀ H : Bytes → State,
        subEvents (entries (simJournal RPL Env () C {d with oracle := H})) ≤ kSub)
      (_hCount : ∀ d ∈ original.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
      (_hLazy : ∀ d ∈ original.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
      (_hEarlier : EarlierBelowRootPatchBoundD RPL Env () original C (tableCallS prm RPL rd Env C) B4)
      (_h1 : cmean (fun c : Coins => original.mass (fun d =>
        VPFailC RPL V RelS (extPub toIn D c) (simJournal RPL Env () C d))) ≤ B1)
      (_h3 : cmean (fun c : Coins => original.mass (fun d =>
        WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL Env () C d))) ≤ B3),
      cmean (fun c : Coins => original.mass (fun d =>
        FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL Env () C d))) ≤
      B1 + (((n * 3 : Nat) : ℚ) * ((N : ℚ) * kernelC 1408) + kappa N +
        (N : ℚ) * ((n * 10464 : Nat) : ℚ) / Fintype.card State +
        (N : ℚ) * 16842752 / Fintype.card State) + B4 + B3 := by
  intro RPL rd prm original olaw prog hver hstmt parser hCalls hStmtOK hGram hNoFail hPred
    hBudget hCount hLazy hEarlier h1 h3
  let shared := sharedTableLaw rows serialize dom n rest wallet
  let call := tableCallS prm RPL rd Env C
  let inv := fun d owner k => tableInvOf1408 prm RPL rd n d owner fallback k
  let labels := absLabels prm RPL rd
  let tgt := coinTargets (Secrets := Unit) n labels []
  let sel := fun d owner k => checkedSelectorK 1408
    (rawDecoderAtFixB RPL Env V () D toIn shared C pad kSub iv N tgt n call inv d owner k)
  have hSupp := sharedTableLaw_support_subset rows serialize dom n rest wallet
  have hStmt : HonestStatementsOK RPL.base shared StmtOK := fun d hd => hStmtOK d (hSupp d hd)
  have hBudgetS (d) (hd : d ∈ shared.weights.map Prod.fst) := hBudget d (hSupp d hd)
  have hCountS (d) (hd : d ∈ shared.weights.map Prod.fst) := hCount d (hSupp d hd)
  have hLazyS (d) (hd : d ∈ shared.weights.map Prod.fst) := hLazy d (hSupp d hd)
  have hCoin := abs_patchAnswersCoinOnly prm RPL rd n
  have hRootData := table_providerRootDataCleanS prm RPL rd Env D toIn hver shared C pad kSub n hCalls
  obtain ⟨hInv, hTarget⟩ := sharedTableLaw_rootBounds rows serialize dom n rest wallet fallback entry
    side initial simInitial cost charges exposed Env C prog N [] hCountS
  have hRoot := rootInclusion_fixD RPL Env V () D toIn shared C pad kSub iv N
    StmtOK n (m * 10464) 1408 labels [] hver hstmt parser hCalls hStmt hGram hNoFail hCoin hPred
    hBudgetS (fun d hd H => (firstReads_le_len FS.emptyTable _).trans (hCountS d hd H)) call inv hRootData hInv
  have hObs (event : List (Entry AspisRR.Public Request RplWire Bytes State Unit ⊕ Aux Bytes State) → Prop) :
      shared.mass (fun d => event (simJournal RPL Env () C d)) =
      original.mass (fun d => event (simJournal RPL Env () C d)) := by
    simp only [mass_expectation]
    exact sharedTableLaw_execution rows serialize dom n rest wallet fallback entry side initial simInitial
      cost charges exposed Env C (fun r => indicator (event r.journal))
  have hEarlierS : EarlierBelowRootPatchBoundD RPL Env () shared C call B4 :=
    (sharedTableLaw_earlierBelowRoot rows serialize dom n rest wallet fallback entry side initial simInitial
      cost charges exposed Env C).le.trans hEarlier
  have h1S : cmean (fun c : Coins => shared.mass (fun d =>
        VPFailC RPL V RelS (extPub toIn D c) (simJournal RPL Env () C d))) ≤ B1 := by
    simp_rw [hObs]
    exact h1
  have h3S : cmean (fun c : Coins => shared.mass (fun d =>
        WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL Env () C d))) ≤ B3 := by
    simp_rw [hObs]
    exact h3
  have fresh := third_wave_fresh_bound_fixB RPL Env V () D toIn shared C pad kSub iv N
    StmtOK n (m * 10464) 1408 labels [] hver hstmt parser hCalls hStmt hGram hNoFail hCoin hPred olaw
    hBudgetS call sel _ B1 B3 B4 (sharedTableLaw_oracleResample rows serialize dom n rest wallet)
    hLazyS hCountS (fun _ _ _ log addr g hg => checkedSelectorK_valid 1408 _ log addr g hg)
    hTarget hRoot hEarlierS h1S h3S
  simp_rw [hObs] at fresh
  simpa only [List.length_nil, Nat.zero_add] using fresh

#print axioms table_fresh_bound_sharedTranscript
end AspisE2E.F2Morning
