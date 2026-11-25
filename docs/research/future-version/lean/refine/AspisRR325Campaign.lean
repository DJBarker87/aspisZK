import AspisRR325Replay
import AspisRR321Seeds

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
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322 AspisRR.Round324
attribute [local instance] Classical.propDecidable

/-- Accepted failure of executable replay recovery, on the selected prefix. -/
def recordedFails (node : NodeAddress) (r : RunView) (coins : HonestIdeal.Coins) : Prop :=
  r.2.2 = true ∧ RoundKS83.extractWords r.2.1.statement
    (recordedWords node (view r)) coins = none

/-- Each submission is observed at its own verifier boundary and prior-call cut. -/
def terminalFailureK (node : NodeAddress) (bs : List KBlk) (coins : HonestIdeal.Coins) : Prop :=
  ∃ e ∈ entries [] bs,
    e.2.2.1.statement ∉ e.1.map Invocation.publicInput ∧ recordedFails node e.2 coins

/-- The observable is integrated under the erased actual interleaved execution. -/
def terminalKMass (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) : ℚ :=
  lazyMean (erase (genNK node tape C D d)) emptyTable (fun r =>
    mean (fun coins : HonestIdeal.Coins => if terminalFailureK node
      (blocks node tape C D d (OracleProgramReplay.oracleOf r.1)) coins then 1 else 0))

/-- The natural outcome at an indexed terminal boundary gives exactly WinRR. -/
theorem terminal_entry_event (node : NodeAddress) (ctx : List (Invocation SRun))
    (r : RunView) (coins : HonestIdeal.Coins) :
    (r.2.1.statement ∉ ctx.map Invocation.publicInput ∧ recordedFails node r coins) ↔
      WinRR node (r.1,(⟨r.2.1,ctx.map Invocation.publicInput,ctx.map Invocation.publicInput,
        0,ctx.length⟩,r.2.2)) coins := by
  unfold WinRR recordedFails extract NewStatement extractorView
  tauto

/-- This instance concerns the original extractor, without any comparison between formats. -/
theorem terminal_entry_old (ctx : List (Invocation SRun)) (r : RunView)
    (coins : HonestIdeal.Coins) :
    (r.2.1.statement ∉ ctx.map Invocation.publicInput ∧ recordedFails Fixed.nodeAddress r coins) ↔
      AspisRR.WinRR (r.1,(⟨r.2.1,ctx.map Invocation.publicInput,ctx.map Invocation.publicInput,
        0,ctx.length⟩,r.2.2)) coins := by
  rw [terminal_entry_event,WinRR_old]

/-- A member of the actual campaign is its actual single-prefix prover run. -/
theorem campaign_recordedFails (node : NodeAddress)
    (verifyNode : BinMerkle32Path.Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (A : RoundKS2.Adv) (k : Nat) (H : Bytes → State) (r : RunView)
    (hr : r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision verifyNode) A k [] [])).2)
    (coins : HonestIdeal.Coins) :
    recordedFails node r coins ↔ nodeFailsAt node D r coins := by
  obtain ⟨i,hi,hri⟩ := List.mem_iff_getElem.mp hr
  have hik : i < k := by simpa only [RoundKS2.camp_length] using hi
  have hget : (eval H (RoundKS2.camp D (RoundKS14.decision verifyNode) A k [] [])).2[i]? =
      some r := by rw [List.getElem?_eq_getElem hi,hri]
  rw [RoundKS2.camp_get D (RoundKS14.decision verifyNode) A H k [] [] i hik] at hget
  simp only [List.nil_append,Option.some.injEq] at hget
  rw [← hget]
  by_cases ha : (eval H (AspisR33.HitMass.original D (RoundKS14.decision verifyNode)
      (RoundKS2.pre D (RoundKS14.decision verifyNode) A i [] []))).2.2 = true
  · have hw := recordedWords_accepted node verifyNode D
      (RoundKS2.pre D (RoundKS14.decision verifyNode) A i [] []) H ha
    simp only [recordedFails,nodeFailsAt,view,hw]
  · simp only [recordedFails,nodeFailsAt,view,ha,false_and]

/-- Terminal failures reach the campaign union, including failures with reused roots. -/
theorem terminalFailureK_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (coins : HonestIdeal.Coins)
    (fail : terminalFailureK node
      (blocks node tape C D (RoundKS14.decision (childrenNode node)) H) coins) :
    ∃ r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision (childrenNode node))
      (prodNK node tape C D (RoundKS14.decision (childrenNode node)) fallback) k [] [])).2,
      nodeFailsAt node D r coins := by
  obtain ⟨e,he,_,hf⟩ := fail
  have hr : e.2 ∈ (eval H (RoundKS2.camp D (RoundKS14.decision (childrenNode node))
      (prodNK node tape C D (RoundKS14.decision (childrenNode node)) fallback) k [] [])).2 := by
    rw [campaign_entries]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  exact ⟨e.2,hr,(campaign_recordedFails node (childrenNode node) D _ k H e.2 hr coins).mp hf⟩

/-- Integration retains the actual execution law, rather than substituting a campaign law. -/
theorem item29_terminal_campaign_mass {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    terminalKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) ≤
      RoundKSC2.nodeCampaignWin D (prodNK item29Node tape C D
        (RoundKS14.decision RoundKS14.separatedNode) fallback) k := by
  unfold terminalKMass RoundKSC2.nodeCampaignWin RoundKSC2.nodeCampMass
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [blocks_replay]
  apply mean_mono
  intro coins
  have inclusion := terminalFailureK_campaign item29Node tape C D fallback H coins
  change terminalFailureK item29Node
    (blocks item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) H) coins →
    ∃ r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision RoundKS14.separatedNode)
      (prodNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2,
      RoundKSC2.nodeFails D r coins at inclusion
  unfold AspisV8R19.CausalFirstHitUnionBound.indicator
  split <;> split <;> simp_all

/-- The seed average is over the actual terminal observable. -/
theorem terminal_seed_averaged {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H) :
    mean (fun t : Fin n → State => terminalKMass item29Node (Round196.extTape t) C D
      (RoundKS14.decision RoundKS14.separatedNode)) ≤ campaignBound Q_H k n + Round321.seedCollision n := by
  have hm := mean_mono (fun t : Fin n → State =>
    item29_terminal_campaign_mass (Round196.extTape t) C D fallback)
  exact hm.trans (Round321.campaign_bound_seed_averaged C D fallback Q_H budget)

#print axioms terminal_entry_event
#print axioms terminal_entry_old
#print axioms campaign_recordedFails
#print axioms terminalFailureK_campaign
#print axioms item29_terminal_campaign_mass
#print axioms terminal_seed_averaged
end AspisRR.Round325
end
