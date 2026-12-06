import AspisRRKSDomainEvent
import AspisRRRootSplit

/-! Corrected event interface: the fresh-root KS arm and the S-root reuse arm.
The produced-root observer remains data requiring source provenance. Replay
exclusion below is an event lemma, not an extractor-failure construction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.RootSplit
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract

/-- Corrected RR split. Fresh roots restrict the KS arm; any reused root
moves the run into the separate reuse arm. Neither arm is assumed small. -/
theorem rr_failure_root_split (produced : Run → List State)
    (r : Run) (coins : HonestIdeal.Coins) (win : WinRR r coins) :
    FreshKS produced r coins ∨ ReusedAccept produced r coins := by
  by_cases reused : Reused produced r
  · exact Or.inr ⟨win.1, win.2.1, reused⟩
  · exact Or.inl ⟨⟨win.1, win.2.2⟩, reused⟩

/-- Integration of the corrected split over the SAME private coins. -/
theorem rr_failure_root_coin_mass (produced : Run → List State) (r : Run) :
    mean (fun coins : HonestIdeal.Coins => indicator (WinRR r coins)) ≤
      HonestIdeal.coinScore (FreshKS produced) r +
        HonestIdeal.coinScore (ReusedAccept produced) r := by
  unfold HonestIdeal.coinScore HonestIdeal.indicator
  rw [← HonestIdeal.mean_add]
  apply mean_mono
  intro coins
  have split := rr_failure_root_split produced r coins
  by_cases win : WinRR r coins <;>
    by_cases fresh : FreshKS produced r coins <;>
    by_cases reused : ReusedAccept produced r coins <;>
    simp_all [indicator]

/-- The actual ideal masses to bound after the correction. No uniform-oracle
KS bound for a programmed distribution is presumed by this split. -/
theorem rr_failure_root_mass (produced : Run → List State)
    (P : Program Bytes State (Outcome × Bool)) :
    weakMass P ≤
      lazyMean P emptyTable (HonestIdeal.coinScore (FreshKS produced)) +
        lazyMean P emptyTable (HonestIdeal.coinScore (ReusedAccept produced)) := by
  unfold weakMass
  exact HonestIdeal.lazy_le_add P emptyTable _ _ _ (rr_failure_root_coin_mass produced)

/-- A syntactic replay of an observed response, keeping the entire supplied
log. No claim about acceptance, sampling law or extraction is encoded here. -/
def replayRun (log : List (Bytes × State)) (reply : Input) (accepted : Bool) : Run :=
  (log, (⟨reply, [reply.statement], [], 0, 1⟩, accepted))

/-- Unchanged replay of a queried statement never satisfies RR freshness. -/
theorem replay_not_new (log : List (Bytes × State)) (reply : Input) (accepted : Bool) :
    ¬ NewStatement (replayRun log reply accepted) := by
  simp [NewStatement, replayRun]

/-- Exact root-replay check on the parsed domain. The observer contains a
root of the SAME parsed proof; identifying this data with S is still open. -/
theorem replay_root_reused (log : List (Bytes × State)) (reply : Input)
    (accepted : Bool) (p : OraclePortCompactDraft.Parsed)
    (parsed : AspisOneTx.parseSummed reply.stored = some p) :
    Reused (fun _ => [OraclePortBatchDraft.committedRoot p 0])
      (replayRun log reply accepted) := by
  refine ⟨p, parsed, 0, by omega, ?_⟩
  exact List.mem_singleton.mpr rfl

/-- Replay belongs to no fresh-root KS arm regardless of extractor behavior. -/
theorem replay_not_freshKS (log : List (Bytes × State)) (reply : Input)
    (accepted : Bool) (p : OraclePortCompactDraft.Parsed)
    (parsed : AspisOneTx.parseSummed reply.stored = some p) (coins : HonestIdeal.Coins) :
    ¬ FreshKS (fun _ => [OraclePortBatchDraft.committedRoot p 0])
      (replayRun log reply accepted) coins := by
  intro fresh
  exact fresh.2 (replay_root_reused log reply accepted p parsed)

#check @rr_failure_root_split
#print axioms rr_failure_root_split
#check @rr_failure_root_coin_mass
#print axioms rr_failure_root_coin_mass
#check @rr_failure_root_mass
#print axioms rr_failure_root_mass
#check @replay_not_new
#print axioms replay_not_new
#check @replay_root_reused
#print axioms replay_root_reused
#check @replay_not_freshKS
#print axioms replay_not_freshKS
end AspisRR.KSDomain
end
