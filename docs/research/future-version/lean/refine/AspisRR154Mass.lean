import AspisRR119AcceptedBound
import AspisRRKSDomainRootEvent

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round154
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- The complete observation on Round119's query tree, with the same lazy table. -/
def mass (T : Trace SRun (Outcome × Bool)) (E : Round56.Observation → Prop) : ℚ :=
  lazyMean (Round104.materialize T) emptyTable (fun r => if E r.2 then 1 else 0)

def reused (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (z : Round56.Observation) : Prop :=
  RootSplit.ReusedAccept (Round47.own T) (z.1,z.2.1) coins

/-- Producer targets; these are definitions, not probability laws. -/
def MissingTarget (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps_missing : ℚ) : Prop :=
  mass T (Round64.MissingLabelSHA2 D) ≤ eps_missing

def CollisionTarget (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q : Nat) (eps_collision : ℚ) : Prop :=
  mass T (Round56.Collision iv Q) ≤ eps_collision

def DuplicateTarget (T : Trace SRun (Outcome × Bool)) (eps_duplicate : ℚ) : Prop :=
  mass T Round67.DuplicateHonestLeaf ≤ eps_duplicate

def OutsideTarget (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps_outside : ℚ) : Prop :=
  mass T (Round80.Outside2 D) ≤ eps_outside

def ReuseTarget (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps_reuse : ℚ) : Prop :=
  mass T (Round56.Reuse D) ≤ eps_reuse

/-- Pure union integration; no exclusion is assumed and no charged event is bounded. -/
theorem reused_mass_composition (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat) (coins : HonestIdeal.Coins) :
    mass T (reused T coins) ≤
      mass T (Round117.acceptedResidual D iv Q T coins) +
      mass T (Round64.MissingLabelSHA2 D) + mass T (Round56.Collision iv Q) +
      mass T Round67.DuplicateHonestLeaf + mass T (Round80.Outside2 D) +
      mass T (Round56.Reuse D) := by
  unfold mass
  rw [← lazyMean_add, ← lazyMean_add, ← lazyMean_add, ← lazyMean_add, ← lazyMean_add]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round104.materialize_eval]
  by_cases a : reused T coins (run H T) <;>
    by_cases m : Round64.MissingLabelSHA2 D (run H T) <;>
    by_cases c : Round56.Collision iv Q (run H T) <;>
    by_cases d : Round67.DuplicateHonestLeaf (run H T) <;>
    by_cases o : Round80.Outside2 D (run H T) <;>
    by_cases r : Round56.Reuse D (run H T) <;>
    simp_all [Round117.acceptedResidual,reused] <;> norm_num

/-- Instrumentation erasure preserves every full-log score, not just acceptance. -/
theorem materialized_score (T : Trace SRun (Outcome × Bool)) (score : Run → ℚ) :
    lazyMean (Round104.materialize T) emptyTable (fun r => score (r.2.1,r.2.2.1)) =
      lazyMean (erase T) emptyTable score := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  rw [Round104.materialize_eval,← run_projection H T]

/-- ReusedAccept does not depend on extractor coins. -/
theorem reused_coinScore (produced : Run → List State) (r : Run)
    (coins : HonestIdeal.Coins) :
    HonestIdeal.coinScore (RootSplit.ReusedAccept produced) r =
      if RootSplit.ReusedAccept produced r coins then (1:ℚ) else 0 := by
  unfold HonestIdeal.coinScore HonestIdeal.indicator RootSplit.ReusedAccept
  exact AspisV8R19.OracleResampling.mean_const _

/-- Exact bridge to the corrected KSDomain endpoint on the consumer experiment. -/
theorem endpoint_reused_mass (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins) :
    lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.ReusedAccept (Round47.own T))) =
      mass T (reused T coins) := by
  rw [← materialized_score T]
  unfold mass reused
  apply lazyMean_congr
  intro r
  exact reused_coinScore _ _ coins

#print axioms reused_mass_composition
#print axioms materialized_score
#print axioms reused_coinScore
#print axioms endpoint_reused_mass
end AspisRR.Round154
end
