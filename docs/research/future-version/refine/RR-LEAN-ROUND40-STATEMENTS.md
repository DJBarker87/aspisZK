# Round 40 full statements and proofs

For the instrumented model run only.

```lean
import Instrumented
import AspisRR38ObserverComparison

/- Fixed observer for the instrumented model run. Run/Event conformance to
Rust, the causal provider and path contracts remain open. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round40
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace AspisRR.KSSelectedScan
open AspisRR.FinalTranscriptClassifier
open AspisRR.Round37
open AspisR1 OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- The game's observer parameter is fixed to the privacy lead's draw log. -/
def own (T : Trace PVSim.Round23.Run (Outcome × Bool)) : AspisRR.Run → List State :=
  Round37.produced T PVSim.Round23.drawn

/-- Pointwise on the whole model domain, without a parsing assumption. -/
theorem observer_gap_empty (T : Trace PVSim.Round23.Run (Outcome × Bool))
    (r : AspisRR.Run) :
    ¬ Round38.ObserverGap (Round37.produced T PVSim.Round23.drawn) (own T) r := by
  exact fun gap => gap.2 gap.1

/-- Bottom does not erase a refused attempt's private draws or receipts. -/
theorem result_independent (x : Public) (h : AspisRR.History)
    (run : PVSim.Round23.Run) (result : Reply) :
    PVSim.Round23.drawData x h { run with result := result } =
      PVSim.Round23.drawData x h run := rfl

/-- Retrying concatenates every reached prefix, including refused attempts. -/
theorem attempts_append (before after : List PVSim.Round23.Event) :
    PVSim.Round23.attempts (before ++ after) =
      PVSim.Round23.attempts before ++ PVSim.Round23.attempts after := by
  exact List.filterMap_append

/-- Refusal does not filter the save-time private values before a retry. -/
theorem privateValues_append (before after : List PVSim.Round23.Event) :
    PVSim.Round23.privateValues (before ++ after) =
      PVSim.Round23.privateValues before ++ PVSim.Round23.privateValues after := by
  exact List.flatMap_append

theorem fixed_simulator_mass (iv : State) (Q n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law PVSim.Round23.Run)
    (code : Fin n → Public → History → Program Bytes State (JointCall PVSim.Round23.Run))
    (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed (PVSim.Round23.simulator runs) n code)
    (source : SourcePathsFixed (PVSim.Round23.simulator runs) PVSim.Round23.drawn PVSim.Round23.path)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (whole : Round35.SnapshotWhole PVSim.Round23.Run) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H : Bytes → State, ∀ v ∈ (run H T).2.2.2,
      DecoderPathsFixed H (run H T).1 v.history v.call (PVSim.Round23.path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (run H T).2.1.1.forgery
          (whole (snapshot H T)) v.history v.after)) →
    lazyMean (observe T) emptyTable (fun r => HonestIdeal.coinScore
      (fun rr coins => RootSplit.FreshKS (own T) rr coins ∧
        FinalOriginHit .simulator (fun _ => whole r.2) r.2) (r.2.log,r.2.output)) ≤
      BinCombinedMerkleCollision.kappa Q := by
  exact Round37.freshKS_simulator_mass iv Q n c sample (PVSim.Round23.simulator runs) code provider law
    PVSim.Round23.drawn PVSim.Round23.path source nc pc adv D d whole

#print axioms observer_gap_empty
#check @observer_gap_empty
#print axioms result_independent
#check @result_independent
#print axioms attempts_append
#check @attempts_append
#print axioms privateValues_append
#check @privateValues_append
#print axioms fixed_simulator_mass
#check @fixed_simulator_mass
end AspisRR.Round40
end
```
