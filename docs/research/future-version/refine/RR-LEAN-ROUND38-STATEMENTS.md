# Round 38 full statements and proofs

All five results are model/event theorems. The exact hypotheses and limits are in the Round 38 append to RR-LEAN-ROUND21.md. Compiler-expanded checks and axioms are in RR-LEAN-ROUND38-COMPILES.json.

```lean
import AspisRR37SimulatorAssociation
import AspisRR35FallbackRegion

/-! Exact observer-comparison obstruction. These are event identities, not
an assertion that the RR game's source observer is the all-drawn observer.
The conservative bound remains valid for every original observer. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round38
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRR.VisitTrace
open AspisR1 OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Roots counted by the analysis observer but absent from the game's chosen
observer. This is an event, with no assumed smallness or source contract. -/
def ObserverGap (analysis own : Run → List State) (r : Run) : Prop :=
  RootSplit.Reused analysis r ∧ ¬ RootSplit.Reused own r

/-- Exact same run and extractor coins. A sharper estimate for analysis
leaves this precise residual when used for the game's original observer. -/
theorem fresh_observer_split (analysis own : Run → List State)
    (r : Run) (coins : HonestIdeal.Coins) :
    RootSplit.FreshKS own r coins ↔
      (RootSplit.FreshKS analysis r coins ∧ ¬ RootSplit.Reused own r) ∨
      (HonestIdeal.KSFailure r coins ∧ ObserverGap analysis own r) := by
  unfold RootSplit.FreshKS ObserverGap
  by_cases reused : RootSplit.Reused analysis r <;> simp [reused]

/-- The direction needed to transfer an upper bound is analysis roots INTO
own roots. Published-only roots being included in all draws is the reverse. -/
theorem fresh_transport_of_root_inclusion (analysis own : Run → List State)
    (r : Run) (coins : HonestIdeal.Coins)
    (included : ∀ root ∈ analysis r, root ∈ own r)
    (fresh : RootSplit.FreshKS own r coins) :
    RootSplit.FreshKS analysis r coins := by
  refine ⟨fresh.1, ?_⟩
  rintro ⟨p, parsed, k, small, member⟩
  exact fresh.2 ⟨p, parsed, k, small, included _ member⟩

/-- No loss is suppressed: comparison without inclusion costs the joint
KS-failure/observer-gap mass, retaining the original extractor coins. -/
theorem fresh_observer_mass (P : Program Bytes State (Outcome × Bool))
    (analysis own : Run → List State) :
    lazyMean P emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS own)) ≤
      lazyMean P emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS analysis)) +
      lazyMean P emptyTable (HonestIdeal.coinScore
        (fun r coins => HonestIdeal.KSFailure r coins ∧ ObserverGap analysis own r)) := by
  apply HonestIdeal.lazy_le_add
  intro r
  unfold HonestIdeal.coinScore
  rw [← mean_add]
  apply mean_mono
  intro coins
  have split := fresh_observer_split analysis own r coins
  unfold HonestIdeal.indicator
  by_cases ownFresh : RootSplit.FreshKS own r coins
  · rcases split.mp ownFresh with h | h
    · rw [if_pos ownFresh, if_pos h.1]
      split <;> norm_num
    · rw [if_pos ownFresh, if_pos h]
      split <;> norm_num
  · rw [if_neg ownFresh]
    split <;> split <;> norm_num

/-- Erasure equality alone cannot fix this observer: adding an analysis-only
visit changes its root list to that call's draws while leaving the exact
ordinary program unchanged. Not a counterexample to a source instrumenter. -/
theorem visit_observer_values {Tape : Type} (drawn : Repaired.DrawsObserver Tape)
    (x : Public) (h : AspisRR.History) (call : Repaired.JointCall Tape)
    (out : Outcome × Bool) (H : Bytes → State) :
    let bare : Trace Tape (Outcome × Bool) := .done out
    let visited : Trace Tape (Outcome × Bool) := .visit x h call bare
    erase visited = erase bare ∧
      Round37.produced bare drawn (eval H (erase bare)) = [] ∧
      Round37.produced visited drawn (eval H (erase visited)) = (drawn x h call).roots := by
  intro bare visited
  refine ⟨rfl, ?_, ?_⟩
  · rw [Round37.produced_at]; rfl
  · rw [Round37.produced_at]
    simp only [visited, bare, run, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Route (c), for the game's ORIGINAL observer, without any root-observer
comparison. All prior queries still count in B; only one row charge occurs. -/
theorem own_observer_fallback (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (own : Run → List State) (B : Nat)
    (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B) :
    lazyMean (AspisRR.experiment D AspisR33.dV_aspisR33 P) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS own)) ≤
      BinCombinedMerkleCollision.kappa (B+1111) +
        ((B:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 :=
  Round34.freshKS_total_bound D P own B budget

#print axioms fresh_observer_split
#print axioms fresh_transport_of_root_inclusion
#print axioms fresh_observer_mass
#print axioms visit_observer_values
#print axioms own_observer_fallback
#check @fresh_observer_split
#check @fresh_transport_of_root_inclusion
#check @fresh_observer_mass
#check @visit_observer_values
#check @own_observer_fallback
end AspisRR.Round38
end
```
