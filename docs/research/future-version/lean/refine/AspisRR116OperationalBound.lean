import AspisRR116ProductBound

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round116
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Instantiate the per-index bound on the existing operational experiment.
The per-call envelope is derived from SourceOpeningBudget. The scalar K
specialization retains its explicit selected-owner k ≤ K precondition;
no count, final-slot test, or conditional independence is assumed. -/
theorem operational_per_index_product {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q K j : Nat) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H f s, (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) ≤
      lazyMean (Round105.prefixProgram j T [] []) emptyTable
        (fun r => if ∃ f, r.2 = some f ∧ Gate f then (1 : ℚ) else 0) * Round44.coverage K := by
  intro T ownerBound
  exact per_index_product iv Q K T j
    (fun H => Round71.operational_budgets H sample code sourceBudget nc pc adv D) ownerBound

/-- Exact inventory-weighted form needs no uniform selected-owner bound.
It applies to every trace, hence to the same operational experiment. -/
theorem per_index_inventory_bound (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (j : Nat) :
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) ≤
      lazyMean (weightAt j T [] []) emptyTable (fun r => r.2) := by
  rw [observed_event_mass]
  exact empty_indexed_scanner_bound iv Q T j

#print axioms operational_per_index_product
#print axioms per_index_inventory_bound
end AspisRR.Round116
end
