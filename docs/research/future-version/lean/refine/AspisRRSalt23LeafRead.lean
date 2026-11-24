import AspisRRSalt23Inventory

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt23
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4

/-- An invocation with no private provenance events cannot supply a LeafRead. -/
theorem no_leaf_read_of_empty_events (z : Round56.Observation) (v : Invocation SRun)
    (event : Nat) (tree : Tree) (leaf : Leaf)
    (empty : v.call.privateRun.events = []) : ¬ Round56.LeafRead z v event tree leaf := by
  intro h
  obtain ⟨fallback, pole, commit, origin, atEvent, _⟩ := h
  simp [SRun.eventAt, empty] at atEvent

#print axioms no_leaf_read_of_empty_events
end AspisRR.RoundSalt23
end
