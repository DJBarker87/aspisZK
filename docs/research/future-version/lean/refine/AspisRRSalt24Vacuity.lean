import AspisRRSalt23LeafRead
import AspisRRSalt20Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt24
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4

/-- Empty events in each invocation rule out both missing-label arms. -/
theorem missing_absent (dec : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (empty : ∀ v ∈ z.2.2.2, v.call.privateRun.events = []) :
    ¬ Round64.MissingLabelSHA2 dec z := by
  rintro (⟨p, q, kind, k, v, id, tree, cand, inst, event, leaf, read, rest⟩ |
    ⟨p, q, kind, k, v, id, tree, cand, inst, actual, ok, pos, event, leaf, bound, read, rest⟩)
  · exact RoundSalt23.no_leaf_read_of_empty_events z v event tree leaf
      (empty v (List.mem_of_getElem? cand.2.2.2.1)) read
  · exact RoundSalt23.no_leaf_read_of_empty_events z v event tree leaf
      (empty v (List.mem_of_getElem? cand.2.2.2.1)) read

/-- The terminal arm is absent under the same provenance condition. -/
theorem terminal_absent (dec : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (empty : ∀ v ∈ z.2.2.2, v.call.privateRun.events = []) :
    ¬ Round164.TerminalArm dec z := by
  intro h
  exact missing_absent dec z empty (Or.inr h)

#print axioms missing_absent
#print axioms terminal_absent
end AspisRR.RoundSalt24
end
