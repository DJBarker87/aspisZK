import AspisRR187Windows

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount SourceHeights ReadOfKind)

/-- The END campaign's probe address is a 514-byte Merkle leaf address. -/
theorem probe_length : Round157.probe.length = 514 := by
  unfold probe indexedAddress indexedLeaf
  change ([16,_] ++ _ ++ bytes _).length = 514
  have pl : (Round89.uniformLeaf (base 0) 0 (base 0).label (base 0).root).payload.length = 480 := by
    simp only [Round89.uniformLeaf, List.length_replicate]
  simp only [List.length_append, List.length_cons, List.length_nil, pl, bytes_length]

#print axioms probe_length
end AspisRR.Round157
end
