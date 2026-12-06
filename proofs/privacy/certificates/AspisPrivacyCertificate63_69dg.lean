import AspisPrivacyCertificate63_69df

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Only the candidate, state and count are compared, retaining every
sampler branch and ignoring seed-dependent byte addresses. -/
def nextView69 (z : Nat × Cursor × Trace) := (z.1,z.2.1,z.2.2.length)
def sampleView69 (z : Sample) := (z.value,z.cursor,z.trace.length)
def streamView69 (z : StreamResult) := (z.value,z.cursor,z.trace.length)

/-- The original nextCode programs are structurally paired for arbitrary
seeds. No answer equality, safety, cache or successful sampling premise. -/
theorem next_program_pair69 (source source' : Bool) (seed seed' : State) (s : Cursor) :
    ProgramPair69 (fun l r => nextView69 l = nextView69 r)
      (nextCode source seed s) (nextCode source' seed' s) := by
  unfold nextCode
  split
  · apply ProgramPair69.ask
    intro value
    exact .done _ _ rfl
  · exact .done _ _ rfl

#print axioms next_program_pair69
end PTOP.AspisPrivacyCertificate62
