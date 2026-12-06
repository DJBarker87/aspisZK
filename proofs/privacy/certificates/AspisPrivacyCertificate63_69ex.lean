import AspisPrivacyCertificate63_69ev

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.OracleProgramOps
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33

/-- A pure return continuation appends no reads, for arbitrary carriers. -/
theorem eval_bind_done_reads69 {I A O R : Type} (H : I → A)
    (p : Program I A O) (f : O → R) :
    (eval H (bind p (fun o => .done (f o)))).1 = (eval H p).1 := by
  simp only [eval_bind,eval,List.append_nil]

#print axioms eval_bind_done_reads69
end PTOP.AspisPrivacyCertificate62
