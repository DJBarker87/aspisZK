import AspisPrivacyCertificate63_69hg
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- The designated answer predecessor of an original prelude point.
This is a pure function on the existing constructors, not a new row. -/
def preludeAnswerSource69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} :
    PreludePoint36s H s store → Option (PreludePoint36s H s store)
  | .maskBlock e _ _ => some (.maskSeed e)
  | .dSeed e => some (.sourceSeed e.source)
  | .dBlock e _ _ => some (.dSeed e)
  | _ => none

/-- Every coin-free prelude window is the answer of its exact predecessor
constructor at the same attempt. ADDED window membership and coin-free
kind are local facts on the original point; no cross-run equality. -/
theorem prelude_window_predecessor69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (guard_added : sourcePublicCheck s.publicInput = true)
    (p : PreludePoint36s H s store) (w : State)
    (window_added : w ∈ windows56 s.publicInput.pubBytes.length (preludePointFrame36s p).address)
    (free_added : siteCoin69 (preludePointSite36s p).2 = none) :
    ∃ q : PreludePoint36s H s store, preludeAnswerSource69 p = some q ∧
      (preludePointSite36s q).1 = (preludePointSite36s p).1 ∧
      w = H (preludePointFrame36s q).address := by
  rw [windows56_frame s.publicInput guard_added _ (prelude_point_operands36s H s store p)] at window_added
  cases p with
  | statement k => cases window_added
  | precommit k target reached sec secrets => cases free_added
  | maskSeed e => cases free_added
  | sourceSeed e => cases free_added
  | poolBinding e => cases free_added
  | salt e tree i bound => cases free_added
  | maskBlock e i bound =>
    exact ⟨.maskSeed e,rfl,rfl,List.mem_singleton.mp window_added⟩
  | dSeed e =>
    exact ⟨.sourceSeed e.source,rfl,rfl,List.mem_singleton.mp window_added⟩
  | dBlock e i bound =>
    exact ⟨.dSeed e,rfl,rfl,List.mem_singleton.mp window_added⟩
#print axioms prelude_window_predecessor69
end PTOP.AspisPrivacyCertificate62
