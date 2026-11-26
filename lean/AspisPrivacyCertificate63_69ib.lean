import AspisPrivacyCertificate63_69hj
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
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
/-- The exact singleton window of an original prelude answer edge.
All byte-layout operands are supplied by the original constructors. -/
theorem prelude_predecessor_window69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (p q : PreludePoint36s H s store) (source_added : preludeAnswerSource69 p = some q) :
    windows56 s.publicInput.pubBytes.length (preludePointFrame36s p).address =
      [H (preludePointFrame36s q).address] := by
  rw [PTOP.AspisPrivacyCertificate56gP.windows56_frame s.publicInput guard_added _
    (prelude_point_operands36s H s store p)]
  cases p with
  | maskBlock entry index bound =>
    have same_added : PreludePoint36s.maskSeed entry = q := Option.some.inj source_added
    subst q
    rfl
  | dSeed entry =>
    have same_added : PreludePoint36s.sourceSeed entry.source = q := Option.some.inj source_added
    subst q
    rfl
  | dBlock entry index bound =>
    have same_added : PreludePoint36s.dSeed entry = q := Option.some.inj source_added
    subst q
    rfl
  | _ => cases source_added

/-- Every predecessor in the original prelude graph is nonbinding. -/
theorem prelude_source_site_nonbinding69 (site source : Site33)
    (source_added : preludeSourceSite69 site = some source) : source ≠ .poolBinding := by
  cases site <;> simp only [preludeSourceSite69,Option.some.injEq,reduceCtorEq] at source_added
  all_goals subst source; exact Site33.noConfusion
#print axioms prelude_predecessor_window69
#print axioms prelude_source_site_nonbinding69
end PTOP.AspisPrivacyCertificate62
