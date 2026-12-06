import AspisPrivacyCertificate63_69hi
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
/-- Every original prelude answer predecessor is nonstatement. The added
source equality names a constructor edge, with no execution assumption. -/
theorem prelude_predecessor_nonstatement69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p q : PreludePoint36s H s store) (source_added : preludeAnswerSource69 p = some q) :
    (preludePointSite36s q).2 ≠ .statement := by
  cases p with
  | maskBlock entry index bound =>
    have same_added : PreludePoint36s.maskSeed entry = q := Option.some.inj source_added
    subst q
    exact Site33.noConfusion
  | dSeed entry =>
    have same_added : PreludePoint36s.sourceSeed entry.source = q := Option.some.inj source_added
    subst q
    exact Site33.noConfusion
  | dBlock entry index bound =>
    have same_added : PreludePoint36s.dSeed entry = q := Option.some.inj source_added
    subst q
    exact Site33.noConfusion
  | _ => cases source_added
#print axioms prelude_predecessor_nonstatement69
end PTOP.AspisPrivacyCertificate62
