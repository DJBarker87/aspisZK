import GuardModelCorrectedSource
import GuardModelWideCoordinates

/-! Finiteness instances from finite carriers, without enumerating their values.
These support the concrete rank consumer's type elaboration. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54

instance modelQmFinite : Module.Finite M31 QM31 := Module.Finite.of_finite
instance modelWideFinite : Module.Finite M31 WideE := Module.Finite.of_finite
instance modelAFinite : Module.Finite M31 (PTOP.ConcreteSources.A qmBase 10) :=
  Module.Finite.of_finite

#print axioms modelAFinite
end PTOP.GuardModel
