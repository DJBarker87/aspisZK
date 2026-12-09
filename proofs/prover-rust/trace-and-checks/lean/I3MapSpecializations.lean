import I3StdMapPointwise
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

/- All `map_pointwise_*` theorems removed: `core.array.Array.map` is gone from `ProverAspis`. -/
end I3
