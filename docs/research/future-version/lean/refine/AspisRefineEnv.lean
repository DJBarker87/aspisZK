import AspisX1.Funs
import AspisX2.Funs
import AspisR33FailureBoundModel
import AspisR33Correspondence
import AspisV8R15.ExactTowerBase
import WideTower

/-! P0-ENV joint-import reproducer. This currently fails while importing the
pinned emissions: both TypesExternal modules declare global external names.
See refine/P0-ENV.md. No environment compatibility or refinement is established. -/
#check AspisX1.aspis_core.field.M31.mul
#check AspisX1.aspis_core.field.wide_exact.WideExact
#check AspisX2.aspis_core.field.M31.mul
#check AspisV8R15.ExactTowerBase.QM31Exact
#check AspisWideTower.WideExact
#check AspisR33.FailureBoundModel.failure_bound40P_model
#check AspisR33.FailureBoundModel.failure_le_per_query_model
#check AspisR33.Correspondence.run_effective
