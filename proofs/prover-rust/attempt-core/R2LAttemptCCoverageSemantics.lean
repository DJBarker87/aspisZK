import R2LAttemptCCoverageMG

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

def coverageMGStart (raw : SemanticCells) (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row : Usize) : Result SemanticCells := do
  let exponent ← if lane = 27#usize then ok 26#usize else
    Array.index_usize (Array.make 10#usize [1#usize,3#usize,5#usize,7#usize,9#usize,
      11#usize,15#usize,17#usize,19#usize,21#usize]) (Usize.wrapping_sub lane 16#usize)
  let tower ← if lane = 27#usize then ok aspis_core.field.QM31.ONE else do
    let beta ← Usize.wrapping_sub lane 16#usize % 4#usize
    aspis_core.state_only_hiding.state_only_mask_tower_basis beta
  let initial ← prover.guard3.coverage_initial lane row exponent
  let value ← aspis_core.field.QM31.mul initial tower
  coverageMGModel alpha lane row exponent tower 10 (raw.set 0#usize value)
    aspis_core.field.QM31.ONE 0#usize 10#u32

def coverageSemanticsModel (raw : SemanticCells) (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row : Usize) : Result SemanticCells :=
  if lane = 28#usize then
    indexedModel 56 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
      (coverageDAction row) 56 raw 0#usize
  else coverageMGStart raw alpha lane row

/-- Exact D versus M/G dispatch, including arbitrary invalid lane inputs. -/
theorem guard3_coverage_semantics_spec (platform : I1.PlatformWord64)
    (raw : SemanticCells) (alpha : Array aspis_core.field.QM31 10#usize) (lane row : Usize) :
    prover.guard3.coverage_semantics raw alpha lane row = coverageSemanticsModel raw alpha lane row := by
  unfold prover.guard3.coverage_semantics coverageSemanticsModel
  rw [guard3_coverage_d_spec platform, guard3_coverage_mg_spec platform]
  rfl

#print axioms guard3_coverage_semantics_spec
end PTOP.R2L.C
end
