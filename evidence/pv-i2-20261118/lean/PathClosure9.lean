import PathEquality9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace

/-- All actual registry path members attach to the one indexed 72-link theorem. -/
theorem path_family_paired9 (range : StdRangeInclusiveContains) (reserve : StdVecReserveContents)
    (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hcan : I1.CanonicalCompilation c) (storage : CompilationStorage c) : FamilyPaired .path c := by
  intro registry hr link hl hk weight hw hnz
  obtain ⟨legacy,side,level,id,hb,hlink⟩ := registry_path_inventory9 reserve platform registry hr link hl hk
  exact path_link_equal9 range platform c hcan storage side level hb legacy id link hlink

/-- The ORIGINAL PathClosure, under the two explicitly named DRAFT std rows.
Canonicality and storage come from the same successful compiler entry. -/
theorem pathClosure9 (range : StdRangeInclusiveContains) (reserve : StdVecReserveContents) : PathClosure := by
  intro platform
  constructor
  · intro p w ctx s c h
    exact path_family_paired9 range reserve platform c
      ((I1.i1_target platform).1 p w ctx s c h) (transfer_storage p w ctx s c h)
  · intro p w ctx s c h
    exact path_family_paired9 range reserve platform c
      ((I1.i1_target platform).2 p w ctx s c h) (withdrawal_storage p w ctx s c h)

#print pathClosure9
#print axioms path_family_paired9
#print axioms pathClosure9
end I2
