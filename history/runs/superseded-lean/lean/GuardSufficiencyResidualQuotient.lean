import GuardSufficiencyResidualReduction

/-! Extract the four-dimensional quotient from the SAME compensated source
vectors whose early entries are tested by G4d. No concrete quotient entries,
physical-kernel identity or source embedding is claimed for native arrays. -/
noncomputable section
namespace PTOP.GuardSufficiencyResidualQuotient
open PTOP.EndLink PTOP.GuardSufficiencySearch
open PTOP.GuardSufficiencyResidualReduction Module
variable {f K E Z Y : Type*} [Field f] [Field K] [Field E]
  [AddCommGroup Z] [Module f Z] [FiniteDimensional f Z]
  [AddCommGroup Y] [Module f Y] [FiniteDimensional f Y]
attribute [local instance] Classical.propDecidable Classical.decEq

def compensatedSpan (directions : Fin 1080 → Z) : Submodule f Z :=
  Submodule.span f (Set.range directions)

/-- Pure span transport before the concrete dimension arithmetic. -/
theorem span_image (Ed : Z →ₗ[f] (Fin 1084 → f))
    (directions : Fin 1080 → Z) (columns : Fin 1080 → Fin 1084 → f)
    (AddedResidualEntries : ∀ i, Ed (directions i) = columns i) :
    (compensatedSpan directions).map Ed = Submodule.span f (Set.range columns) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change Ed (directions i) ∈ Submodule.span f (Set.range columns)
    rw [AddedResidualEntries i]
    exact Submodule.subset_span ⟨i,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨directions i, Submodule.subset_span ⟨i,rfl⟩, AddedResidualEntries i⟩

/-- G4d supplies dimension1080 in the physical kernel, under exact zero and
entry identities, rather than an ADDED lower-rank premise. -/
theorem guard4_compensated_rank1080 (g : GuardMatrices f K E)
    (Ed : Z →ₗ[f] (Fin 1084 → f)) (Ld : Z →ₗ[f] Y)
    (directions : Fin 1080 → Z)
    (AddedPhysicalZero : ∀ i, Ld (directions i) = 0)
    (AddedResidualEntries : ∀ i, Ed (directions i) = g.residuals i)
    (passed : G4d g) :
    compensatedSpan directions ≤ Ld.ker ∧
      finrank f ((compensatedSpan directions).map Ed) = 1080 := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact AddedPhysicalZero i
  · rw [span_image Ed directions g.residuals AddedResidualEntries]
    have h := passed
    rw [G4d,searchColumns_rank_eq] at h
    have hs : {v | v ∈ List.ofFn g.residuals} = Set.range g.residuals := by
      ext v
      simp only [Set.mem_setOf_eq,List.mem_ofFn,Set.mem_range]
    rwa [hs] at h

/-- Isolated quotient arithmetic, with the scalar field fixed before local
subspaces are introduced. -/
theorem quotient_dimension4 (P : Submodule f (Fin 1084 → f))
    (rank1080 : finrank f P = 1080) :
    finrank f ((Fin 1084 → f) ⧸ P) = 4 := by
  have h := Submodule.finrank_quotient_add_finrank P
  have hd : finrank f (Fin 1084 → f) = 1084 := by simp
  omega

/-- A dimension4 quotient, with an EXACT end image, is obtained using the
already-searched1080 compensated vectors. Native source identities remain open.
The quotient is abstract; extracting its row echelon entries has its own cost. -/
theorem guard4_four_coordinate_residual (g : GuardMatrices f K E)
    (Ed : Z →ₗ[f] (Fin 1084 → f)) (Ld : Z →ₗ[f] Y)
    (directions : Fin 1080 → Z)
    (AddedPhysicalZero : ∀ i, Ld (directions i) = 0)
    (AddedResidualEntries : ∀ i, Ed (directions i) = g.residuals i)
    (passed : G4d g) :
    let P := (compensatedSpan directions).map Ed
    finrank f ((Fin 1084 → f) ⧸ P) = 4 ∧
      Ed.ker.map Ld = (P.mkQ.comp Ed).ker.map Ld := by
  dsimp only
  let N : Submodule f Z := compensatedSpan directions
  let P := N.map Ed
  obtain ⟨hn,hr⟩ := guard4_compensated_rank1080 g Ed Ld directions
    AddedPhysicalZero AddedResidualEntries passed
  constructor
  · exact quotient_dimension4 P hr
  · have hz : Ld.comp N.subtype = 0 := by
      ext z
      exact hn z.property
    have hk : (Ed.comp N.subtype).range = P.mkQ.ker := by
      change (Ed.domRestrict N).range = P.mkQ.ker
      rw [LinearMap.range_domRestrict,Submodule.ker_mkQ]
    exact kernel_image_after_cancellation Ed Ld N.subtype P.mkQ hz hk

#print axioms span_image
#print axioms guard4_compensated_rank1080
#print axioms quotient_dimension4
#print axioms guard4_four_coordinate_residual
end PTOP.GuardSufficiencyResidualQuotient
