import GuardSufficiencyCoupled
import TypedGuardBridgePivot
import EndLinkPivot

/-! The trace/guard4 typed-M bridge at explicit16+1 lanes, from their searched
rank predicates and exact source/coordinate identities. Native loop/field/row
refinements remain open. No lane-image equality premise is assumed. -/
noncomputable section
namespace PTOP.GuardSufficiencyTrace
open PTOP.EndLink PTOP.EndLinkPivot PTOP.GuardSufficiencyCoupled
open PTOP.GuardSufficiencyOwn PTOP.GuardSufficiencySearch
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.TypedGuardBridgePivot
open Module
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Image equality follows from injective target coordinates and coordinate
coverage by actual sources; this is the pure core, not a desired image premise. -/
theorem image_eq_from_coordinates {B T V W : Type*}
    (actual : B → V) (target : T → V) (coordinates : V → W)
    (AddedSourceTyped : ∀ b, actual b ∈ Set.range target)
    (AddedCoordinateInjective : Set.InjOn coordinates (Set.range target))
    (coordinateOnto : Function.Surjective (fun b => coordinates (actual b))) :
    Set.range actual = Set.range target := by
  apply Set.Subset.antisymm
  · rintro _ ⟨b,rfl⟩; exact AddedSourceTyped b
  · rintro _ ⟨t,rfl⟩
    obtain ⟨b,hb⟩ := coordinateOnto (coordinates (target t))
    exact ⟨b,AddedCoordinateInjective (AddedSourceTyped b) ⟨t,rfl⟩ hb⟩

/-- A searched full square chart covers any source map having those exact
columns as images. Pivot positions need not be scheduled. -/
theorem evaluation_onto_from_search {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] {n : ℕ}
    (evaluation : V →ₗ[k] (Fin n → k)) (directions : Fin n → V)
    (columns : Fin n → Fin n → k)
    (AddedEntries : ∀ j, evaluation (directions j) = columns j)
    (passed : (searchColumns (List.ofFn columns)).rank = n) :
    Function.Surjective evaluation := by
  have hs : {v | v ∈ List.ofFn columns} = Set.range columns := ofFn_membership_eq_range columns
  rw [searchColumns_rank_eq,hs] at passed
  have top : Submodule.span k (Set.range columns) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa only [finrank_pi,Fintype.card_fin] using passed
  apply LinearMap.range_eq_top.mp
  apply le_antisymm le_top
  rw [← top]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨directions j,AddedEntries j⟩

section Typed
variable {f K E B U Ch : Type*} [Field f] [Field K] [Field E]
  [AddCommGroup B] [AddCommGroup U] [Module f U]

/-- Full16 base trace lanes plus the one K padding lane cover typed UT.
Every raw/source/limb dictionary is named; no TraceImageBridge or desired
surjectivity/range equality is retained. The actual native guards still need
to be refined to the explicit G4b/G4aAt and trace-rank predicates below. -/
theorem typed_M_onto_from_coupled_search
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (bSource : B →+ Columns K 10) (c : SpecAttempt.Public K E Ch 10 64 22)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (AddedSourceProduct : ∀ bs : Fin 17 → B, ∃ b, ∀ i,
      bSource b (uLane i) = bSource (bs i) (uLane i))
    (g : GuardMatrices f K E) (pivotRow : Fin 1024)
    (raw : Fin 1024 → Fin 112 → f) (inactive : Set (Fin 1024))
    (ownRows : Fin 112 → Fin 1024)
    (privateMap : U →ₗ[f] (Fin 112 → f))
    (eligible : Fin 16 → U →ₗ[f] (Fin 112 → f))
    (traceSource : Fin 16 → U → B)
    (traceCoordinates : LaneRecord K 22 →+ (Fin 112 → f))
    (paddingCoordinates : LaneRecord K 22 ≃+ (Fin 94 → K))
    (paddingEvaluation : (Fin 94 → K) →ₗ[K] (Fin 94 → K))
    (paddingSource : (Fin 94 → K) → B)
    (AddedRow0Inactive : (0 : Fin 1024) ∈ inactive)
    (AddedRow1023Inactive : (1023 : Fin 1024) ∈ inactive)
    (AddedOwnEntries : ∀ j, g.own (g.semanticLane 0) j =
      balancedColumn raw inactive 0 (ownRows j))
    (AddedPrivateMapRange : privateMap.range = Submodule.span f
      (Set.range (fun r : {r : Fin 1024 // r ≠ 1023} => balancedColumn raw inactive 1023 r)))
    (AddedEligibleContainment : ∀ i, (eligible i).range ≤ privateMap.range)
    (AddedTraceCoordinates : ∀ (i : Fin 16) u,
      traceCoordinates (laneU (sU pivot c (bSource (traceSource i u)))
        ⟨i.val,by omega⟩) = eligible i u)
    (AddedTraceCoordinateInjective : ∀ i : Fin 16, Set.InjOn traceCoordinates
      (Set.range (fun C : typedColumns (n:=10) base =>
        laneU (sU pivot c C) ⟨i.val,by omega⟩)))
    (AddedPaddingEntries : ∀ j,
      paddingEvaluation (Pi.single j 1) = g.padding j)
    (AddedPaddingCoordinates : ∀ x,
      paddingCoordinates (laneU (sU pivot c (bSource (paddingSource x))) 16) =
        paddingEvaluation x)
    (TraceGuardRank : ∀ i, finrank f (eligible i).range = finrank f privateMap.range)
    (Guard4OwnPass : G4b g) (Guard4PaddingPass : G4aAt pivotRow g) :
    Function.Surjective (sMT pivot base bSource c bTyped) := by
  apply typed_M_onto pivot c base bSource bTyped AddedSourceProduct
  have typed (b : B) (i : Fin 17) : laneU (sU pivot c (bSource b)) i ∈
      Set.range (fun C : typedColumns (n:=10) base => laneU (sU pivot c C) i) :=
    ⟨⟨bSource b,bTyped b⟩,rfl⟩
  intro i
  by_cases hi : i.val < 16
  · let j : Fin 16 := ⟨i.val,hi⟩
    have hj : (⟨j.val,by omega⟩ : Fin 17) = i := Fin.ext rfl
    have onto := coupled_abstract_guards_onto g raw inactive ownRows privateMap
      (eligible j) AddedRow0Inactive AddedRow1023Inactive AddedOwnEntries
      AddedPrivateMapRange (AddedEligibleContainment j) (TraceGuardRank j) Guard4OwnPass
    apply image_eq_from_coordinates _ _ traceCoordinates (fun b => typed b i)
    · simpa only [hj] using AddedTraceCoordinateInjective j
    · intro w
      obtain ⟨u,hu⟩ := onto w
      refine ⟨traceSource j u,?_⟩
      have he := AddedTraceCoordinates j u
      simpa only [hj,hu] using he
  · have hi16 : i = 16 := Fin.ext (by omega)
    subst i
    have onto := evaluation_onto_from_search paddingEvaluation (fun j => Pi.single j 1)
      g.padding AddedPaddingEntries Guard4PaddingPass.2
    apply image_eq_from_coordinates _ _ paddingCoordinates (fun b => typed b 16)
    · intro x _ y _ hxy
      exact paddingCoordinates.injective hxy
    · intro w
      obtain ⟨x,hx⟩ := onto w
      refine ⟨paddingSource x,?_⟩
      exact (AddedPaddingCoordinates x).trans hx
end Typed

#print axioms image_eq_from_coordinates
#print axioms evaluation_onto_from_search
#print axioms typed_M_onto_from_coupled_search
end PTOP.GuardSufficiencyTrace
