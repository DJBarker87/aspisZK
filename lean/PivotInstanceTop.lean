import PivotInstance
import MaskValidity2Pivot
import TypedSpecPivot

/-! Top specification results (completeness, validity of every issued boundary, field privacy,
typed completeness) at the code's pivot (all-true) over an abstract inactive set, with the four
`DomainInactive` facts as NAMED INTERFACE HYPOTHESES.

Attachment interface (not imported: `PTOP.DomainInactive`, branch codex/pv-link-geo-20261118,
`lean/DomainInactive.lean`, imports the Aeneas-extracted prover):
  `pivotVec_all_true`   : pivotVec = fun _ => true
  `issued_pivot_notin`  : pivotVec ∉ issuedInactive
  `issued_allfalse_mem` : (fun _ => false) ∈ issuedInactive
  `issued_insert_pivot` : insert pivotVec issuedInactive = codeInactive.image rowVec
The linking lane discharges them by name:
  `⟨pivotVec_all_true, issued_pivot_notin, issued_allfalse_mem, issued_insert_pivot⟩ :
     DomainInactiveFacts pivotVec issuedInactive (codeInactive.image rowVec)`.
Everything else is a hypothesis of the pivot theorems unchanged (degree, geometry, surjectivity,
end guard, noninterference, witness boundary, product law); nothing about the Rust source or the
extracted prover is proved here.  What the interface supplies, and where: `pivot ∉ c.inactive`
(the pivot conjunct of `geo` and the `hpivot` premise of `all_masks`/`issued_valid`), the
identification of the pivot with `allTrue`, and the code's row set `Code = insert pivot Iss`
as the sum-zero carrier of the pivot balance.  The existing (all-false) `geo` is shown FALSE for this
inactive set, so the old top results are vacuous here.  Source helper statements only. -/
noncomputable section
open scoped BigOperators
namespace PTOP.SpecAttemptPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The four `DomainInactive` facts, as an interface (names as in `DomainInactive`). -/
structure DomainInactiveFacts (pv : Fin 10 → Bool) (Iss Code : Finset (Fin 10 → Bool)) : Prop where
  pivotVec_all_true : pv = fun _ => true
  issued_pivot_notin : pv ∉ Iss
  issued_allfalse_mem : (fun _ => false) ∈ Iss
  issued_insert_pivot : insert pv Iss = Code

theorem DomainInactiveFacts.allTrue_notin {pv : Fin 10 → Bool} {Iss Code : Finset (Fin 10 → Bool)}
    (h : DomainInactiveFacts pv Iss Code) : (allTrue : Fin 10 → Bool) ∉ Iss := by
  have := h.issued_pivot_notin
  rwa [h.pivotVec_all_true] at this

theorem DomainInactiveFacts.insert_allTrue {pv : Fin 10 → Bool} {Iss Code : Finset (Fin 10 → Bool)}
    (h : DomainInactiveFacts pv Iss Code) : insert (allTrue : Fin 10 → Bool) Iss = Code := by
  have := h.issued_insert_pivot
  rwa [h.pivotVec_all_true] at this

variable {F E Ch A B C : Type*} [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C] {m nq : ℕ}

/-- The top specification statements at the code's pivot.  Items:
1. the existing geometry predicate fails on every issued public tape, and the pivot geometry
   reduces to its pivot-free conjuncts;
2. the pivot balance has the sum-zero carrier on the code's row set;
3. completeness (`spec_complete`) with the pivot conjunct of `geo` supplied by the interface;
4. validity of every issued boundary from the noninterference interface (`issued_valid`);
5. field privacy (`spec_field_privacy`) with validity of both witnesses supplied through 4;
6. typed completeness (`typed_complete`) with the pivot conjunct supplied by the interface. -/
theorem top_code_pivot {pv : Fin 10 → Bool} {Iss Code : Finset (Fin 10 → Bool)}
    (facts : DomainInactiveFacts pv Iss Code)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (issued : C → Public F E Ch 10 m nq) (hI : ∀ i, (issued i).inactive = Iss) :
    (∀ i, ¬ PTOP.SpecAttempt.geo (issued i) ∧
      (geo (allTrue : Fin 10 → Bool) (issued i) ↔ geoRest (issued i))) ∧
    Set.range (PTOP.LateRowsPivot.balancedAt (F := F) (allTrue : Fin 10 → Bool) Iss) =
      {X | ∑ j ∈ Code, X j = 0} ∧
    (∀ i, terminalDegree terminal (issued i) → ∀ T : Columns F 10,
      boundaryValid (allTrue : Fin 10 → Bool) aSource bSource terminal (issued i) T →
      Function.Surjective (sE (allTrue : Fin 10 → Bool) aSource (issued i)) →
      Function.Surjective (sM (allTrue : Fin 10 → Bool) bSource (issued i)) →
      endGuard (sE (allTrue : Fin 10 → Bool) aSource (issued i))
        (sL (allTrue : Fin 10 → Bool) aSource (issued i))
        (sVP (allTrue : Fin 10 → Bool) (issued i)) →
      geoRest (issued i) → ∀ (a : A) (b : B),
      sVP (allTrue : Fin 10 → Bool) (issued i)
          ((value (allTrue : Fin 10 → Bool) aSource bSource terminal (issued i) T (a,b)).2) =
        sRhs (allTrue : Fin 10 → Bool) terminal (issued i)
          ((value (allTrue : Fin 10 → Bool) aSource bSource terminal (issued i) T (a,b)).1)) ∧
    (∀ T : Columns F 10,
      (∀ j, PTOP.MaskValidity2Pivot.MaskNoninterferenceAt (allTrue : Fin 10 → Bool) terminal
        (issued j) bSource T) →
      (∀ j, cube 10 (fun x => terminal
        (PTOP.MaskValidity2.view (issued j).shift T x) x (issued j).challenge) = 0) →
      specValid (allTrue : Fin 10 → Bool) aSource bSource terminal issued T) ∧
    ((∀ i, terminalDegree terminal (issued i)) →
      ∀ (joint : Columns F 10 → C → A × B → ℚ),
      (∀ T, specValid (allTrue : Fin 10 → Bool) aSource bSource terminal issued T →
        ∀ i p, joint T i p = (1/(Fintype.card C:ℚ)) *
          (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ))) →
      ∀ T T' : Columns F 10,
      (∀ j, PTOP.MaskValidity2Pivot.MaskNoninterferenceAt (allTrue : Fin 10 → Bool) terminal
        (issued j) bSource T) →
      (∀ j, cube 10 (fun x => terminal
        (PTOP.MaskValidity2.view (issued j).shift T x) x (issued j).challenge) = 0) →
      (∀ j, PTOP.MaskValidity2Pivot.MaskNoninterferenceAt (allTrue : Fin 10 → Bool) terminal
        (issued j) bSource T') →
      (∀ j, cube 10 (fun x => terminal
        (PTOP.MaskValidity2.view (issued j).shift T' x) x (issued j).challenge) = 0) →
      law (allTrue : Fin 10 → Bool) aSource bSource terminal issued joint T =
        law (allTrue : Fin 10 → Bool) aSource bSource terminal issued joint T') ∧
    (∀ (base : Subfield F) (bTyped : ∀ b, bSource b ∈ PTOP.TypedSpecPivot.typedColumns base)
      (aTyped : ∀ a, aSource a ∈ PTOP.TypedSpecPivot.typedColumns base) (i : C),
      terminalDegree terminal (issued i) → ∀ (T : Columns F 10)
      (hT : T ∈ PTOP.TypedSpecPivot.typedColumns base),
      boundaryValid (allTrue : Fin 10 → Bool) aSource bSource terminal (issued i) T →
      geoRest (issued i) → PTOP.TypedSpecPivot.geoBase base (issued i) → ∀ (a : A) (b : B),
      PTOP.TypedSpecPivot.VPT (allTrue : Fin 10 → Bool) base (issued i)
          ((PTOP.TypedSpecPivot.valueT (allTrue : Fin 10 → Bool) base aSource bSource terminal
            (issued i) bTyped T hT (a,b)).2) =
        PTOP.TypedSpecPivot.rhsT (allTrue : Fin 10 → Bool) base terminal (issued i)
          ((PTOP.TypedSpecPivot.valueT (allTrue : Fin 10 → Bool) base aSource bSource terminal
            (issued i) bTyped T hT (a,b)).1)) := by
  have hp : (allTrue : Fin 10 → Bool) ∉ Iss := facts.allTrue_notin
  have hpI (i : C) : (allTrue : Fin 10 → Bool) ∉ (issued i).inactive := by rw [hI i]; exact hp
  have valid : ∀ T : Columns F 10,
      (∀ j, PTOP.MaskValidity2Pivot.MaskNoninterferenceAt (allTrue : Fin 10 → Bool) terminal
        (issued j) bSource T) →
      (∀ j, cube 10 (fun x => terminal
        (PTOP.MaskValidity2.view (issued j).shift T x) x (issued j).challenge) = 0) →
      specValid (allTrue : Fin 10 → Bool) aSource bSource terminal issued T :=
    fun T h hz => PTOP.MaskValidity2Pivot.issued_valid issued aSource hpI h hz
  refine ⟨?_, ?_, ?_, valid, ?_, ?_⟩
  · intro i
    have hz : (fun _ => false) ∈ (issued i).inactive := by rw [hI i]; exact facts.issued_allfalse_mem
    exact ⟨old_geo_fails (issued i) hz, geo_allTrue (issued i) (hpI i)⟩
  · rw [PTOP.LateRowsPivot.balancedAt_range (allTrue : Fin 10 → Bool) Iss hp, facts.insert_allTrue]
  · intro i degree T hv hs hm he hg a b
    exact spec_complete (allTrue : Fin 10 → Bool) aSource bSource terminal (issued i) degree T hv
      ⟨hs, hm, he, (geo_allTrue (issued i) (hpI i)).mpr hg⟩ a b
  · intro degree joint productLaw T T' hn hz hn' hz'
    exact spec_field_privacy (allTrue : Fin 10 → Bool) aSource bSource terminal issued degree joint
      productLaw T T' (valid T hn hz) (valid T' hn' hz')
  · intro base bTyped aTyped i degree T hT hv hg hgb a b
    exact PTOP.TypedSpecPivot.typed_complete (allTrue : Fin 10 → Bool) base aSource bSource terminal
      (issued i) bTyped aTyped degree T hT hv ((geo_allTrue (issued i) (hpI i)).mpr hg) hgb a b

#print axioms DomainInactiveFacts.allTrue_notin
#print axioms DomainInactiveFacts.insert_allTrue
#print axioms top_code_pivot
end PTOP.SpecAttemptPivot
