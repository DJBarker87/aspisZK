import MaskValidity2Pivot
import PivotInstance

/-! Satisfiability witness for `MaskValidity2Pivot.MaskNoninterferenceAt` at the code's pivot
(all-true), on the four-dimensional toy of `MaskValidity2.Toy` (same public data, same raw
mask source: the pivot row is the all-true row, which carries no mask cell).  The terminal reads
the pivot cell at the pivot point, so balancing the pivot row is exercised; the full `geo`
at the pivot holds; the boundary is derived through `all_masks`; and a source writing the read
pivot cell (balanced, so B2 holds) is a violator, as in the old toy.  Source helper statements
only; this is a toy instance, not a statement about the code. -/
noncomputable section
open scoped BigOperators
namespace PTOP.MaskValidity2Pivot
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot
open PTOP.SpecAttempt (Public)
open PTOP.MaskValidity2 (point basis view basis_point mle_point cube_sum Row)
open PTOP.MaskValidity2.Toy (p q pq pub source)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000

namespace ToyAt

abbrev T4 : Row 4 := allTrue

theorem allTrue_ne_p : (allTrue : Row 4) ≠ p := by
  intro h
  have := congrFun h 1
  norm_num [allTrue, p] at this

theorem allTrue_ne_q : (allTrue : Row 4) ≠ q := by
  intro h
  have := congrFun h 0
  norm_num [allTrue, q] at this

theorem hpivot : (allTrue : Row 4) ∉ pub.inactive := by
  simp [pub, PTOP.MaskValidity2.Toy.inactive, allTrue_ne_p, allTrue_ne_q]

/-- Even the full public geometry at the pivot is satisfiable for this toy. -/
theorem geometry : geo (allTrue : Row 4) pub :=
  ⟨hpivot, ((old_geo_iff_rest pub).mp PTOP.MaskValidity2.Toy.geometry).2⟩

def toyTerminal (s : Fin 3 → Fin 17 → ℚ) (x : List ℚ) (_ : Unit) : ℚ :=
  basis x (allTrue : Row 4) * s 0 0 + s 0 16

theorem balanced_source (b : ℚ) (i : Fin 17) :
    inactiveLAt (allTrue : Row 4) pub.inactive (source b (uLane i)) = 0 := by
  change source b (uLane i) allTrue + ∑ j ∈ pub.inactive, source b (uLane i) j = 0
  simp [pub, PTOP.MaskValidity2.Toy.inactive, source, pq, Ne.symm pq,
    allTrue_ne_p, allTrue_ne_q, Ne.symm allTrue_ne_p, Ne.symm allTrue_ne_q]

theorem source_zero (b : ℚ) (l : Fin 29) : source b l (allTrue : Row 4) = 0 := by
  simp [source, allTrue_ne_p, allTrue_ne_q]

def noninterference :
    MaskNoninterferenceAt (allTrue : Row 4) toyTerminal pub source (0 : Columns ℚ 4) where
  witnessBalanced := by intro i; exact map_zero _
  maskBalanced := balanced_source
  Read r j i := r = allTrue ∧ j = 0 ∧ i = 0
  core r U := if r = allTrue then U 0 0 else 0
  weight := fun _ => 1
  core_reads := by
    intro r U V h
    by_cases hr : r = allTrue
    · simp only [hr, ↓reduceIte]
      exact h 0 0 ⟨hr, rfl, rfl⟩
    · simp [hr]
  decompose := by
    intro C r
    simp only [toyTerminal, basis_point]
    unfold view
    change (if (allTrue : Row 4) = r then 1 else 0) *
      mle (C (uLane 0)) (point r) + mle (C (uLane 16)) (point r) = _
    rw [mle_point, mle_point]
    by_cases hr : r = allTrue
    · simp [hr, uLane, view, pub, claimPoints, mle_point]
    · simp [hr, Ne.symm hr, uLane, view, pub, claimPoints, mle_point]
  readSupport := by
    intro b r j i s hr hs
    rcases hr with ⟨rfl, rfl, rfl⟩
    change basis (point (allTrue : Row 4) : List ℚ) s ≠ 0 at hs
    rw [basis_point] at hs
    have he : s = allTrue := by
      by_contra hn
      exact hs (by simp [hn])
    subst s
    exact source_zero b _
  paddingSupport := by
    intro b r _ hr
    have hp : r ≠ p := by
      intro he; exact hr (by simp [pub, PTOP.MaskValidity2.Toy.inactive, he])
    have hq : r ≠ q := by
      intro he; exact hr (by simp [pub, PTOP.MaskValidity2.Toy.inactive, he])
    simp [source, hp, hq]
  paddingWeight := by intros; rfl

theorem witness_boundary : cube 4 (fun x => toyTerminal (view pub.shift (0 : Columns ℚ 4) x)
    x pub.challenge) = 0 := by
  have hz (x : List ℚ) : toyTerminal (view pub.shift (0 : Columns ℚ 4) x)
      x pub.challenge = 0 := by
    simp [toyTerminal, view, mle]
  simp_rw [hz]
  exact (EarlyRows.cube_const 4 0).trans (mul_zero _)

theorem valid : boundaryValid (allTrue : Row 4) (0 : ℚ →+ Columns ℚ 4) source toyTerminal pub 0 :=
  all_masks 0 hpivot noninterference
    ((zero_boundary_iff 0 noninterference).mpr witness_boundary)

/-- A source writing the selected pivot cell (B2 still holds, since the row sum is balanced). -/
def badSource : ℚ →+ Columns ℚ 4 where
  toFun b l r := if l = 0 then
    if r = allTrue then b else if r = q then -b else 0 else 0
  map_zero' := by ext l r; simp
  map_add' b d := by ext l r; dsimp; split_ifs <;> simp [add_comm]

theorem bad_balanced (b : ℚ) (i : Fin 17) :
    inactiveLAt (allTrue : Row 4) pub.inactive (badSource b (uLane i)) = 0 := by
  change badSource b (uLane i) allTrue + ∑ j ∈ pub.inactive, badSource b (uLane i) j = 0
  simp [pub, PTOP.MaskValidity2.Toy.inactive, badSource, pq,
    allTrue_ne_p, allTrue_ne_q, Ne.symm allTrue_ne_p, Ne.symm allTrue_ne_q]
  try (split_ifs <;> ring)

theorem bad_boundary (b : ℚ) : cube 4 (fun x => toyTerminal
    ((traceClaims (row25 (extraCoefficients pub.order pub.first) pub.shift x
      (sourceColumns (allTrue : Row 4) pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0 0 b))).1)
      x pub.challenge) = b := by
  rw [cube_sum]
  change (∑ r, toyTerminal (view pub.shift
    (sourceColumns (allTrue : Row 4) pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0 0 b)
      (point r)) (point r) ()) = b
  have ht (r : Row 4) : toyTerminal (view pub.shift
      (sourceColumns (allTrue : Row 4) pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0 0 b)
        (point r)) (point r) () = if r = allTrue then b else 0 := by
    rw [source_view (allTrue : Row 4) pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0
      (fun _ => map_zero _) bad_balanced]
    simp only [zero_add]
    simp only [toyTerminal, basis_point]
    unfold view
    change (if (allTrue : Row 4) = r then 1 else 0) *
      mle (badSource b (uLane 0)) (point r) + mle (badSource b (uLane 16)) (point r) = _
    rw [mle_point, mle_point]
    by_cases hr : r = allTrue
    · simp [hr, badSource, uLane]
    · simp [hr, Ne.symm hr, badSource, uLane]
  simp_rw [ht]
  simp

theorem violator : ¬ boundaryValid (allTrue : Row 4) (0 : ℚ →+ Columns ℚ 4) badSource
    toyTerminal pub 0 := by
  intro h
  have hz := h 0 1
  rw [bad_boundary] at hz
  norm_num at hz

#print axioms allTrue_ne_p
#print axioms allTrue_ne_q
#print axioms hpivot
#print axioms geometry
#print axioms balanced_source
#print axioms source_zero
#print axioms noninterference
#print axioms witness_boundary
#print axioms valid
#print axioms bad_balanced
#print axioms bad_boundary
#print axioms violator
end ToyAt
end PTOP.MaskValidity2Pivot
