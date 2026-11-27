import SpecAttemptPivotSpecial
import MaskValidity2

/-! Pivot restatement of the all-mask boundary reduction of `MaskValidity2`.

`MaskValidity2` writes the all-false vector into `MaskNoninterference.paddingSupport`,
`paddingWeight`, `sum_supported`, `weighted_padding`, `all_masks`, `issued_valid` (hypothesis
`hzero`), and routes balancing through `LateRows.balanced`/`inactiveL`.  Here the dependent row
is the explicit parameter `pivot`; balancing is `balancedAt pivot`, the inactive functional is
`inactiveLAt pivot`.  Pivot-free helpers (`point`, `basis`, `view`, `basis_point`, `mle_point`,
`cube_sum`) are reused from `MaskValidity2` unchanged.  The old structure and theorems are the
all-false instance (`MaskNoninterferenceAt.ofOld`, `all_masks_of_pivot`).
No lemma depends on `pivot = all-false`.  Source helper statements only: no real terminal is
attached here. -/
noncomputable section
open scoped BigOperators
namespace PTOP.MaskValidity2Pivot
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot
open PTOP.SpecAttempt (Public)
open PTOP.MaskValidity2 (point basis view basis_point mle_point cube_sum Row)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
variable {F E A B Ch : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}

/-- No balance, support, or geometry assumption on the a-source. -/
theorem a_invisible (pivot : Row n) (inactive : Finset (Row n))
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (T : Columns F n) (a : A) (b : B)
    (dc : Column F n →ₗ[F] Vec F 56) (shift : Fin 2 → List F → List F) (x : List F) :
    traceClaims (row25 dc shift x (sourceColumns pivot inactive aSource bSource T a b)) =
      traceClaims (row25 dc shift x (bColumns (balanceColumnsAt pivot inactive (T+bSource b)))) :=
  by simpa only [sourceColumns] using
    (trace_sum dc shift x (balanceColumnsAt pivot inactive (aSource a))
      (balanceColumnsAt pivot inactive (T+bSource b)))

theorem balanced_fixed (pivot : Row n) (inactive : Finset (Row n)) (C : Column F n)
    (h : inactiveLAt pivot inactive C = 0) : balancedAt pivot inactive C = C := by
  funext r
  simp only [balancedAt, LinearMap.coe_mk, AddHom.coe_mk]
  change (if r = pivot then -(∑ j ∈ inactive, C j) else C r) = C r
  split_ifs with hr
  · subst r
    change C pivot + ∑ j ∈ inactive, C j = 0 at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  · rfl

/-- B1 and B2 concern exactly lanes 0..15 and 26, via uLane. -/
theorem balance_fixed (pivot : Row n) (inactive : Finset (Row n))
    (bSource : B →+ Columns F n) (T : Columns F n)
    (witnessBalanced : ∀ i, inactiveLAt pivot inactive (T (uLane i)) = 0)
    (maskBalanced : ∀ b i, inactiveLAt pivot inactive (bSource b (uLane i)) = 0) (b : B) :
    bColumns (balanceColumnsAt pivot inactive (T+bSource b)) = bColumns (T+bSource b) := by
  funext l
  by_cases hl : aLane l
  · simp [bColumns, hl]
  · have hi : ∃ i, uLane i = l := by
      by_cases hlt : l.val < 16
      · exact ⟨⟨l.val, by omega⟩, by simp [uLane, hlt]⟩
      · have he : l = (26 : Fin 29) := by
          apply Fin.ext
          simp only [aLane] at hl
          omega
        exact ⟨16, by simp [uLane, he]⟩
    obtain ⟨i, rfl⟩ := hi
    simp only [bColumns, not_a_uLane, ↓reduceIte]
    simp only [balanceColumnsAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    apply balanced_fixed
    change inactiveLAt pivot inactive (T (uLane i) + bSource b (uLane i)) = 0
    rw [map_add, witnessBalanced, maskBalanced, add_zero]

theorem source_view (pivot : Row n) (inactive : Finset (Row n))
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n) (T : Columns F n)
    (hw : ∀ i, inactiveLAt pivot inactive (T (uLane i)) = 0)
    (hb : ∀ b i, inactiveLAt pivot inactive (bSource b (uLane i)) = 0)
    (shift : Fin 2 → List F → List F) (a : A) (b : B) (x : List F) :
    view shift (sourceColumns pivot inactive aSource bSource T a b) x =
      view shift (T+bSource b) x := by
  unfold view
  have h := congrArg Prod.fst (a_invisible pivot inactive aSource bSource T a b
    (0 : Column F n →ₗ[F] Vec F 56) shift x)
  rw [balance_fixed pivot inactive bSource T hw hb b] at h
  funext p i
  have hi := congrFun (congrFun h p) i
  simpa only [traceClaims, row25, bColumns, not_a_uLane, ↓reduceIte] using hi

/-- A terminal-only factorisation plus source-only support/balance facts, at pivot `pivot`.
`Read r p i` selects a trace access. `weight` need only be constant on the pivot together with
`I`.  Same fields as `MaskValidity2.MaskNoninterference` with the all-false vector replaced by
`pivot`. -/
structure MaskNoninterferenceAt (pivot : Row n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (bSource : B →+ Columns F n) (T : Columns F n) where
  witnessBalanced : ∀ i, inactiveLAt pivot c.inactive (T (uLane i)) = 0
  maskBalanced : ∀ b i, inactiveLAt pivot c.inactive (bSource b (uLane i)) = 0
  Read : Row n → Fin 3 → Fin 16 → Prop
  core : Row n → (Fin 3 → Fin 17 → F) → F
  weight : Row n → F
  core_reads : ∀ r U V,
    (∀ p i, Read r p i → U p ⟨i.val, by omega⟩ = V p ⟨i.val, by omega⟩) →
      core r U = core r V
  decompose : ∀ C r, terminal (view c.shift C (point r)) (point r) c.challenge =
    core r (view c.shift C (point r)) + weight r * C 26 r
  readSupport : ∀ b r p i s, Read r p i →
    basis (claimPoints c.shift (point r) p) s ≠ 0 →
      bSource b (uLane ⟨i.val, by omega⟩) s = 0
  paddingSupport : ∀ b r, r ≠ pivot → r ∉ c.inactive → bSource b 26 r = 0
  paddingWeight : ∀ r, r = pivot ∨ r ∈ c.inactive → weight r = weight pivot

theorem sum_supported (pivot : Row n) (inactive : Finset (Row n))
    (hpivot : pivot ∉ inactive) (C : Column F n)
    (hs : ∀ r, r ≠ pivot → r ∉ inactive → C r = 0) :
    (∑ r, C r) = inactiveLAt pivot inactive C := by
  calc
    _ = ∑ r ∈ insert pivot inactive, C r := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      exact hs r (fun h => hr (by simp [h])) (fun h => hr (by simp [h]))
    _ = _ := by rw [Finset.sum_insert hpivot]; rfl

theorem weighted_padding (pivot : Row n) (inactive : Finset (Row n))
    (hpivot : pivot ∉ inactive) (C : Column F n) (w : Row n → F)
    (hs : ∀ r, r ≠ pivot → r ∉ inactive → C r = 0)
    (hw : ∀ r, r = pivot ∨ r ∈ inactive → w r = w pivot)
    (hb : inactiveLAt pivot inactive C = 0) : (∑ r, w r * C r) = 0 := by
  calc
    _ = w pivot * ∑ r, C r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r = pivot ∨ r ∈ inactive
      · rw [hw r hr]
      · rw [hs r (fun h => hr (Or.inl h)) (fun h => hr (Or.inr h)), mul_zero, mul_zero]
    _ = 0 := by rw [sum_supported pivot inactive hpivot C hs, hb, mul_zero]

variable {pivot : Row n} {terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F}
    {c : Public F E Ch n m nq} {bSource : B →+ Columns F n} {T : Columns F n}

/-- Selected claims are unchanged; the support test is per physical cell. -/
theorem read_unchanged (h : MaskNoninterferenceAt pivot terminal c bSource T)
    (b : B) (r : Row n) (p : Fin 3) (i : Fin 16) (hr : h.Read r p i) :
    view c.shift (T+bSource b) (point r) p ⟨i.val, by omega⟩ =
      view c.shift T (point r) p ⟨i.val, by omega⟩ := by
  unfold view
  change mle (T (uLane _) + bSource b (uLane _)) _ = _
  rw [show mle (T (uLane _) + bSource b (uLane _)) _ =
    mle (T (uLane _)) _ + mle (bSource b (uLane _)) _ from (mleL _).map_add _ _]
  suffices hz : mle (bSource b (uLane ⟨i.val, by omega⟩))
      (claimPoints c.shift (point r) p) = 0 by rw [hz, add_zero]
  change (∑ s, basis (claimPoints c.shift (point r) p) s * bSource b (uLane _) s) = 0
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : basis (claimPoints c.shift (point r) p) s = 0
  · rw [hs, zero_mul]
  · rw [h.readSupport b r p i s hr hs, mul_zero]

/-- Zero-mask boundary plus structural facts yields every mask boundary.
Only the pivot conjunct of `geo pivot` is required; other geometry is irrelevant here. -/
theorem all_masks (aSource : A →+ Columns F n)
    (hpivot : pivot ∉ c.inactive)
    (h : MaskNoninterferenceAt pivot terminal c bSource T)
    (zeroBoundary : cube n (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns pivot c.inactive aSource bSource T 0 0))).1) x c.challenge) = 0) :
    boundaryValid pivot aSource bSource terminal c T := by
  have summand (a : A) (b : B) (r : Row n) :
      terminal (view c.shift (sourceColumns pivot c.inactive aSource bSource T a b) (point r))
        (point r) c.challenge =
      terminal (view c.shift T (point r)) (point r) c.challenge +
        h.weight r * bSource b 26 r := by
    rw [source_view pivot c.inactive aSource bSource T h.witnessBalanced h.maskBalanced,
      h.decompose, h.decompose]
    rw [h.core_reads r _ _ (fun p i hi => read_unchanged h b r p i hi)]
    simp only [Pi.add_apply]
    ring
  have sum_eq (a : A) (b : B) :
      cube n (fun x => terminal
        ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
          (sourceColumns pivot c.inactive aSource bSource T a b))).1) x c.challenge) =
      cube n (fun x => terminal (view c.shift T x) x c.challenge) := by
    rw [cube_sum, cube_sum]
    change (∑ r, terminal (view c.shift (sourceColumns pivot c.inactive aSource bSource T a b)
      (point r)) (point r) c.challenge) = _
    simp_rw [summand a b]
    rw [Finset.sum_add_distrib, weighted_padding pivot c.inactive hpivot _ h.weight
      (h.paddingSupport b) h.paddingWeight (h.maskBalanced b 16), add_zero]
  intro a b
  exact (sum_eq a b).trans ((sum_eq 0 0).symm.trans zeroBoundary)

/-- The zero-mask boundary is precisely a witness-only boundary under B1/B2. -/
theorem zero_boundary_iff (aSource : A →+ Columns F n)
    (h : MaskNoninterferenceAt pivot terminal c bSource T) :
    (cube n (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns pivot c.inactive aSource bSource T 0 0))).1) x c.challenge) = 0) ↔
    cube n (fun x => terminal (view c.shift T x) x c.challenge) = 0 := by
  have hv (x : List F) := source_view pivot c.inactive aSource bSource T
    h.witnessBalanced h.maskBalanced c.shift 0 0 x
  simp only [map_zero, add_zero] at hv
  simp only [show (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns pivot c.inactive aSource bSource T 0 0))).1) x c.challenge) =
      (fun x => terminal (view c.shift T x) x c.challenge) from by
    funext x; exact congrArg (fun v => terminal v x c.challenge) (hv x)]

theorem issued_valid {C : Type*} (issued : C → Public F E Ch n m nq)
    (aSource : A →+ Columns F n)
    (hpivot : ∀ j, pivot ∉ (issued j).inactive)
    (h : ∀ j, MaskNoninterferenceAt pivot terminal (issued j) bSource T)
    (hz : ∀ j, cube n (fun x => terminal (view (issued j).shift T x) x
      (issued j).challenge) = 0) :
    specValid pivot aSource bSource terminal issued T := by
  intro j
  exact all_masks aSource (hpivot j) (h j) ((zero_boundary_iff aSource (h j)).mpr (hz j))

/-! The old interface is the all-false instance. -/

/-- Every old instance is a pivot instance at the all-false vector, field by field. -/
def MaskNoninterferenceAt.ofOld
    (h : PTOP.MaskValidity2.MaskNoninterference terminal c bSource T) :
    MaskNoninterferenceAt (fun _ => false) terminal c bSource T where
  witnessBalanced := by intro i; rw [inactiveLAt_false]; exact h.witnessBalanced i
  maskBalanced := by intro b i; rw [inactiveLAt_false]; exact h.maskBalanced b i
  Read := h.Read
  core := h.core
  weight := h.weight
  core_reads := h.core_reads
  decompose := h.decompose
  readSupport := h.readSupport
  paddingSupport := h.paddingSupport
  paddingWeight := h.paddingWeight

/-- The existing `MaskValidity2.all_masks`, derived from the pivot theorem. -/
theorem all_masks_of_pivot (aSource : A →+ Columns F n)
    (hzero : (fun _ => false) ∉ c.inactive)
    (h : PTOP.MaskValidity2.MaskNoninterference terminal c bSource T)
    (zeroBoundary : cube n (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (PTOP.LateRows.sourceColumns c.inactive aSource bSource T 0 0))).1) x c.challenge) = 0) :
    PTOP.SpecAttempt.boundaryValid aSource bSource terminal c T := by
  refine (boundaryValid_false_iff aSource bSource terminal c T).mp ?_
  refine all_masks (pivot := fun _ => false) aSource hzero (MaskNoninterferenceAt.ofOld h) ?_
  rw [sourceColumns_false]
  exact zeroBoundary

#print axioms a_invisible
#print axioms balanced_fixed
#print axioms balance_fixed
#print axioms source_view
#print axioms sum_supported
#print axioms weighted_padding
#print axioms read_unchanged
#print axioms all_masks
#print axioms zero_boundary_iff
#print axioms issued_valid
#print axioms MaskNoninterferenceAt.ofOld
#print axioms all_masks_of_pivot
end PTOP.MaskValidity2Pivot
