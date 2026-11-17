import AspisHonestOpeningClaims
import R1SelectedOpeningFunctionals
import R0P.CircleSampler

/-! The selected seven functional rows are low-field valued for low semantic
challenges and the actual total circle samplers. No circle noncollision or
successful reader/check hypothesis is used. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningRows
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open HonestPolynomialCodec SemanticCoefficientCodec R0P.SemSource
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {K : Type} [Field K]

theorem getD_mem (S : Subfield K) (xs : List K) (hx : ∀ x ∈ xs, x ∈ S)
    (i : Nat) : xs.getD i 0 ∈ S := by
  induction xs generalizing i with
  | nil => simp only [List.getD_nil]; exact S.zero_mem
  | cons x xs ih =>
    cases i with
    | zero => exact hx x (by simp)
    | succ i => exact ih (fun y hy => hx y (by simp [hy])) i

theorem carry_mem (S : Subfield K) (a : Fin 10 → K) (ha : ∀ i, a i ∈ S) (n : Nat) :
    succCarry a n ∈ S := by
  induction n with
  | zero => exact S.one_mem
  | succ n ih =>
    unfold succCarry
    apply S.mul_mem _ ih
    split
    · exact ha _
    · exact S.zero_mem

theorem points_mem (S : Subfield K) (a : Fin 10 → K) (ha : ∀ i, a i ∈ S)
    (j : Fin 3) (i : Fin 10) : SemanticTransport.points a j i ∈ S := by
  fin_cases j
  · exact ha i
  · change a i + succCarry a (9-i.val) -
      (a i * succCarry a (9-i.val) + a i * succCarry a (9-i.val)) ∈ S
    exact S.sub_mem (S.add_mem (ha i) (carry_mem S a ha _))
      (S.add_mem (S.mul_mem (ha i) (carry_mem S a ha _))
        (S.mul_mem (ha i) (carry_mem S a ha _)))
  · change xor12Point a i ∈ S
    unfold xor12Point
    split
    · exact S.sub_mem S.one_mem (ha i)
    · exact ha i

theorem tensor_mem (S : Subfield K) (a : Fin 10 → K) (ha : ∀ i, a i ∈ S)
    (j : Fin 1024) : tensorPoint a j ∈ S := by
  unfold tensorPoint
  apply S.prod_mem
  intro d _
  unfold pairFactor
  apply S.mul_mem
  all_goals
    split
    · exact S.sub_mem S.one_mem (ha _)
    · exact ha _

theorem rawRows_mem [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (S : Subfield K) (inactive : Finset (Fin 1024))
    (p : Fin 3 → Fin 10 → K) (extra : Fin 1024 → K)
    (circle : Fin 2 → Fin 1024 → K)
    (hp : ∀ j i, p j i ∈ S) (he : ∀ i, extra i ∈ S) (hc : ∀ k i, circle k i ∈ S)
    (j : Fin 7) (i : Fin 1024) : SemanticOpening.rows inactive p extra circle j i ∈ S := by
  fin_cases j
  · change AspisR0.Opening.coeffWeight rowEquiv (AspisR0.Opening.indicator inactive) i ∈ S
    rw [coeffWeight_indicator_eq_rowIndicator]
    split
    · exact S.one_mem
    · exact S.zero_mem
  · exact tensor_mem S (p 0) (hp 0) i
  · exact tensor_mem S (p 1) (hp 1) i
  · exact tensor_mem S (p 2) (hp 2) i
  · exact he i
  · exact hc 0 i
  · exact hc 1 i

theorem doubled_mem (S : Subfield K) (x : K) (hx : x ∈ S) (n : Nat) :
    AspisCircleTensorBinding.doubledFactor x n ∈ S := by
  induction n with
  | zero => exact hx
  | succ n ih => exact S.sub_mem (S.mul_mem (natCast_mem S 2) (S.pow_mem ih 2)) S.one_mem

theorem natural_mem (S : Subfield K) (x : K) (hx : x ∈ S) (n : Nat) :
    AspisCircleTensorBinding.naturalLineValue x n ∈ S := by
  unfold AspisCircleTensorBinding.naturalLineValue
  apply S.prod_mem
  intro bit _
  exact doubled_mem S x hx bit

theorem circle_mem (x y : WideExact) (hx : x ∈ lowField) (hy : y ∈ lowField) (n : Nat) :
    SelectedCircleWeightModel.circleWeight x y n ∈ lowField := by
  unfold SelectedCircleWeightModel.circleWeight
  apply lowField.mul_mem (natural_mem lowField x hx _)
  split
  · exact lowField.one_mem
  · exact hy

theorem embed_coords (p : AspisR0.ChordGeometry.Point QM31Exact) :
    (embedCirclePoint p).val.1 ∈ lowField ∧ (embedCirclePoint p).val.2 ∈ lowField :=
  ⟨RingHom.mem_fieldRange.mpr ⟨p.val.1, rfl⟩, RingHom.mem_fieldRange.mpr ⟨p.val.2, rfl⟩⟩

theorem sampler_coords (t : CircleParam) (k : Fin 2) :
    (if k.val = 0 then circleSampleParameter0 t else circleSampleParameter1 t).val.1 ∈ lowField ∧
    (if k.val = 0 then circleSampleParameter0 t else circleSampleParameter1 t).val.2 ∈ lowField := by
  have h (p : AspisR0.ChordGeometry.Point QM31Exact) :
      (circleSampleParameterWith (embedCirclePoint p) t).val.1 ∈ lowField ∧
      (circleSampleParameterWith (embedCirclePoint p) t).val.2 ∈ lowField := by
    by_cases ht : t.im = 0
    · rw [circleSampleParameterWith_rejected _ _ ht]; exact embed_coords p
    · rw [circleSampleParameterWith_accepted _ _ ht]; exact embed_coords _
  fin_cases k
  · exact h _
  · exact h _

def circles (z0 z1 : WideExact) : Fin 2 → AspisR0.ChordGeometry.Point WideExact := fun i =>
  if i.val = 0 then circleSampleParameter0 (SelectedChallengeMap.rhoOf z0)
  else circleSampleParameter1 (SelectedChallengeMap.rhoOf z1)

theorem circles_coords (z0 z1 : WideExact) (k : Fin 2) :
    (circles z0 z1 k).val.1 ∈ lowField ∧ (circles z0 z1 k).val.2 ∈ lowField := by
  fin_cases k
  · exact sampler_coords _ 0
  · exact sampler_coords _ 1

theorem selected_mem (cs : List LowWide) (z0 z1 : WideExact) (j : Fin 7) (i : Fin 1024) :
    SelectedOpeningFunctionals.rows (cs.map Subtype.val) (circles z0 z1) j i ∈ lowField := by
  have ha (k : Fin 10) : SelectedOpeningFunctionals.alpha (cs.map Subtype.val) k ∈ lowField :=
    getD_mem lowField _ (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact (low_mem_iff _).mpr a.property) _
  unfold SelectedOpeningFunctionals.rows
  apply rawRows_mem lowField R0P.copyInactiveRows _ _ _
    (points_mem lowField _ ha) ?_ ?_ j i
  · intro r
    unfold libraWeight
    split_ifs
    · exact lowField.pow_mem (ha _) _
    · exact lowField.pow_mem (ha _) _
    · exact lowField.zero_mem
  · intro k r
    exact circle_mem _ _ (circles_coords z0 z1 k).1 (circles_coords z0 z1 k).2 _

def rows (cs : List LowWide) (z0 z1 : WideExact) : HonestOpeningClaims.Rows := fun j i =>
  ⟨SelectedOpeningFunctionals.rows (cs.map Subtype.val) (circles z0 z1) j i,
    (low_mem_iff _).mp (selected_mem cs z0 z1 j i)⟩

theorem functionals_read (cs : List LowWide) (z0 z1 : WideExact) :
    HonestOpeningClaims.F (rows cs z0 z1) =
      SelectedOpeningFunctionals.functionals (cs.map Subtype.val) (circles z0 z1) ∧
    HonestOpeningClaims.F0 (rows cs z0 z1) =
      SelectedOpeningFunctionals.rawBase (cs.map Subtype.val) (circles z0 z1) := ⟨rfl, rfl⟩

#print axioms getD_mem
#print axioms carry_mem
#print axioms points_mem
#print axioms tensor_mem
#print axioms rawRows_mem
#print axioms doubled_mem
#print axioms natural_mem
#print axioms circle_mem
#print axioms embed_coords
#print axioms sampler_coords
#print axioms circles_coords
#print axioms selected_mem
#print axioms functionals_read
end AspisRefine.HonestOpeningRows
