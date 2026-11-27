import AspisFirstCircleRearrangement
import AspisFirstSigned
import AspisFirstCoefficientsStep

open scoped BigOperators
namespace AspisRefine
open AspisV8R15.ExactTowerBase

/-- Canonical tower inclusion, with its ring laws supplied by the actual
algebra maps. This carries no source execution or fold conclusion. -/
noncomputable def firstBaseHom : M31Exact →+* QM31Exact :=
  (algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact)

theorem first_signed_map {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (a b c d : R) (k : Fin 4) :
    f (firstSigned a b c d k) = firstSigned (f a) (f b) (f c) (f d) k := by
  fin_cases k <;> simp [firstSigned]

theorem first_signed_weighted_sum {E I : Type} [CommRing E] (s : Finset I)
    (w : I → E) (v : I → Fin 4 → E) (k : Fin 4) :
    firstSigned (∑ i ∈ s, w i*v i 0) (∑ i ∈ s, w i*v i 1)
      (∑ i ∈ s, w i*v i 2) (∑ i ∈ s, w i*v i 3) k =
      ∑ i ∈ s, w i*firstSigned (v i 0) (v i 1) (v i 2) (v i 3) k := by
  classical
  induction s using Finset.induction_on with
  | empty => fin_cases k <;> simp [firstSigned]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    fin_cases k <;> simp only [firstSigned,Fin.reduceFinMk] <;> ring

noncomputable def firstRadixWeight {E : Type} [Field E] (p x y : E) (k : Fin 4) : E :=
  p/4 * match k.val with
    | 0 => 1 | 1 => y⁻¹ | 2 => x⁻¹ | _ => x⁻¹*y⁻¹

/-- The actual circle coefficient expression embeds into exactly the four
radix decoder weights, including the inverse product. -/
theorem first_circle_weight_map (f : QM31Exact →+* AspisWideTower.WideExact)
    (p : QM31Exact) (x y : M31Exact) (k : Fin 4) :
    f (firstCircle p x⁻¹ y⁻¹ k) =
      firstRadixWeight (f p) (f (firstBase x)) (f (firstBase y)) k := by
  fin_cases k <;> simp [firstCircle,firstRadixWeight,firstBase,map_div₀,map_inv₀,map_ofNat]

/-- Move the source cubic through the query sum and identify each query's
four signed channels with the unchanged radix-four model decoder. -/
theorem first_radix_cubic_sum {E I : Type} [Field E] (s : Finset I)
    (alpha : E) (p x y : I → E) (v : I → Fin 4 → E) :
    firstCubic alpha
      (∑ i ∈ s, firstRadixWeight (p i) (x i) (y i) 0 * firstSigned (v i 0) (v i 1) (v i 2) (v i 3) 0)
      (∑ i ∈ s, firstRadixWeight (p i) (x i) (y i) 1 * firstSigned (v i 0) (v i 1) (v i 2) (v i 3) 1)
      (∑ i ∈ s, firstRadixWeight (p i) (x i) (y i) 2 * firstSigned (v i 0) (v i 1) (v i 2) (v i 3) 2)
      (∑ i ∈ s, firstRadixWeight (p i) (x i) (y i) 3 * firstSigned (v i 0) (v i 1) (v i 2) (v i 3) 3) =
      ∑ i ∈ s, p i * AspisV5ComponentCConcreteFoldLinearity.coefficientFoldValue alpha
        (AspisV5FriConcreteEncoderCommutation.radix4Decode (2*y i)⁻¹ (-(2*y i)⁻¹) (2*x i)⁻¹
          ![v i 0,v i 1,v i 2,v i 3]) := by
  have h := first_cubic_sum s alpha (fun _ => 1) (fun i k =>
    firstRadixWeight (p i) (x i) (y i) k * firstSigned (v i 0) (v i 1) (v i 2) (v i 3) k)
  simp only [one_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  refine Eq.trans ?_ (first_circle_rearrangement alpha (p i) (x i) (y i)
    (v i 0) (v i 1) (v i 2) (v i 3))
  simp only [firstRadixWeight,firstSigned,
    show (0 : Fin 4).val = 0 from rfl,show (1 : Fin 4).val = 1 from rfl,
    show (2 : Fin 4).val = 2 from rfl,show (3 : Fin 4).val = 3 from rfl,mul_one]
  unfold firstCubic
  ring

#print axioms first_signed_map
#print axioms first_signed_weighted_sum
#print axioms first_circle_weight_map
#print axioms first_radix_cubic_sum
end AspisRefine
