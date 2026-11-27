import AspisHonestPolynomialCodec
import R1SelectedOpeningClaims
import R1RawFunctionalWeights
import R1FunctionalWeights

/-! Forward honest opening values from low-field coefficient and weight data.
The seven raw weight rows are data, not claims or check hypotheses. Their
identification with the selected transcript functionals is a later join. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningClaims
open AspisR1 AspisWideTower SemanticCoefficientCodec
open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev Coeffs := Fin 29 → Fin 1024 → LowWide
abbrev Rows := Fin 7 → Fin 1024 → LowWide

def tuple (m : Coeffs) : Fin 29 → Fin 1024 → WideExact := fun l i => (m l i).val

def raw (r : Rows) : Fin 7 → Fin 1024 → WideExact := fun j i => (r j i).val

def F (r : Rows) : Fin 6 → (Fin 1024 → WideExact) →ₗ[WideExact] WideExact := RawFunctionalWeights.rawFunctionals (RingHom.id WideExact) (raw r)
def F0 (r : Rows) : (Fin 1024 → WideExact) →ₗ[WideExact] WideExact := RawFunctionalWeights.rawBaseFunctional (RingHom.id WideExact) (raw r)

def lowDot {n : Nat} (a b : Fin n → LowWide) : LowWide :=
  ⟨∑ i : Fin n, (a i).val * (b i).val, by
    apply (HonestPolynomialCodec.low_mem_iff _).mp
    apply HonestPolynomialCodec.lowField.sum_mem
    intro i _
    exact HonestPolynomialCodec.lowField.mul_mem
      ((HonestPolynomialCodec.low_mem_iff _).mpr (a i).property)
      ((HonestPolynomialCodec.low_mem_iff _).mpr (b i).property)⟩

theorem lowDot_read {n : Nat} (a b : Fin n → LowWide) :
    (lowDot a b).val = RawFunctionalWeights.rowMap (RingHom.id WideExact)
      (fun i => (b i).val) (fun i => (a i).val) := rfl

def value (m : Coeffs) (r : Rows) (j : Fin 6) (l : Fin 29) : LowWide :=
  lowDot (m l) (r ⟨j.val+1, by omega⟩)

theorem value_read (m : Coeffs) (r : Rows) (j : Fin 6) (l : Fin 29) :
    (value m r j l).val = F r j (tuple m l) := by
  unfold value F RawFunctionalWeights.rawFunctionals raw tuple
  exact lowDot_read (m l) (r ⟨j.val+1, by omega⟩)

attribute [local irreducible] F F0 tuple raw lowDot

def row25 (m : Coeffs) (r : Rows) : CircleRecordCodec.Payload 0 := fun i =>
  value m r ⟨i.val / 29, by have := i.isLt; change i.val < 116 at this; omega⟩
    ⟨i.val % 29, Nat.mod_lt _ (by omega)⟩

def row26 (m : Coeffs) (r : Rows) : CircleRecordCodec.Payload 1 := value m r 4

def row27 (m : Coeffs) (r : Rows) : OpeningRecordCodec.Payload .gamma := value m r 5

theorem point_read (m : Coeffs) (r : Rows) (j : Fin 3) (l : Fin 29) :
    CircleRecordCodec.pointClaims (row25 m r) j l = value m r ⟨j.val, by omega⟩ l := by
  unfold CircleRecordCodec.pointClaims row25
  congr 1 <;> apply Fin.ext <;> dsimp
  · have := l.isLt; omega
  · have := l.isLt; omega

theorem extra_read (m : Coeffs) (r : Rows) (l : Fin 29) :
    CircleRecordCodec.extra (row25 m r) l = value m r 3 l := by
  unfold CircleRecordCodec.extra row25
  congr 1 <;> apply Fin.ext <;> dsimp
  · have := l.isLt; omega
  · have := l.isLt; omega

theorem Y_read (m : Coeffs) (r : Rows) (j : Fin 6) (l : Fin 29) :
    SelectedOpeningClaims.Y (row25 m r) (row26 m r) (row27 m r) j l =
      F r j (tuple m l) := by
  fin_cases j
  · change (CircleRecordCodec.pointClaims (row25 m r) 0 l).val = _
    rw [point_read]; exact value_read m r 0 l
  · change (CircleRecordCodec.pointClaims (row25 m r) 1 l).val = _
    rw [point_read]; exact value_read m r 1 l
  · change (CircleRecordCodec.pointClaims (row25 m r) 2 l).val = _
    rw [point_read]; exact value_read m r 2 l
  · rw [SelectedOpeningClaims.Y_extra, extra_read]; exact value_read m r 3 l
  · exact value_read m r 4 l
  · exact value_read m r 5 l

def batch (m : Coeffs) (gamma : WideExact) := JointFunctionalBinding.batch gamma (tuple m)

def row28 (m : Coeffs) (r : Rows) (gamma : WideExact) : OpeningRecordCodec.Payload .kappa :=
  F0 r (batch m gamma)

theorem functional_claim {K : Type} [Field K] [Fintype K] [DecidableEq K] (m : Fin 29 → Fin 1024 → K)
    (f : Fin 6 → (Fin 1024 → K) →ₗ[K] K) (f0 : (Fin 1024 → K) →ₗ[K] K)
    (gamma kappa : K) :
    JointFunctionalBinding.claimedValue (fun j l => f j (m l))
      (f0 (JointFunctionalBinding.batch gamma m)) gamma kappa =
      RoundPairing.dot (JointFunctionalBinding.batch gamma m)
        (FunctionalWeights.weights f f0 kappa) := by
  rw [FunctionalWeights.dot_weights]
  unfold JointFunctionalBinding.claimedValue
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [JointFunctionalBinding.linear_batch]

theorem claimed_dot (m : Coeffs) (r : Rows) (gamma kappa : WideExact) :
    JointFunctionalBinding.claimedValue
      (SelectedOpeningClaims.Y (row25 m r) (row26 m r) (row27 m r))
      (row28 m r gamma) gamma kappa =
      RoundPairing.dot (batch m gamma) (FunctionalWeights.weights (F r) (F0 r) kappa) := by
  have hy : SelectedOpeningClaims.Y (row25 m r) (row26 m r) (row27 m r) =
      fun j l => F r j (tuple m l) := funext (fun j => funext (Y_read m r j))
  rw [hy]
  exact functional_claim (tuple m) (F r) (F0 r) gamma kappa

#print axioms lowDot_read
#print axioms value_read
#print axioms point_read
#print axioms extra_read
#print axioms Y_read
#print axioms functional_claim
#print axioms claimed_dot
end AspisRefine.HonestOpeningClaims
