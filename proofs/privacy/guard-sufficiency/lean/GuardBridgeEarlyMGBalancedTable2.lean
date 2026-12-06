import GuardBridgeEarlyMGBalancedRounds2
import GuardBridgeEarlyMGTable

/-! Fixed-table balanced M/G round formulas. These formulas do not identify
issued native weights or the emitted field reader. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyMGBalancedTable2
open PTOP.EarlyRows PTOP.GuardBridgeEarlyDelta2
open PTOP.LateRowsPivot PTOP.GuardBridgeEarlyWeightTable
open PTOP.GuardBridgeEarlyMGBalancedRounds2 PTOP.GuardBridgeEarlyMGTable
open PTOP.GuardBridgeEarlySuffix2 PTOP.GuardBridgeEarlySplit
open PTOP.GuardBridgeEarlyMGRound PTOP.GuardBridgeEarlyPolynomialCore
variable {F : Type*} [Field F]

def tableWire (scalar : Fin 10 → F) (tower constant : F) (exponent : Nat)
    (row : Fin 10 → Bool) (v : F) (alpha : Fin 10 → F) (i : Fin 10) :=
  coeffWire (roundPolynomial
    (rowWeight (fun k : Fin i.val => row ⟨k.val,by omega⟩)
      ((List.ofFn alpha).take i.val)*tower*v)
    (linearForm (fun k : Fin i.val => scalar ⟨k.val,by omega⟩)
      ((List.ofFn alpha).take i.val)+
      linearForm (fun k : Fin (10-1-i.val) => scalar ⟨i.val+1+k.val,by omega⟩)
        (booleanPoint (fun k : Fin (10-1-i.val) => row ⟨i.val+1+k.val,by omega⟩)))
    (scalar i) constant exponent (row i))

theorem m_balanced_round (tower : Fin 4 → F) (j : Fin 10)
    (pivot row : Fin 10 → Bool) (I : Finset (Fin 10 → Bool))
    (AddedDirectionNonpivot : row ≠ pivot) (v : F) (alpha : Fin 10 → F)
    (i : Fin 10) (dc : Column F 10 →ₗ[F] (Fin 56 → F))
    (nodes : Fin 28 → F) (AddedNodesInjective : Function.Injective nodes) :
    honestRounds (canonicalEncode nodes) 10 alpha
      (linearOracle (weights tower) dc
        (balanceColumnsAt pivot I (Pi.single (mLane j) (Pi.single row v)))) i =
    tableWire (sourceScalar 0) (mTower tower j) 0 (mExponent j) row v alpha i -
      if row ∈ I then tableWire (sourceScalar 0) (mTower tower j) 0 (mExponent j) pivot v alpha i else 0 := by
  rw [balanced_rounds _ _ _ _ _ _ _ _ AddedDirectionNonpivot]
  simp only [Pi.sub_apply, Pi.zero_apply]
  split <;> simp_all only [m_round, tableWire, Pi.zero_apply]

theorem g_balanced_round (tower : Fin 4 → F)
    (pivot row : Fin 10 → Bool) (I : Finset (Fin 10 → Bool))
    (AddedDirectionNonpivot : row ≠ pivot) (v : F) (alpha : Fin 10 → F)
    (i : Fin 10) (dc : Column F 10 →ₗ[F] (Fin 56 → F))
    (nodes : Fin 28 → F) (AddedNodesInjective : Function.Injective nodes) :
    honestRounds (canonicalEncode nodes) 10 alpha
      (linearOracle (weights tower) dc
        (balanceColumnsAt pivot I (Pi.single 27 (Pi.single row v)))) i =
    tableWire (sourceScalar 16) 1 1 26 row v alpha i -
      if row ∈ I then tableWire (sourceScalar 16) 1 1 26 pivot v alpha i else 0 := by
  rw [balanced_rounds _ _ _ _ _ _ _ _ AddedDirectionNonpivot]
  simp only [Pi.sub_apply, Pi.zero_apply]
  split <;> simp_all only [g_round, tableWire, Pi.zero_apply]

#print axioms m_balanced_round
#print axioms g_balanced_round
end PTOP.GuardBridgeEarlyMGBalancedTable2
