import GuardBridgeEarlyMGIndexed8

/-! Fixed-table M/G unit-cell producer. The M tower index, exponent table
and G constant are explicit. This authored weight table is not identified
with an arbitrary public c.w or an emitted field reader. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyMGTable
open PTOP.EarlyRows PTOP.GuardBridgeEarlyDelta2
open PTOP.GuardBridgeEarlySuffix2 PTOP.GuardBridgeEarlySplit
open PTOP.GuardBridgeEarlyMGRound PTOP.GuardBridgeEarlyMGActual3
open PTOP.GuardBridgeEarlyMGIndexed8 PTOP.GuardBridgeEarlyWeightTable
open PTOP.GuardBridgeEarlyPolynomialCore
variable {F : Type*} [Field F]

def mLane (j : Fin 10) : Fin 29 := ⟨16+j.val,by omega⟩

def mTower (tower : Fin 4 → F) (j : Fin 10) : F :=
  tower ⟨j.val%4,Nat.mod_lt _ (by decide)⟩

def mWeight (tower : Fin 4 → F) (j : Fin 10) : List F → F :=
  weightPower (sourceScalar 0) (mTower tower j) 0 (mExponent j)

def gWeight : List F → F := weightPower (sourceScalar 16) 1 1 26

/-- Only M/G are populated; other lanes are irrelevant on these unit cells. -/
def weights (tower : Fin 4 → F) (lane : Fin 29) : List F → F :=
  if h : 16 ≤ lane.val ∧ lane.val<26 then
    mWeight tower ⟨lane.val-16,by omega⟩
  else if lane.val=27 then gWeight else fun _ => 0

theorem weights_m (tower : Fin 4 → F) (j : Fin 10) :
    weights tower (mLane j)=mWeight tower j := by
  have h : 16 ≤ (mLane j).val ∧ (mLane j).val<26 := by
    dsimp [mLane]; omega
  simp only [weights,dif_pos h]
  congr 1
  apply Fin.ext
  simp [mLane]

theorem weights_g (tower : Fin 4 → F) : weights tower 27=(gWeight : List F → F) := by
  simp [weights]

/-- Delta oracles depend only on the weight of their selected lane. -/
theorem linearOracle_local {n : Nat} (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] (Fin 56 → F)) (lane : Fin 29)
    (row : Fin n → Bool) (v : F) :
    linearOracle w dc (Pi.single lane (Pi.single row v)) =
      linearOracle (fun _ => w lane) dc (Pi.single lane (Pi.single row v)) := by
  funext x
  simp only [linearOracle,mask_single]

theorem m_initial (tower : Fin 4 → F) (j : Fin 10) (row : Fin 10 → Bool)
    (v : F) (dc : Column F 10 →ₗ[F] (Fin 56 → F)) :
    row14 (weights tower) dc (Pi.single (mLane j) (Pi.single row v)) =
      mTower tower j*(linearForm (sourceScalar 0) (booleanPoint row))^(mExponent j)*v := by
  have hn : mLane j≠28 := by intro h; have := congrArg Fin.val h; dsimp [mLane] at this; omega
  rw [row14_single_nonD _ dc _ hn,weights_m]
  simp [mWeight,weightPower,mul_assoc]

theorem g_initial (tower : Fin 4 → F) (row : Fin 10 → Bool)
    (v : F) (dc : Column F 10 →ₗ[F] (Fin 56 → F)) :
    row14 (weights tower) dc (Pi.single 27 (Pi.single row v)) =
      ((linearForm (sourceScalar 16) (booleanPoint row))^26+1)*v := by
  rw [row14_single_nonD _ dc 27 (by decide),weights_g]
  simp [gWeight,weightPower]

theorem m_round (tower : Fin 4 → F) (j : Fin 10) (row : Fin 10 → Bool)
    (v : F) (alpha : Fin 10 → F) (i : Fin 10)
    (dc : Column F 10 →ₗ[F] (Fin 56 → F)) (nodes : Fin 28 → F)
    (AddedNodesInjective : Function.Injective nodes) :
    honestRounds (canonicalEncode nodes) 10 alpha
      (linearOracle (weights tower) dc (Pi.single (mLane j) (Pi.single row v))) i =
    coeffWire (roundPolynomial
      (rowWeight (fun k : Fin i.val => row ⟨k.val,by omega⟩)
        ((List.ofFn alpha).take i.val)*mTower tower j*v)
      (linearForm (fun k : Fin i.val => sourceScalar (F:=F) 0 ⟨k.val,by omega⟩)
        ((List.ofFn alpha).take i.val)+
        linearForm (fun k : Fin (10-1-i.val) => sourceScalar (F:=F) 0 ⟨i.val+1+k.val,by omega⟩)
          (booleanPoint (fun k : Fin (10-1-i.val) => row ⟨i.val+1+k.val,by omega⟩)))
      (sourceScalar 0 i) 0 (mExponent j) (row i)) := by
  rw [linearOracle_local,weights_m]
  exact honestDelta_at row (sourceScalar 0) (mTower tower j) 0 v (mExponent j)
    alpha i (mLane j) dc nodes AddedNodesInjective
    (by intro h; have := congrArg Fin.val h; dsimp [mLane] at this; omega)
    (mExponent_bound j)

theorem g_round (tower : Fin 4 → F) (row : Fin 10 → Bool)
    (v : F) (alpha : Fin 10 → F) (i : Fin 10)
    (dc : Column F 10 →ₗ[F] (Fin 56 → F)) (nodes : Fin 28 → F)
    (AddedNodesInjective : Function.Injective nodes) :
    honestRounds (canonicalEncode nodes) 10 alpha
      (linearOracle (weights tower) dc (Pi.single 27 (Pi.single row v))) i =
    coeffWire (roundPolynomial
      (rowWeight (fun k : Fin i.val => row ⟨k.val,by omega⟩)
        ((List.ofFn alpha).take i.val)*1*v)
      (linearForm (fun k : Fin i.val => sourceScalar (F:=F) 16 ⟨k.val,by omega⟩)
        ((List.ofFn alpha).take i.val)+
        linearForm (fun k : Fin (10-1-i.val) => sourceScalar (F:=F) 16 ⟨i.val+1+k.val,by omega⟩)
          (booleanPoint (fun k : Fin (10-1-i.val) => row ⟨i.val+1+k.val,by omega⟩)))
      (sourceScalar 16 i) 1 26 (row i)) := by
  rw [linearOracle_local,weights_g]
  exact honestDelta_at row (sourceScalar 16) 1 1 v 26 alpha i 27 dc nodes
    AddedNodesInjective (by decide) (by omega)

#print axioms weights_m
#print axioms weights_g
#print axioms linearOracle_local
#print axioms m_initial
#print axioms g_initial
#print axioms m_round
#print axioms g_round
end PTOP.GuardBridgeEarlyMGTable
