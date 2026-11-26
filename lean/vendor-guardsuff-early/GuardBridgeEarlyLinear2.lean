import GuardBridgeEarlyDActual2

/-! Scalar linearity and unit-cell expansion of the ACTUAL early source map.
This extends delta-source calculations without assuming a polynomial or
coverage dictionary for arbitrary columns. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyLinear2
open PTOP.EarlyRows PTOP.LateRowsPivot
open scoped BigOperators
variable {F : Type*} [Field F] {n : Nat}

theorem linearOracle_smul (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] (Fin 56 → F)) (a : F) (C : Columns F n) :
    linearOracle w dc (a • C)=a • linearOracle w dc C := by
  funext x
  change maskL w x (a • C)+extraL dc _ _ (a • C 28)=
    a*(maskL w x C+extraL dc _ _ (C 28))
  rw [map_smul,map_smul]
  simp [smul_eq_mul,mul_add]

theorem row14_smul (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] (Fin 56 → F)) (a : F) (C : Columns F n) :
    row14 w dc (a • C)=a • row14 w dc C := by
  change cube n (linearOracle w dc (a • C))=a*cube n (linearOracle w dc C)
  rw [linearOracle_smul]
  exact cube_mul n a _

theorem honestRounds_smul (encode : (F → F) →ₗ[F] Wire F) (n : Nat)
    (alpha : Fin n → F) (a : F) (O : List F → F) :
    honestRounds encode n alpha (a • O)=a • honestRounds encode n alpha O := by
  induction n generalizing O with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change encode (fun X => cube n (fun s => a*O (X::s))) = _
      simp_rw [cube_mul]
      exact encode.map_smul a _
    · change honestRounds encode n (fun i => alpha i.succ)
        (fun s => a*O (alpha 0::s)) j = _
      exact congrFun (ih _ _) j

theorem aColumns_smul (a : F) (C : Columns F n) : aColumns (a • C)=a • aColumns C := by
  funext l row
  by_cases h : aLane l <;> simp [aColumns,h]

theorem EFun_smul (encode : (F → F) →ₗ[F] Wire F) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (dc : Column F n →ₗ[F] (Fin 56 → F))
    (a : F) (C : Columns F n) :
    EFun encode alpha w dc (a • C)=a • EFun encode alpha w dc C := by
  unfold EFun
  rw [aColumns_smul,row14_smul,linearOracle_smul,honestRounds_smul]
  rfl

def earlyLinear (encode : (F → F) →ₗ[F] Wire F) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (dc : Column F n →ₗ[F] (Fin 56 → F)) :
    Columns F n →ₗ[F] Chart F n where
  toFun := earlyE encode alpha w dc
  map_add' := (earlyE encode alpha w dc).map_add
  map_smul' := EFun_smul encode alpha w dc

def balanceLinear (pivot : Fin n → Bool) (I : Finset (Fin n → Bool)) :
    Columns F n →ₗ[F] Columns F n where
  toFun := balanceColumnsAt pivot I
  map_add' := (balanceColumnsAt pivot I).map_add
  map_smul' a C := by
    funext l
    simpa [balanceColumnsAt] using (balancedAt pivot I).map_smul a (C l)

theorem columns_expansion (C : Columns F n) :
    C = ∑ l : Fin 29, ∑ row : Fin n → Bool,
      C l row • Pi.single l (Pi.single row (1 : F)) := by
  classical
  funext l row
  simp [Finset.sum_apply,Pi.single_apply,ite_apply]

/-- Exact unit-cell expansion of the balanced actual early map. There is
no supplied equality of maps, basis-image premise or native dictionary. -/
theorem balancedEarly_expansion (encode : (F → F) →ₗ[F] Wire F) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (dc : Column F n →ₗ[F] (Fin 56 → F))
    (pivot : Fin n → Bool) (I : Finset (Fin n → Bool)) (C : Columns F n) :
    earlyE encode alpha w dc (balanceColumnsAt pivot I C) =
      ∑ l : Fin 29, ∑ row : Fin n → Bool, C l row •
        earlyE encode alpha w dc
          (balanceColumnsAt pivot I (Pi.single l (Pi.single row (1 : F)))) := by
  let L := (earlyLinear encode alpha w dc).comp (balanceLinear pivot I)
  change L C = ∑ l : Fin 29, ∑ row : Fin n → Bool,
    C l row • L (Pi.single l (Pi.single row (1 : F)))
  conv_lhs => rw [columns_expansion C]
  simp only [map_sum,map_smul]

#print axioms linearOracle_smul
#print axioms row14_smul
#print axioms honestRounds_smul
#print axioms EFun_smul
#print axioms columns_expansion
#print axioms balancedEarly_expansion
end PTOP.GuardBridgeEarlyLinear2
