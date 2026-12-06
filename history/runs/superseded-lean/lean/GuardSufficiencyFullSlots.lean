import GuardSufficiencyFoldEntries
import GuardSufficiencyOwnEquations
import LateRowsPivot

/-! Literal embedding of the typed own/shared record in the existing Full
specification. Trace cells and the erased early head are zero. Field towers
are inputs here; their identification with the native limb representation
is not asserted. -/
noncomputable section
set_option synthInstance.maxSize 4096
open scoped BigOperators
namespace PTOP.GuardSufficiencyFullSlots
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.GuardSufficiencyOwnEquations
open PTOP.GuardSufficiencySharedEquations PTOP.GuardSufficiencyFoldEntries
variable {f K E : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E]

/-- Extend thirteen kept lanes by zero in the sixteen trace lanes. -/
def kept (v : Fin 13 → K) (l : Fin 29) : K :=
  if h : 16 ≤ l.val then v ⟨l.val-16,by omega⟩ else 0

def original (x : (Fin 10 → f) × (Fin 3 → K)) (l : Fin 29) : K :=
  if h : 16 ≤ l.val ∧ l.val < 26 then algebraMap f K (x.1 ⟨l.val-16,by omega⟩)
  else if h : 26 ≤ l.val then x.2 ⟨l.val-26,by omega⟩ else 0

theorem kept_add (u v : Fin 13 → K) : kept (u+v) = kept u+kept v := by
  funext l
  by_cases h : 16 ≤ l.val <;> simp [kept,h]

theorem original_add (x y : (Fin 10 → f) × (Fin 3 → K)) :
    original (x+y) = original x+original y := by
  funext l
  by_cases h : 16 ≤ l.val ∧ l.val < 26 <;>
    by_cases h2 : 26 ≤ l.val <;> simp [original,h,h2]

def ownFull : Own f K →ₗ[f] Full K E 10 64 22 where
  toFun x := ((0,0,(fun p => kept (x.1 ⟨p.val,by omega⟩),kept (x.1 3))),
    (fun p => kept (x.1 ⟨4+p.val,by omega⟩)),0,
    (fun q s => original (x.2 q s)),0)
  map_add' x y := by
    ext <;> simp [kept,original,map_add] <;> split_ifs <;> simp_all
  map_smul' a x := by
    ext <;> simp [kept,original,Algebra.smul_def,map_mul,apply_ite]

def sharedFull : Shared E →ₗ[f] Full K E 10 64 22 where
  toFun x := (0,0,x.1,0,x.2)
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp

variable [Algebra K E] [IsScalarTower f K E]

/-- The existing additive slotsMap respects the base scalars in this tower. -/
def slotsLinear (gamma : E) : Full K E 10 64 22 →ₗ[f] FoldSlots E 64 22 where
  toFun := slotsMap (algebraMap K E) gamma
  map_add' := map_add (slotsMap (algebraMap K E) gamma)
  map_smul' a x := by
    apply Prod.ext
    · funext i
      fin_cases i <;>
        simp [slotsMap,preparedParts,Algebra.smul_def,map_mul,
          ← IsScalarTower.algebraMap_apply f K E,Finset.mul_sum,mul_left_comm]
    · ext <;>
        simp [slotsMap,Algebra.smul_def,map_mul,
          ← IsScalarTower.algebraMap_apply f K E,Finset.mul_sum,mul_left_comm]

def ownSlots (gamma : E) : Own f K →ₗ[f] FoldSlots E 64 22 :=
  (slotsLinear gamma).comp ownFull

theorem shared_slots (gamma : E) (x : Shared E) :
    slotsMap (algebraMap K E) gamma (sharedFull (f:=f) (K:=K) x) = sharedSlots x := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [sharedFull,slotsMap,preparedParts,sharedSlots]
  · ext <;> simp [sharedFull,slotsMap,sharedSlots]

/-- The actual specified fold slots split into the previously attached shared
block and the now-explicit own contribution. -/
theorem full_slots (gamma : E) (o : Own f K) (s : Shared E) :
    slotsMap (algebraMap K E) gamma (ownFull (E:=E) o+sharedFull (f:=f) (K:=K) s) =
      ownSlots gamma o+sharedSlots s := by
  rw [map_add,shared_slots]
  rfl

theorem own_claim (x : Own f K) (p : Fin 3) (j : Fin 13) :
    (ownFull (E:=E) x).1.2.2.1 p ⟨16+j.val,by omega⟩ =
      x.1 ⟨p.val,by omega⟩ j := by
  simp [ownFull,kept]

theorem own_extra (x : Own f K) (j : Fin 13) :
    (ownFull (E:=E) x).1.2.2.2 ⟨16+j.val,by omega⟩ = x.1 3 j := by
  simp [ownFull,kept]

#print axioms full_slots
#print axioms shared_slots
#print axioms own_claim
#print axioms own_extra
end PTOP.GuardSufficiencyFullSlots
