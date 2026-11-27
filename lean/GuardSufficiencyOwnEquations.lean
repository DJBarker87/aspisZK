import GuardSufficiencyFoldPivots
import Mathlib.LinearAlgebra.Dimension.Free

/-! Typed own slots and the terminal/H1 pivot block. This carrier describes
six K claims/endpoints for thirteen kept lanes, plus base M openings and
three K auxiliary openings per fibre. It is not yet the native slot decoder.
The terminal functional retains its actual coefficient-one D-extra pivot. -/
noncomputable section
namespace PTOP.GuardSufficiencyOwnEquations
open PTOP.ProtocolRecords PTOP.FoldCoset Module
variable {f K : Type*} [Field f] [Field K] [Algebra f K]
attribute [local instance] Classical.decEq

abbrev Own (f K : Type*) := (Fin 6 → Fin 13 → K) ×
  (Fin 22 → Fin 4 → ((Fin 10 → f) × (Fin 3 → K)))
abbrev Padding (K : Type*) := (Fin 6 → K) × (Fin 22 → Fin 4 → K)

def maskInputs : Own f K →ₗ[f] (Fin 3 → Fin 10 → K) where
  toFun x i j := x.1 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem neg_sub_smul (a : f) (u v : K) :
    -(a • u)-a • v = a • (-u-v) := by
  rw [smul_sub,smul_neg]

def terminalPadding (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K) :
    Own f K →ₗ[f] K × Padding K where
  toFun x := (-mask (maskInputs x)-x.1 3 12,
    (fun i => x.1 i 10),fun i s => (x.2 i s).2 0)
  map_add' x y := by
    apply Prod.ext
    · simp only [map_add,Pi.add_apply,Prod.fst_add,neg_add_rev]
      abel
    · rfl
  map_smul' a x := by
    apply Prod.ext
    · change -mask (maskInputs (a • x))-a • x.1 3 12 =
        a • (-mask (maskInputs x)-x.1 3 12)
      rw [map_smul,map_smul]
      exact neg_sub_smul a _ _
    · rfl

/-- Set H1's94 K cells freely and use the separate D-extra cell for terminal.
M claims are zero in this seed; no mask-weight invertibility is needed. -/
def ownSeed (t : K) (p : Padding K) : Own f K :=
  ((fun i j => if j=10 then p.1 i else if i=3 ∧ j=12 then -t else 0),
   (fun i s => (0,fun j => if j=0 then p.2 i s else 0)))

theorem seed_mask_zero (t : K) (p : Padding K) :
    maskInputs (ownSeed (f:=f) t p) = 0 := by
  funext i j
  have hj10 : (⟨j.val,by omega⟩ : Fin 13) ≠ 10 := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  have hi3 : (⟨i.val,by omega⟩ : Fin 6) ≠ 3 := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  simp only [maskInputs,LinearMap.coe_mk,AddHom.coe_mk,ownSeed,hj10,hi3,
    ite_false,false_and,Pi.zero_apply]

theorem terminalPadding_seed (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K)
    (t : K) (p : Padding K) : terminalPadding mask (ownSeed (f:=f) t p) = (t,p) := by
  apply Prod.ext
  · change -mask (maskInputs (ownSeed t p))-
      (if (12 : Fin 13)=10 then p.1 3 else if (3 : Fin 6)=3 ∧ (12 : Fin 13)=12 then -t else 0)=t
    rw [seed_mask_zero,map_zero]
    simp
  · apply Prod.ext
    · funext i
      change (ownSeed (f:=f) t p).1 i 10 = p.1 i
      simp only [ownSeed,ite_true]
    · funext i s
      change (if (0 : Fin 3)=0 then p.2 i s else 0) = p.2 i s
      simp only [ite_true]

theorem terminalPadding_onto (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K) :
    Function.Surjective (terminalPadding mask) := by
  rintro ⟨t,p⟩
  exact ⟨ownSeed t p,terminalPadding_seed mask t p⟩

theorem own_dimension [FiniteDimensional f K] (AddedTower : finrank f K=4) :
    finrank f (Own f K) = 2248 := by
  simp [Own,finrank_pi_fintype,AddedTower]

theorem terminalPadding_rank380 [FiniteDimensional f K] (AddedTower : finrank f K=4)
    (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K) :
    finrank f (terminalPadding mask).range = 380 := by
  rw [LinearMap.range_eq_top.mpr (terminalPadding_onto mask),finrank_top]
  simp [Padding,finrank_pi_fintype,AddedTower]

#print axioms neg_sub_smul
#print axioms seed_mask_zero
#print axioms terminalPadding_seed
#print axioms terminalPadding_onto
#print axioms own_dimension
#print axioms terminalPadding_rank380
end PTOP.GuardSufficiencyOwnEquations
