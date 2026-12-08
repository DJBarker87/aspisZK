import R2LAttemptCEarlyRecord

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

theorem successor_carry_congr {F : Type*} [CommMonoid F] (x y : Nat → F)
    (h : ∀ i, i < 10 → x i=y i) (c : Nat) : successorCarry x c=successorCarry y c := by
  apply Finset.prod_congr rfl
  intro i hi
  exact h i (Finset.mem_Ico.mp hi).2

theorem statement_point_congr {F : Type*} [CommRing F] (x y : Nat → F)
    (h : ∀ i, i < 10 → x i=y i) (kind i : Nat) (hi : i < 10) :
    statementPointValue x kind i=statementPointValue y kind i := by
  simp only [statementPointValue,successorCoordinate,h i hi,successor_carry_congr x y h]

/-- The native point array is precisely the model claim-point list at the
issued successor/xor12 shifts. The return premise is supplied by construction. -/
theorem statement_points_model (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha)
    (points : Array (Array K 10#usize) 3#usize)
    (returned : aspis_core.state_only_prefix.r0.statement_points alpha=ok points) :
    (∀ k, k < 3 → ValuePointCanonical points.val[k]!) ∧
      ∀ k : Fin 3, decodedPoint points.val[k.val]! =
        PTOP.EarlyRows.claimPoints earlyShift (decodedPoint alpha) k := by
  obtain ⟨actual,ha,cp,decoded⟩ := statement_points_decoded platform alpha ca
  have same : actual=points := Result.ok.injEq.mp (ha.symm.trans returned)
  subst actual
  refine ⟨cp,?_⟩
  let p : Nat → FieldInstance54.QM31 := fun j => iota (absQM31 alpha.val[j]!)
  have input (j : Nat) (hj : j < 10) : (decodedPoint alpha).getD j 0=p j :=
    ofFn_getD_core (fun i : Fin 10 => iota (absQM31 alpha.val[i.val]!)) ⟨j,hj⟩
  have shiftValue (k : Fin 3) :
      PTOP.EarlyRows.claimPoints earlyShift (decodedPoint alpha) k =
        List.ofFn (fun i : Fin 10 => statementPointValue p k.val i.val) := by
    fin_cases k
    · rfl
    · change List.ofFn (fun i : Fin 10 => statementPointValue
        (fun j => (decodedPoint alpha).getD j 0) 1 i.val) = _
      apply congrArg List.ofFn
      funext i
      exact statement_point_congr _ p input 1 i.val i.isLt
    · change List.ofFn (fun i : Fin 10 => statementPointValue
        (fun j => (decodedPoint alpha).getD j 0) 2 i.val) = _
      apply congrArg List.ofFn
      funext i
      exact statement_point_congr _ p input 2 i.val i.isLt
  intro k
  rw [shiftValue k]
  apply congrArg List.ofFn
  funext i
  exact decoded k i

#print axioms successor_carry_congr
#print axioms statement_point_congr
#print axioms statement_points_model
end PTOP.R2L.C
end
