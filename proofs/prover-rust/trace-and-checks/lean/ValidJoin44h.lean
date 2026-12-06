import ValidJoin44d
import ValidJoin44f
import RecordJoin42

noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] actualTerminalPolynomial terminal40 encodeColumns42

theorem boolean_constant_coords44 {F : Type} [Field F] (r : Fin 1024) :
    ∀ i, i < 10 → (Polynomial.C ((PTOP.MaskValidity2.point (rowBits42 r) : List F).getD i 0)).eval 0 =
      if (r.val / 2 ^ (9-i)) % 2 = 0 then 0 else 1 := by
  intro i hi
  have hb := congrFun (PTOP.TraceReadGeometryP.point_coordinates
    (F := F) (rowBits42 r)) (⟨i, hi⟩ : Fin 10)
  rw [Polynomial.eval_C, hb]
  unfold R0P.Sumcheck.ofBool
  by_cases hh : (r.val / 2 ^ (9-i)) % 2 = 0 <;> simp [rowBits42, hh]

theorem claims_view44 {F : Type} [Field F] {n : ℕ}
    (dc : Column F n →ₗ[F] PTOP.ProtocolRecords.Vec F 56)
    (shift : Fin 2 → List F → List F) (columns : Columns F n) (pt : List F) :
    (traceClaims (row25 dc shift pt columns)).1 = PTOP.MaskValidity2.view shift columns pt := by
  unfold traceClaims row25 PTOP.MaskValidity2.view
  rfl

#print axioms boolean_constant_coords44
#print axioms claims_view44
end I3
