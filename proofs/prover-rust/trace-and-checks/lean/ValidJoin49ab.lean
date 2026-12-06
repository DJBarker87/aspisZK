import ValidJoin49aa
noncomputable section
namespace I3
open Classical Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
attribute [local irreducible] encodeColumns42 R0P.copyLinks


attribute [local irreducible] PTOP.EarlyRows.mle PTOP.MaskValidity2.view
attribute [local irreducible] evaluatedCopyRow44 copyPolyRow
attribute [local irreducible] PTOP.ConcreteSources2Pivot.bSource2
/-- Boolean point coordinates, symbolic in the polynomial evaluator. -/
theorem boolean_point_coords49 (point : Nat → Polynomial QM31Exact) (b : Fin 1024)
    (x : QM31Exact) (hp : ∀ i, i < 10 → (point i).eval x =
      if (b.val / 2^(9-i)) % 2 = 0 then 0 else 1) :
    ∀ i : Fin 10, (point i.val).eval x =
      (PTOP.MaskValidity2.point (rowBits42 b) : List QM31Exact).getD i.val 0 := by
  intro i
  exact (hp i.val i.isLt).trans ((boolean_constant_coords44 (F := QM31Exact) b i.val i.isLt).symm.trans Polynomial.eval_C)

theorem opening_view_eval49 {E : Type} [Field E]
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (added_shift49 : PublicShiftOn10_45 pub.shift) (T : Columns QM31Exact 10)
    (point : Nat → Polynomial QM31Exact) (b : Fin 1024) (x : QM31Exact)
    (hp : ∀ i, i < 10 → (point i).eval x = if (b.val / 2^(9-i)) % 2 = 0 then 0 else 1)
    (w : Fin 3) (l : Fin 16) :
    (selectedOpeningPolynomial (actualSelectedPolynomial (encodeColumns42 T)
      (fun i => point i.val)) w.val l.val).eval x =
    PTOP.MaskValidity2.view pub.shift T (PTOP.MaskValidity2.point (rowBits42 b)) w ⟨l.val,by omega⟩ := by
  unfold selectedOpeningPolynomial guardedPolynomial
  rw [if_pos l.isLt]
  unfold PTOP.MaskValidity2.view
  simp only [uLane, dif_pos l.isLt]
  exact selected_claim_encoding45 pub.shift added_shift49 T _ (by simp [PTOP.MaskValidity2.point])
    point x (boolean_point_coords49 point b x hp) w ⟨l.val,by omega⟩


#print axioms boolean_point_coords49
#print axioms opening_view_eval49
end I3
