import SpecAttemptPivot

/-! Pure projection core isolated from canonical source and packed slot maps. -/
noncomputable section
namespace PTOP.GuardSufficiencyColumnProjection
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
variable {K E Ch : Type} [Field K] [Field E]

theorem column_late (pivot : Fin 10 → Bool)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (C : Columns K 10) :
    (PTOP.LateRowsPivot.columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C).2 =
    PTOP.LateRowsPivot.lateMap c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy C := by
  unfold PTOP.LateRowsPivot.columnRecord
  rfl

theorem column_claims (pivot : Fin 10 → Bool)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (C : Columns K 10) :
    (PTOP.LateRowsPivot.columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C).1.2.2 =
    row25 (extraCoefficients c.order c.first) c.shift (List.ofFn c.alpha) C := by
  unfold PTOP.LateRowsPivot.columnRecord
  rfl

#print axioms column_late
#print axioms column_claims
end PTOP.GuardSufficiencyColumnProjection
