import PublicAttemptSampler

/-! The actual field support enforces equality at repeated original and folded
opening positions. No source witness, successful rank certificate or geometry
premise is needed to extract these equations from support membership. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.FoldCoset PTOP.EndRecord
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {F E Ch : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  {n m nq : Nat} (pivot : Fin n → Bool) (base : Subfield F)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (c : PTOP.SpecAttempt.Public F E Ch n m nq)
  (y : ↥(supportT pivot base terminal c))

/-- Equality constraints of supportT apply to the reconstructed whole record. -/
theorem support_repeat_zero :
    repeatV c.cx c.cy (injectU y.val.1.val + y.val.2.2) = 0 := by
  have he := (mem_supportT pivot base terminal c y.val).mp y.property
  have hr := congrArg (fun z => z.1.2.1.2.2.2) he
  change repeatV c.cx c.cy y.val.2.2 =
    -(repeatV c.cx c.cy (injectU y.val.1.val)) at hr
  rw [map_add, hr, add_neg_cancel]

theorem support_fold_zero :
    foldResidual c.embedding c.gamma (weights pivot c) c.alpha0 c.alpha1 c.kappa
      c.queries c.cx c.cy c.lx c.ly (injectU y.val.1.val + y.val.2.2) = 0 := by
  have he := (mem_supportT pivot base terminal c y.val).mp y.property
  have hf := congrArg (fun z => z.1.2.2) he
  change foldResidual c.embedding c.gamma (weights pivot c) c.alpha0 c.alpha1 c.kappa
      c.queries c.cx c.cy c.lx c.ly y.val.2.2 =
    -(foldResidual c.embedding c.gamma (weights pivot c) c.alpha0 c.alpha1 c.kappa
      c.queries c.cx c.cy c.lx c.ly (injectU y.val.1.val)) at hf
  rw [map_add, hf, add_neg_cancel]

theorem support_originals_eq (i j : Fin nq) (hx : c.cx i = c.cx j) (hy : c.cy i = c.cy j) :
    (injectU y.val.1.val + y.val.2.2).2.2.2.1 i =
      (injectU y.val.1.val + y.val.2.2).2.2.2.1 j := by
  funext s l
  have he := congrFun (congrFun (congrFun (congrFun
    (support_repeat_zero pivot base terminal c y) i) j) s) l
  change (if c.cx i = c.cx j ∧ c.cy i = c.cy j then _ - _ else 0) = 0 at he
  rw [if_pos ⟨hx,hy⟩] at he
  exact sub_eq_zero.mp he

theorem support_folded_eq (i j : Fin nq) (hq : c.queries i / 4 = c.queries j / 4) :
    (injectU y.val.1.val + y.val.2.2).2.2.2.2.2.2.2 i =
      (injectU y.val.1.val + y.val.2.2).2.2.2.2.2.2.2 j := by
  funext s
  have he := congrArg (fun z => z.2.2.2.2.2 (i,s) (j,s))
    (support_fold_zero pivot base terminal c y)
  change (if address c.queries (i,s) = address c.queries (j,s) then
    (injectU y.val.1.val + y.val.2.2).2.2.2.2.2.2.2 i s -
    (injectU y.val.1.val + y.val.2.2).2.2.2.2.2.2.2 j s
    else (0 : E)) - 0 = 0 at he
  have ha : address c.queries (i,s) = address c.queries (j,s) := by
    simp only [address, hq]
  rw [if_pos ha, sub_zero] at he
  exact sub_eq_zero.mp he

end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.support_repeat_zero
#print axioms ManySpend.Rpl.support_fold_zero
#print axioms ManySpend.Rpl.support_originals_eq
#print axioms ManySpend.Rpl.support_folded_eq
