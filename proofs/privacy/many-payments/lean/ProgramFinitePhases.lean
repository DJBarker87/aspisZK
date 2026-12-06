import ProgramFiniteTree

/-! Fixed Q1/Q2 two-phase observer constructor, including arbitrary retained
prefix data R. All after branches have the same budget, including bottom and
withheld replies. The concrete campaign must supply these uniform bounds. -/
set_option autoImplicit false
namespace ManySpend.FiniteTree
open HonestCall ManySpend.TraceFold PTOP.PrivacyGame.Chain
variable {Q A Pi R : Type} [DecidableEq Q] {Q1 Q2 : Nat}

def twoPhase (D : Finset Q) (outside : Q → A) (before : Program Q A R)
    (after : Pi → R → Program Q A Bool) (hb : Bounded Q1 before)
    (ha : ∀ p r, Bounded Q2 (after p r)) : TwoPhase ↥D A Pi R Q1 Q2 where
  before := compileOutside D outside Q1 before hb
  after := fun p r => compileOutside D outside Q2 (after p r) (ha p r)

theorem twoPhase_before (D : Finset Q) (outside H : Q → A)
    (agree : ∀ q, q ∉ D → outside q = H q) (before : Program Q A R)
    (after : Pi → R → Program Q A Bool) (hb : Bounded Q1 before)
    (ha : ∀ p r, Bounded Q2 (after p r)) :
    real (twoPhase D outside before after hb ha).before (fun q => H q.val) =
      evalProgram H before := compileOutside_run D outside H agree Q1 before hb

theorem twoPhase_joint (D : Finset Q) (outside H : Q → A)
    (agree : ∀ q, q ∉ D → outside q = H q) (before : Program Q A R)
    (after : Pi → R → Program Q A Bool) (hb : Bounded Q1 before)
    (ha : ∀ p r, Bounded Q2 (after p r)) (p : Pi) :
    let d := twoPhase D outside before after hb ha
    real (d.after p (real d.before (fun q => H q.val))) (fun q => H q.val) =
      evalProgram H (after p (evalProgram H before)) := by
  dsimp only
  rw [twoPhase_before D outside H agree]
  exact compileOutside_run D outside H agree Q2 _ _

end ManySpend.FiniteTree
#print axioms ManySpend.FiniteTree.twoPhase_before
#print axioms ManySpend.FiniteTree.twoPhase_joint
