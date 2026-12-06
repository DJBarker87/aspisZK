import Pin3RedoClaimEval
import Pin3RedoTermEval

set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Pin3Redo
open Aeneas Aeneas.Std ProverAspis Pin3Fold Polynomial

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] I3.assembledCompositionPolynomial I3.completeCompositionPolynomial
  I3.completeTerminalPolynomial I3.selectedMaskPolynomial I3.extraPolynomial

theorem actualOracleSum_eval_eq_hostEvalCompose
    (sp : I3.DigestPublic) (columns : I3.QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (coord : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact) (x : AspisV8R15.ExactTowerBase.QM31Exact) :
    (I3.actualMaskPolynomial columns coord +
      C (PVQM31.absQM31 eta) * I3.actualTerminalPolynomial sp columns c coord +
      I3.actualExtraPolynomial coefficients coord).eval x =
      hostEvalCompose sp c eta coefficients
        (fun k l => mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
          (stmtPoint (fun i => (coord i).eval x) k))
        (fun i => (coord i.val).eval x) := by
  let claimsVal : Fin 3 → Fin 29 → AspisV8R15.ExactTowerBase.QM31Exact := fun k l =>
    mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
      (stmtPoint (fun i => (coord i).eval x) k)
  let ptVal : Fin 10 → AspisV8R15.ExactTowerBase.QM31Exact := fun i => (coord i.val).eval x
  let lanes := I3.claimAtPolynomial columns (fun i : Fin 10 => coord i.val)
  let lanesC : Nat → Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact := fun w l =>
    if hw : w < 3 then if hl : l < 29 then C (claimsVal ⟨w, hw⟩ ⟨l, hl⟩) else 0 else 0
  let coordC : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact := fun i =>
    if hi : i < 10 then C (ptVal ⟨i, hi⟩) else 0
  have hlanes : ∀ w < 3, ∀ l < 29, C ((lanes w l).eval x) = lanesC w l := by
    intro w hw l hl
    change C ((I3.claimAtPolynomial columns (fun i : Fin 10 => coord i.val) w l).eval x) =
      if hw' : w < 3 then if hl' : l < 29 then C (claimsVal ⟨w, hw'⟩ ⟨l, hl'⟩) else 0 else 0
    rw [dif_pos hw, dif_pos hl]
    exact congrArg C (claimAtPolynomial_eval_eq_mle columns coord x ⟨w, hw⟩ ⟨l, hl⟩)
  have hcoord : ∀ i < 10, C ((coord i).eval x) = coordC i := by
    intro i hi
    change C ((coord i).eval x) = if hi' : i < 10 then C (ptVal ⟨i, hi'⟩) else 0
    rw [dif_pos hi]
  have hmask_eq : (I3.actualMaskPolynomial columns coord).eval x =
      (I3.selectedMaskPolynomial (lanesC 0) (fun i => lanesC 0 (16 + i)) (lanesC 0 27) coordC).eval 0 := by
    unfold I3.actualMaskPolynomial
    rw [selectedMaskPolynomial_eval_freeze x (lanes 0) (fun i => lanes 0 (16 + i)) (lanes 0 27) coord]
    exact congrArg (Polynomial.eval 0) (selectedMaskPolynomial_congr_eval0 _ _ _ _ _ _ _ _
      (fun i hi => hlanes 0 (by decide) i (by omega))
      (fun i hi => hlanes 0 (by decide) (16 + i) (by omega))
      (hlanes 0 (by decide) 27 (by decide))
      hcoord)
  have hterm_eq : (I3.actualTerminalPolynomial sp columns c coord).eval x =
      (I3.completeTerminalPolynomial sp c.lambda (PVQM31.absQM31 c.chi) (PVQM31.absQM31 c.theta)
        (PVQM31.absQM31 c.mu) (fun i => PVQM31.absQM31 c.zc[i.val]!)
        (I3.flattenPolynomial lanesC) coordC).eval 0 :=
    actualTerminal_eval_eq sp columns c coord coordC lanesC x hlanes hcoord
  have hextra_eq : (I3.actualExtraPolynomial coefficients coord).eval x =
      (I3.extraPolynomial coefficients (coordC 8) (coordC 9)).eval 0 :=
    actualExtraPolynomial_eval_eq coefficients coord coordC x (hcoord 8 (by decide)) (hcoord 9 (by decide))
  have hlhs := actualOracleSum_eq_sum sp columns c eta coefficients coord x
  have hrhs := hostEvalCompose_eq_sum sp c eta coefficients claimsVal ptVal
  exact hlhs.trans ((congrArg₂ (· + ·) (congrArg₂ (· + ·) hmask_eq (congrArg (PVQM31.absQM31 eta * ·) hterm_eq)) hextra_eq).trans hrhs.symm)

end Pin3Redo
