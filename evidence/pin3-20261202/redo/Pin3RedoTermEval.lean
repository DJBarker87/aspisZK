import TerminalEval42a
import I3OracleTerms

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Redo
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] I3.assembledCompositionPolynomial I3.completeCompositionPolynomial
  I3.completeTerminalPolynomial

theorem actualTerminal_eval_eq
    (sp : I3.DigestPublic) (columns : I3.QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (coord coordC : Nat → Polynomial QM31Exact)
    (lanesC : Nat → Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hlanes : ∀ w < 3, ∀ l < 29,
      C ((I3.claimAtPolynomial columns (fun i : Fin 10 => coord i.val) w l).eval x) = lanesC w l)
    (hcoord : ∀ i < 10, C ((coord i).eval x) = coordC i) :
    (I3.actualTerminalPolynomial sp columns c coord).eval x =
      (I3.completeTerminalPolynomial sp c.lambda (absQM31 c.chi) (absQM31 c.theta)
        (absQM31 c.mu) (fun i => absQM31 c.zc[i.val]!)
        (I3.flattenPolynomial lanesC) coordC).eval 0 := by
  unfold I3.actualTerminalPolynomial
  have hev := I3.completeTerminalPolynomial_eval42 sp c.lambda (absQM31 c.chi) (absQM31 c.theta)
    (absQM31 c.mu) (fun i => absQM31 c.zc[i.val]!)
    (I3.actualSelectedPolynomial columns (fun i => coord i.val)) coord x
  have hcongr := I3.completeTerminal_congr42 sp c.lambda (absQM31 c.chi) (absQM31 c.theta)
    (absQM31 c.mu) (fun i => absQM31 c.zc[i.val]!)
    (fun i => C ((I3.actualSelectedPolynomial columns (fun j => coord j.val) i).eval x))
    (I3.flattenPolynomial lanesC)
    (fun i => C ((coord i).eval x))
    coordC
    (fun w hw l hl => by
      have hfl1 : I3.actualSelectedPolynomial columns (fun i => coord i.val) (w * 28 + l) =
          I3.claimAtPolynomial columns (fun i : Fin 10 => coord i.val) w l := by
        unfold I3.actualSelectedPolynomial
        exact I3.flattenPolynomial_cell _ w l hw (by omega)
      have hfl2 : I3.flattenPolynomial lanesC (w * 28 + l) = lanesC w l :=
        I3.flattenPolynomial_cell lanesC w l hw (by omega)
      rw [hfl1, hfl2]; exact hlanes w hw l (by omega))
    (by
      have hfl1 : I3.actualSelectedPolynomial columns (fun i => coord i.val) 26 =
          I3.claimAtPolynomial columns (fun i : Fin 10 => coord i.val) 0 26 := by
        unfold I3.actualSelectedPolynomial
        simpa using I3.flattenPolynomial_cell _ 0 26 (by decide) (by decide)
      have hfl2 : I3.flattenPolynomial lanesC 26 = lanesC 0 26 := by
        simpa using I3.flattenPolynomial_cell lanesC 0 26 (by decide) (by decide)
      rw [hfl1, hfl2]; exact hlanes 0 (by decide) 26 (by decide))
    (fun i => hcoord i.val i.isLt)
  exact hev.trans (congrArg (Polynomial.eval 0) hcongr)

end Pin3Redo
