import Pin3FoldProveFull
import Pin3RedoRoundPolyEval
import Pin3RedoRoundPolyDeg

set_option maxRecDepth 16384

noncomputable section
open scoped BigOperators
namespace Pin3Redo
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold Polynomial

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] I3.actualMaskPolynomial I3.actualTerminalPolynomial
  I3.actualExtraPolynomial I3.completeTerminalPolynomial I3.selectedMaskPolynomial
  I3.extraPolynomial hostEvalCompose

private def toPin3FoldQM31 : AspisV8R15.ExactTowerBase.QM31Exact →+* Pin3Fold.QM31Exact where
  toFun x := ⟨x.re, x.im⟩
  map_one' := rfl
  map_mul' x y := by cases x; cases y; rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma toPin3FoldQM31_apply (x : AspisV8R15.ExactTowerBase.QM31Exact) :
    toPin3FoldQM31 x = x := rfl

/-- Round polynomial family for `Pin3Fold.RoundPolySpec`. -/
def hostRoundPoly (sp : I3.DigestPublic) (columns : I3.QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (cs : Nat → Pin3Fold.QM31Exact) (r : Nat) : Polynomial Pin3Fold.QM31Exact :=
  (hostRoundPolyExact sp columns c eta coefficients cs r).map toPin3FoldQM31

private lemma selectorLine_sampleBase_eval (cs : Nat → AspisV8R15.ExactTowerBase.QM31Exact) (r a : Nat)
    (x : AspisV8R15.ExactTowerBase.QM31Exact) (i : Nat) :
    (I3.selectorLine (sampleBase cs r a) r i).eval x = samplePoint 10 cs r x a i := by
  unfold I3.selectorLine sampleBase samplePoint
  by_cases hir : i = r
  · subst hir
    rw [if_pos rfl, if_neg (lt_irrefl i), if_pos rfl, Polynomial.eval_X]
  · rw [if_neg hir, Polynomial.eval_C]
    by_cases hlt : i < r
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, if_neg hlt, if_neg hir]

private lemma hostRoundPolyExact_eval (sp : I3.DigestPublic) (columns : I3.QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (cs : Nat → AspisV8R15.ExactTowerBase.QM31Exact) (r : Nat)
    (x : AspisV8R15.ExactTowerBase.QM31Exact) :
    (hostRoundPolyExact sp columns c eta coefficients cs r).eval x =
      ∑ a ∈ Finset.range (2 ^ (9 - r)),
        hostEvalCompose sp c eta coefficients
          (fun k l => mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
            (stmtPoint (samplePoint 10 cs r x a) k))
          (fun i => samplePoint 10 cs r x a i.val) := by
  refine (I3.sampleSumPolynomial_eval _ _ x).trans ?_
  apply Finset.sum_congr rfl
  intro a _
  have hpt : (fun i => (I3.selectorLine (sampleBase cs r a) r i).eval x) = samplePoint 10 cs r x a := by
    funext i; exact selectorLine_sampleBase_eval cs r a x i
  have hptFin : (fun i : Fin 10 => (I3.selectorLine (sampleBase cs r a) r i.val).eval x) =
      fun i : Fin 10 => samplePoint 10 cs r x a i.val := by
    funext i; exact selectorLine_sampleBase_eval cs r a x i.val
  refine (actualOracleSum_eval_eq_hostEvalCompose sp columns c eta coefficients
    (I3.selectorLine (sampleBase cs r a) r) x).trans ?_
  have hclaims :
      (fun (k : Fin 3) (l : Fin 29) => mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
        (stmtPoint (fun i => (I3.selectorLine (sampleBase cs r a) r i).eval x) k)) =
      (fun (k : Fin 3) (l : Fin 29) => mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
        (stmtPoint (samplePoint 10 cs r x a) k)) := by
    funext k l
    exact congrArg (mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!))
      (congrArg (fun f => stmtPoint f k) hpt)
  exact congrArg₂ (hostEvalCompose sp c eta coefficients) hclaims hptFin

/-- Discharge of `Pin3Fold.RoundPolySpec` for the host oracle polynomial family. -/
theorem round_poly_spec
    (sp : I3.DigestPublic) (columns : I3.QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) :
    Pin3Fold.RoundPolySpec columns
      (hostEvalCompose sp c eta coefficients)
      (hostRoundPoly sp columns c eta coefficients) := by
  refine ⟨?_, ?_⟩
  · intro cs r hr
    exact Nat.lt_succ_of_le (le_trans Polynomial.natDegree_map_le
      (hostRoundPolyExact_deg sp columns c eta coefficients cs r hr))
  · intro cs r x hr
    change ((hostRoundPolyExact sp columns c eta coefficients cs r).map toPin3FoldQM31).eval (toPin3FoldQM31 x) = _
    rw [Polynomial.eval_map_apply, hostRoundPolyExact_eval, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [toPin3FoldQM31_apply]
    refine congrArg₂ (hostEvalCompose sp c eta coefficients) ?_ rfl
    funext k l
    refine congrArg (fun f => mle 10 f (stmtPoint (samplePoint 10 cs r x a) k)) ?_
    funext row
    congr 1
    simp only [getElem!_def]
    cases (columns.val[l.val]?) with
    | none =>
      cases ((default : alloc.vec.Vec aspis_core.field.QM31).val[row]?) <;>
        simp [default, aspis_core.field.QM31.ZERO]
    | some v =>
      cases (v.val[row]?) <;>
        simp [default, aspis_core.field.QM31.ZERO]

#print axioms round_poly_spec
end Pin3Redo
