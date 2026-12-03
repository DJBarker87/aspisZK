import Pin3RedoEvalDef
import Pin3FoldSampleSum
import TerminalMap42a

set_option maxRecDepth 16384

noncomputable section
open scoped BigOperators
namespace Pin3Redo
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold Polynomial

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private lemma writerStage_freeze (x : AspisV8R15.ExactTowerBase.QM31Exact)
    (initial values : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact)
    (exponent : Nat → Nat) (k j : Nat) :
    I3.freeze42 x (I3.writerStage initial values exponent k j) =
      I3.writerStage (fun i => I3.freeze42 x (initial i)) (fun i => I3.freeze42 x (values i)) exponent k j := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [I3.writerStage]; split_ifs <;> simp only [ih]

theorem selectedMaskPolynomial_eval_freeze (x : AspisV8R15.ExactTowerBase.QM31Exact)
    (c1 mask : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact)
    (g : Polynomial AspisV8R15.ExactTowerBase.QM31Exact)
    (point : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact) :
    (I3.selectedMaskPolynomial c1 mask g point).eval x =
      (I3.selectedMaskPolynomial (fun i => C ((c1 i).eval x)) (fun i => C ((mask i).eval x))
        (C (g.eval x)) (fun i => C ((point i).eval x))).eval 0 := by
  have hmap : I3.freeze42 x (I3.selectedMaskPolynomial c1 mask g point) =
      I3.selectedMaskPolynomial (fun i => I3.freeze42 x (c1 i)) (fun i => I3.freeze42 x (mask i))
        (I3.freeze42 x g) (fun i => I3.freeze42 x (point i)) := by
    have hcoeff : ∀ j, I3.freeze42 x (I3.maskCoefficientPolynomial c1 mask j) =
        I3.maskCoefficientPolynomial (fun i => I3.freeze42 x (c1 i)) (fun i => I3.freeze42 x (mask i)) j := by
      intro j
      simp only [I3.maskCoefficientPolynomial, I3.maskCoefficients, writerStage_freeze, map_zero, map_mul, I3.freeze_C42]
    have hsuf : ∀ p k, I3.freeze42 x (I3.linearSuffix p k) = I3.linearSuffix (fun i => I3.freeze42 x (p i)) k := by
      intro p k; simp only [I3.linearSuffix, map_sum]
    have hwt : ∀ p k, I3.freeze42 x (I3.linearWeighted p k) = I3.linearWeighted (fun i => I3.freeze42 x (p i)) k := by
      intro p k; simp only [I3.linearWeighted, map_sum, hsuf]
    have hlin : ∀ a b p, I3.freeze42 x (I3.linearFormPolynomial a b p) =
        I3.linearFormPolynomial a b (fun i => I3.freeze42 x (p i)) := by
      intro a b p; simp only [I3.linearFormPolynomial, map_add, map_mul, I3.freeze_C42, hsuf, hwt]
    have hhorn : ∀ cs lin, I3.freeze42 x (I3.maskHornerPolynomial cs lin) =
        I3.maskHornerPolynomial (fun i => I3.freeze42 x (cs i)) (I3.freeze42 x lin) := by
      intro cs lin; simp only [I3.maskHornerPolynomial, map_sum, map_mul, map_pow]
    simp only [I3.selectedMaskPolynomial, map_add, map_mul, map_one, map_pow, hhorn, hcoeff, hlin]
  have hfr : ∀ p, I3.freeze42 x p = C (p.eval x) := fun _ => rfl
  have h := congrArg (fun q : Polynomial AspisV8R15.ExactTowerBase.QM31Exact => q.eval 0) hmap
  simpa only [hfr, Polynomial.eval_C] using h

theorem selectedMaskPolynomial_congr_eval0
    (c1 c1' mask mask' : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact)
    (g g' : Polynomial AspisV8R15.ExactTowerBase.QM31Exact)
    (pt pt' : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact)
    (hc1 : ∀ i < 16, c1 i = c1' i)
    (hmask : ∀ i < 10, mask i = mask' i)
    (hg : g = g')
    (hpt : ∀ i < 10, pt i = pt' i) :
    I3.selectedMaskPolynomial c1 mask g pt = I3.selectedMaskPolynomial c1' mask' g' pt' := by
  have hw : ∀ (init init' values values' : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact)
      (exp : Nat → Nat) (k j : Nat), (∀ t, init t = init' t) → (∀ i < k, values i = values' i) →
      I3.writerStage init values exp k j = I3.writerStage init' values' exp k j := by
    intro init init' values values' exp k j hi hv
    induction k with
    | zero => exact hi j
    | succ k ih =>
      simp only [I3.writerStage]
      split_ifs
      · exact hv k (Nat.lt_succ_self k)
      · exact ih (fun i hlt => hv i (Nat.lt_succ_of_lt hlt))
  have hcoeff : ∀ j, I3.maskCoefficientPolynomial c1 mask j = I3.maskCoefficientPolynomial c1' mask' j := by
    intro j
    unfold I3.maskCoefficientPolynomial I3.maskCoefficients
    apply hw
    · intro t
      apply hw _ _ _ _ _ _ _ (fun _ => rfl)
      intro i hi; rw [hc1 i hi]
    · intro i hi; rw [hmask i hi]
  have hsuf : ∀ k, I3.linearSuffix pt k = I3.linearSuffix pt' k := by
    intro k
    unfold I3.linearSuffix
    apply Finset.sum_congr rfl
    intro i hi
    exact hpt i (Finset.mem_Ico.mp hi).2
  have hwt : ∀ k, I3.linearWeighted pt k = I3.linearWeighted pt' k := by
    intro k
    unfold I3.linearWeighted
    apply Finset.sum_congr rfl
    intro i _
    exact hsuf i
  have hlin : ∀ a b, I3.linearFormPolynomial a b pt = I3.linearFormPolynomial a b pt' := by
    intro a b
    unfold I3.linearFormPolynomial
    rw [hsuf, hwt]
  unfold I3.selectedMaskPolynomial
  refine congrArg₂ (· + ·) ?_ (by rw [hg, hlin 275 150])
  unfold I3.maskHornerPolynomial
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [hcoeff i.val, hlin 3 22]

private lemma carryPolynomial_eval_eq_succCarry
    (p : Fin 10 → Polynomial AspisV8R15.ExactTowerBase.QM31Exact) (x : AspisV8R15.ExactTowerBase.QM31Exact) (i : Fin 10) :
    (I3.carryPolynomial p i).eval x = succCarry 10 (fun c => if hc : c < 10 then (p ⟨c, hc⟩).eval x else 0) (9 - i.val) := by
  let f : Nat → AspisV8R15.ExactTowerBase.QM31Exact := fun c => if hc : c < 10 then (p ⟨c, hc⟩).eval x else 0
  have hico : ∀ d ≤ 10, succCarry 10 f d = ∏ k ∈ Finset.Ico (10 - d) 10, f k := by
    intro d
    induction d with
    | zero => intro _; simp [succCarry]
    | succ d ih =>
      intro hd
      simp only [succCarry, ih (by omega), show 10 - 1 - d = 9 - d from rfl]
      have h1 : 10 - (d + 1) = 9 - d := by omega
      have h2 : 9 - d < 10 := by omega
      rw [h1, ← Finset.mul_prod_erase (Finset.Ico (9 - d) 10) f (Finset.mem_Ico.mpr ⟨le_refl _, h2⟩)]
      have hsdiff : (Finset.Ico (9 - d) 10).erase (9 - d) = Finset.Ico (10 - d) 10 := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [hsdiff, mul_comm]
  rw [hico (9 - i.val) (by omega)]
  unfold I3.carryPolynomial
  rw [Polynomial.eval_prod]
  have hfilter : (∏ k : Fin 10, (if i.val < k.val then p k else 1).eval x) =
      ∏ k ∈ Finset.range 10, if i.val < k then f k else 1 := by
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hlt : i.val < k.val
    · simp only [hlt, ↓reduceIte, f, dif_pos k.isLt]
    · simp only [hlt, ↓reduceIte, Polynomial.eval_one]
  rw [hfilter, ← Finset.prod_filter]
  have hfil_eq : (Finset.range 10).filter (fun k => i.val < k) = Finset.Ico (10 - (9 - i.val)) 10 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have hi := i.isLt
    omega
  rw [hfil_eq]

theorem claimAtPolynomial_eval_eq_mle
    (columns : I3.QColumns) (coord : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact)
    (x : AspisV8R15.ExactTowerBase.QM31Exact) (k : Fin 3) (l : Fin 29) :
    (I3.claimAtPolynomial columns (fun i : Fin 10 => coord i.val) k.val l.val).eval x =
      mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
        (stmtPoint (fun c => (coord c).eval x) k) := by
  unfold I3.claimAtPolynomial
  simp only [dif_pos k.isLt, dif_pos l.isLt, I3.lanePolynomial, I3.mlePolynomial]
  rw [Polynomial.eval_finsetSum]
  unfold mle
  rw [show (2 : Nat) ^ 10 = 1024 by decide, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r _
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  have hl : l.val < columns.val.length := by have h : columns.val.length = 29 := columns.property; omega
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold I3.tensorPolynomial eqWeight eqBit
    rw [Polynomial.eval_prod, ← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    have hstmt : (I3.statementPolynomial (fun j : Fin 10 => coord j.val) k i).eval x =
        stmtPoint (fun c => (coord c).eval x) k i.val := by
      fin_cases k
      · rfl
      · simp only [I3.statementPolynomial, show (⟨1, by decide⟩ : Fin 3) = 1 from rfl,
          show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
          I3.successorPolynomial, stmtPoint, succPoint, i.isLt,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
        have hc := carryPolynomial_eval_eq_succCarry (fun j : Fin 10 => coord j.val) x i
        have hsc : succCarry 10 (fun c => if hc : c < 10 then (coord c).eval x else 0) (9 - i.val) =
            succCarry 10 (fun c => (coord c).eval x) (9 - i.val) := by
          have hgen : ∀ d ≤ 10, succCarry 10 (fun c => if hc : c < 10 then (coord c).eval x else 0) d =
              succCarry 10 (fun c => (coord c).eval x) d := by
            intro d; induction d with
            | zero => intro _; rfl
            | succ d ih => intro hd; simp only [succCarry, ih (by omega), dif_pos (show 10 - 1 - d < 10 by omega)]
          exact hgen (9 - i.val) (by omega)
        rw [hc, hsc, show 10 - 1 - i.val = 9 - i.val from rfl]
        ring
      · simp only [I3.statementPolynomial, show (⟨2, by decide⟩ : Fin 3) ≠ 0 by decide,
          show (⟨2, by decide⟩ : Fin 3) ≠ 1 by decide, ↓reduceIte,
          I3.xorPolynomial, stmtPoint, absorbedPoint]
        split_ifs <;> simp
    simp only [show 10 - 1 - i.val = 9 - i.val from rfl]
    split_ifs <;> simp [hstmt]
  · simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    cases (columns.val[l.val]).val[r.val]? with
    | some _ => rfl
    | none =>
      simp only [Option.getD_none, default, I3.qm31InhabitedI3,
        I3SumProducts.instInhabitedRustQM31_i3SumProductsFullCorrespondence, aspis_core.field.QM31.ZERO,
        aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
      rfl

end Pin3Redo
