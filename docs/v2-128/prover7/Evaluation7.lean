import HonestSum6

namespace V2.Prover7
open AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.ProverRefine2 V2.ProverRefine4
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev Claims := Fin 3 → Fin 30 → F
abbrev Wide := Fin 17 → F

def copyCoins (w : Wide) : Challenges F := ((w 13, w 14), w 15, w 16)
def equalityPoint (w : Wide) : Point := fun i => w ⟨i.val, by omega⟩
def firstThree (a : Opening) : Claims := fun i => a ⟨i.val, by omega⟩
def extend (a : Claims) : Opening := fun i => if h : i.val < 3 then a ⟨i.val,h⟩ else 0

/-- The evaluator before multiplication by eta, with PIN-5 paymentD1 and both copy constraints. -/
def terminal (s : Statement) (a : Claims) (x : Point) (w : Wide) : F :=
  let y := equalityPoint w
  let μ := w 10
  let eq := ∏ i, ((1-y i)*(1-x i)+y i*x i)
  let comp := Polynomial.ofFn 33 (Pin3.atPoint s (copyCoins w) x (extend a))
  eq * comp.eval (w 12) + (μ + μ^2*(1-Pin3.activeAt x))*(a 0 27 + μ^2*a 0 28)

theorem terminal_opened (s : Statement) (t : Trace F) (x : Point) (w : Wide) :
    terminal s (firstThree (openedAt t x)) x w =
      Pin3.rowTerm s t (copyCoins w) (w 12) (equalityPoint w) x + Pin3.helperTerm t (w 10) x := by
  have ext (a : Opening) :
      Pin3.atPoint s (copyCoins w) x (extend (firstThree a)) = Pin3.atPoint s (copyCoins w) x a := by
    funext j
    simp only [Pin3.atPoint, Pin3.helperAt, Pin3.atSlot, extend, firstThree,
      dite_eq_left (by decide : (0 : Fin 4).val < 3),
      dite_eq_left (by decide : (1 : Fin 4).val < 3),
      dite_eq_left (by decide : (2 : Fin 4).val < 3)]
  unfold terminal
  rw [ext]
  rfl

theorem carry (x : Point) (i : Fin 10) :
    succCarry x (9-i.val) = ∏ j : Fin 10, if i < j then x j else 1 := by
  have aux (k : ℕ) (hk : k ≤ 9) :
      succCarry x k = ∏ j : Fin 10, if 9 < k + j.val then x j else 1 := by
    induction k with
    | zero =>
      rw [succCarry]
      exact (Finset.prod_eq_one (fun j _ => ite_eq_right (by omega))).symm
    | succ k ih =>
      rw [succCarry, dite_eq_left (by omega), ih (by omega)]
      let u : Fin 10 := ⟨9-k, by omega⟩
      have single : x ⟨9-k, by omega⟩ = ∏ j : Fin 10, if u = j then x j else 1 := by
        rw [Finset.prod_ite_eq, ite_eq_left (Finset.mem_univ u)]
      rw [single, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      have hu : u.val = 9-k := rfl
      split_ifs <;> first | omega | rfl | exact mul_one _ | exact one_mul _
  rw [aux _ (by omega)]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> first | rfl | omega

def shift (x : Point) (i : Fin 3) : Point :=
  if i.val = 0 then x else if i.val = 1 then succPointF x else xor12PointF x

theorem shifted (x : Point) (i : Fin 3) :
    shift x i = V2.ZK.Concrete.shifted (pts x) i.val := by
  funext j
  unfold shift V2.ZK.Concrete.shifted
  dsimp only [pts]
  by_cases h : i.val = 0
  · rw [ite_eq_left h, ite_eq_left h]
  by_cases k : i.val = 1
  · simp only [k, Nat.one_ne_zero, ite_false, ite_true, succPointF, carry, mul_assoc]
  simp only [h, k, ite_false, xor12PointF]

def fromCols (a : f5w24_prover.ColumnsRef) : Trace F :=
  fun c j => colsEval a c (rowOrder.symm j)

theorem openings (a : f5w24_prover.ColumnsRef) (x : Point) :
    (fun i c => mleEval (colsEval a c) (shift x i)) = firstThree (openedAt (fromCols a) x) := by
  funext i c
  unfold firstThree openedAt
  rw [← Equiv.sum_comp rowOrder]
  apply Finset.sum_congr rfl
  intro r _
  rw [fromCols, Equiv.symm_apply_apply, mul_comm, shifted]
  have h : V2.ZK.Concrete.row (number (rowOrder r)).val = r.val := by
    rw [rowNumber]
    exact congrArg Fin.val (involution r)
  simp only [V2.ZK.Concrete.weights, ite_eq_left i.isLt, h, mleWeight]

def maskOf (t : Trace F) (j : Fin 1024) := t 29 (number.symm j)

theorem mask_opened (t : Trace F) (x : Point) :
    maskEval (maskOf t) x = openedAt t x 3 29 := by
  rw [maskValue]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have e : (⟨maskSlot i.val j.val, maskSlot_lt _ _ i.isLt j.isLt⟩ : Fin 1024) =
      wrap (V2.ZK.Concrete.maskIndex i j) := by
    apply Fin.ext
    change maskSlot i j = V2.ZK.Concrete.maskIndex i j % 1024
    rw [Nat.mod_eq_of_lt (V2.ZK.Concrete.position i j).2]
    unfold maskSlot V2.ZK.Concrete.maskIndex
    split <;> omega
  rw [e]
  rfl

theorem integrand (s : Statement) (a : f5w24_prover.ColumnsRef) (w : Wide) :
    sumcheckIntegrand a (maskOf (fromCols a)) (terminal s) w =
      Pin3.summand s (fromCols a) (copyCoins w) (w 12) (equalityPoint w) (w 10) (w 11) := by
  funext x
  unfold sumcheckIntegrand
  change maskEval _ x + w 11 * terminal s (fun i c => mleEval (colsEval a c) (shift x i)) x w = _
  rw [openings, terminal_opened, mask_opened]
  rfl

def wideOf (a : SumIn) : Wide :=
  fun j => absF (a.wide.val[j.val]'(by rw [a.wide.property]; exact j.isLt))

/-- The coefficient permutation and the Boolean equations suffice at the
sumcheck call. No equality of polynomial evaluations is assumed. -/
theorem conditions (s : Statement) (a : SumIn)
    (permD : ∀ j : Fin 1024, a.dc.val[j.val]'(by rw [a.dc.property]; exact j.isLt) =
      a.cols.d.val[(swapDigits j).val]'(by rw [a.cols.d.property]; exact (swapDigits j).isLt))
    (rows : ∀ r j, Pin3.rows s (copyCoins (wideOf a)) (fromCols a.cols) r j = 0)
    (sums : ∀ j, Pin3.sums (fromCols a.cols) j = 0) :
    SumConditions (terminal s) a := by
  let w := wideOf a
  apply sumConditions_of_model a _ s (fromCols a.cols) (copyCoins w) (w 12)
    (equalityPoint w) (w 10) rows sums
  · intro x
    rw [← mask_opened]
    apply congrArg (fun f => maskEval f x)
    funext j
    have e : rowOrder.symm (number.symm j) = swapDigits j := by
      apply rowOrder.injective
      rw [Equiv.apply_symm_apply]
      apply number.injective
      apply Fin.ext
      rw [rowNumber, Equiv.apply_symm_apply]
      exact (congrArg Fin.val (involution j)).symm
    rw [permD, maskOf, fromCols, e]
    rfl
  · intro x
    change terminal s (fun i c => mleEval (colsEval a.cols c) (shift x i)) x w = _
    rw [openings, terminal_opened]

#print axioms conditions
#print axioms terminal_opened
#print axioms carry
#print axioms shifted
#print axioms openings
#print axioms mask_opened
#print axioms integrand
end
end V2.Prover7
