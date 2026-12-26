import model.Bridge.Degree
import model.Bridge.Schedule

noncomputable section
namespace V2.Sound.IOP.Payment.Pin3
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

open V2.ZK.Concrete (row)
section
variable (s : Statement) (t : Trace F) (r : Fin 1024)
local notation "a" => openedAt t (cubePt r)

theorem selSum (f : Fin 1024 → F) :
    ∑ k, selector (cubePt r) k.val * f k = f r := by
  simp [fun k : Fin 1024 => selBit r k.val k.isLt,Fin.val_inj]

theorem actBit :
    activeAt (cubePt r) = if inactive (number (rowOrder r)) then 0 else 1 := by
  rw [rowNumber,← selSum r (fun k => if inactive (row k) then 0 else 1)]
  apply sum_congr rfl
  intro k _
  split <;> simp

theorem patternBit (e : Endpoint) (he : e.r = r.val) (j : Link3) :
    pattern (fun c _ => a 0 (baseCol c)) j e = pattern (base t) j e := by
  have eq : (⟨e.r%1024,by omega⟩ : Fin 1024) = r := Fin.ext (by simp [he,Nat.mod_eq_of_lt r.isLt])
  simp only [pattern,cell,eq,here,base,rowOrder,Equiv.trans_apply]

theorem slotBit {f : Edge → Endpoint} (side : Side f) (j : ℕ) (z : F × F) :
    atSlot s (cubePt r) a f j z = slots s (base t) r.val f j z := by
  simp only [atSlot,slots,sum_filter]
  apply Prod.mk.injEq _ _ _ _ |>.mpr
  constructor
  · apply congrArg (z.2 - ·)
    apply sum_congr rfl
    intro k _
    rw [selBit _ _ (usedSide side k).1]
    by_cases h : (f (edge k)).r = r.val
    · simp only [patternBit t r _ h,h,true_and,ite_true,one_mul]
    · simp [h]
  · apply sum_congr rfl
    intro k _
    rw [selBit _ _ (usedSide side k).1]
    split_ifs <;> simp_all

theorem helperBit (z : F × F) (c : Col) :
    helperAt s (cubePt r) a z (a 0 c) =
    if inactive (number (rowOrder r)) then 0 else copyLane s (base t) r.val z (t c (rowOrder r)) := by
  simp only [helperAt,actBit,slotBit s t r (show Side Edge.src from .inl rfl),
    slotBit s t r (show Side Edge.dst from .inr rfl),here]
  split
  · rw [zero_mul]
  · rw [one_mul]; rfl

def stateAt (o : Opening) (b : Fin 4) : State :=
  fun k => o b (baseCol ⟨k%27,by omega⟩)

theorem stateBit (b : Fin 4) (k : ℕ) (hb : b.val < 3)
    (hs : V2.ZK.Concrete.shifted (pts (cubePt r)) b.val = cubePt (wrap k)) :
    stateAt a b = cell (base t) k :=
  funext fun _ => onRow t b _ r _ hb hs

attribute [local irreducible] perm inactive edge
theorem rowIdentity (z : Challenges F) (j : Fin 33) :
    atPoint s z (cubePt r) a j = rows s z t (rowOrder r) j := by
  have u : stateAt a 0 = cell (base t) r.val := by
    apply stateBit _ _ _ _ (by decide)
    rw [show wrap r.val = r from Fin.ext (Nat.mod_eq_of_lt r.isLt)]
    rfl
  have v := stateBit t r 1 (r.val+1) (by decide) (funext (advanceBit r))
  have q := stateBit t r 2 (r.val ^^^ 12) (by decide) (funext (flippedBit r))
  have rowEq : perm.symm (rowOrder r) = number.symm r := perm.symm_apply_apply _
  unfold atPoint
  change (if j.val < 7 then evaluatePoseidon24Quad _ _ (stateAt a 0) (stateAt a 1) (stateAt a 2) _
    else if j.val < 31 then ∑ k : Fin 1024, selector (cubePt r) k.val *
      pack (payment s k.val (stateAt a 0) (stateAt a 1) (stateAt a 2)) (j.val-7)
    else if j.val = 31 then helperAt s (cubePt r) a z.1 (a 0 27)
    else helperAt s (cubePt r) a z.2 (a 0 28)) = _
  rw [poseidonBit,selSum,helperBit,helperBit,rows]
  by_cases h : j.val < 31
  · simp only [dite_eq_left h,ite_eq_left h,lanes,rowEq,Equiv.apply_symm_apply,u,v,q]
  · simp only [dite_eq_right h,ite_eq_right h,ite_eq_right (show ¬ j.val < 7 by omega),rowEq,
      Equiv.apply_symm_apply]
    split_ifs <;> rfl

end

def helperTerm (t : Trace F) (μ : F) (x : Point) :=
  (μ + μ^2*(1-activeAt x))*(openedAt t x 0 27 + μ^2*openedAt t x 0 28)

theorem helperSum (t : Trace F) (μ : F) :
    ∑ b, helperTerm t μ (bitPoint b) =
    sums t 0*μ + sums t 1*μ^2 + sums t 2*μ^3 + sums t 3*μ^4 := by
  rw [← Equiv.sum_comp bitOrder]
  have e (j : Fin 4) : sums t j = ∑ r : Fin 1024,
      if j.val%2 = 0 ∨ inactive (number (rowOrder r)) then
      t (if j.val < 2 then 27 else 28) (rowOrder r) else 0 :=
    (Equiv.sum_comp rowOrder _).symm
  simp only [e,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  change helperTerm t μ (cubePt r) = _
  rw [helperTerm,here,here,actBit]
  by_cases h : inactive (number (rowOrder r)) <;> norm_num [h] <;> ring

variable (s : Statement) (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "A" => completeAir s D
variable (w : Coins D m) (v : Tuple F)

def rowTerm (s : Statement) (t : Trace F) (z : Challenges F) (θ : F) (y x : Point) :=
  (∏ i, ((1-y i)*(1-x i)+y i*x i)) * (ofFn 33 (atPoint s z x (openedAt t x))).eval θ

theorem rowSum :
    ∑ b, rowTerm s (data D v) (w .copy) (w .theta) (w .equality) (bitPoint b) =
    interp D A m w booleanRows v := by
  let z : Challenges F := w .copy
  let θ : F := w .theta
  let y : Point := w .equality
  rw [interp]
  change ∑ b, rowTerm s (data D v) z θ y (bitPoint b) =
    contract y (table D A m w booleanRows v) 10 (fun _ => false)
  rw [interpolation,← Equiv.sum_comp bitOrder,← Equiv.sum_comp bitOrder
    (fun b => (∏ i, ((1-y i)*(1-bitPoint b i)+y i*bitPoint b i)) *
      table D A m w booleanRows v b)]
  apply sum_congr rfl
  intro r _
  have h := funext (rowIdentity s (data D v) r z)
  change rowTerm _ _ _ _ _ (cubePt r) = _
  rw [rowTerm,h,table,rowPoly,show booleanRows (bitOrder r) = rowOrder r by simp [booleanRows]]
  rfl

theorem helperEval :
    (helperPoly D A m w booleanRows v).eval (show F from w .mu) =
    interp D A m w booleanRows v + ∑ b, helperTerm (data D v) (w .mu) (bitPoint b) := by
  let μ : F := w .mu
  change (helperPoly D A m w booleanRows v).eval μ =
    interp D A m w booleanRows v + ∑ b, helperTerm (data D v) μ (bitPoint b)
  rw [helperSum]
  simp [helperPoly,ofFn_eq_sum_monomial,eval_monomial,Fin.sum_univ_succ,completeAir]
  ring

theorem booleanTotal :
    ∑ b, summand s (data D v) (w .copy) (w .theta) (w .equality)
      (w .mu) (w .eta) (bitPoint b) = trueTotal D A m w booleanRows v := by
  let z : Challenges F := w .copy
  let θ : F := w .theta
  let y : Point := w .equality
  let μ : F := w .mu
  let η : F := w .eta
  change ∑ b, (openedAt (data D v) (bitPoint b) 3 29 + η *
    (rowTerm s (data D v) z θ y (bitPoint b) +
     helperTerm (data D v) μ (bitPoint b))) = _
  rw [sum_add_distrib,maskSum,← mul_sum,sum_add_distrib,rowSum,trueTotal,helperEval,mul_comm]
  rfl

#print axioms rowIdentity
#print axioms booleanTotal
end V2.Sound.IOP.Payment.Pin3
