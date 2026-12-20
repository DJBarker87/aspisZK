import P8.Shifts
import P6.Endpoints

noncomputable section
namespace V2.Sound.IOP.Payment
open Finset
open scoped Classical V2.Sound.Concrete
open V2.ZK.Concrete (inactive row)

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

theorem patternBit (e : Endpoint) (he : e.r = r.val) (j : Link) :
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
    · simp only [patternBit t r _ h,h,true_and,if_true,one_mul]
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
  · simp only [dif_pos h,if_pos h,lanes,rowEq,Equiv.apply_symm_apply,u,v,q]
  · simp only [dif_neg h,if_neg h,if_neg (show ¬ j.val < 7 by omega),rowEq,
      Equiv.apply_symm_apply]
    split_ifs <;> rfl

#print axioms actBit
#print axioms slotBit
#print axioms helperBit
#print axioms rowIdentity
end V2.Sound.IOP.Payment
