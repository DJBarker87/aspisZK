import AspisSemanticPackedWindow
import R0P.SemDecision
set_option autoImplicit false
namespace AspisRefine.Semantic
open AspisV8R15.ExactTowerBase

/-- A zero-extended scalar window, before applying the unchanged packing map. -/
def windowAt (xs : List QM31Exact) (start i : Nat) : QM31Exact :=
  if start ≤ i then (xs[i-start]?).getD 0 else 0

theorem windowAt_outside (xs : List QM31Exact) (start i : Nat)
    (h : i < start ∨ start + xs.length ≤ i) : windowAt xs start i = 0 := by
  unfold windowAt
  split
  · rename_i hi
    rw [List.getElem?_eq_none (by omega), Option.getD_none]
  · rfl

theorem windowAt_append (xs ys : List QM31Exact) (start i : Nat) :
    windowAt (xs ++ ys) start i =
      windowAt xs start i + windowAt ys (start+xs.length) i := by
  unfold windowAt
  by_cases h : start ≤ i
  · rw [if_pos h]
    by_cases hx : i-start < xs.length
    · rw [List.getElem?_append_left hx, if_pos h,
        if_neg (by omega : ¬ start+xs.length ≤ i), add_zero]
    · rw [List.getElem?_append_right (by omega), if_pos h,
        List.getElem?_eq_none (by omega : xs.length ≤ i-start), Option.getD_none,
        if_pos (by omega : start+xs.length ≤ i), zero_add]
      congr 2
      omega
  · rw [if_neg h, if_neg h, if_neg (by omega : ¬ start+xs.length ≤ i), add_zero]

theorem windowAt_map_mul (xs : List QM31Exact) (w : QM31Exact) (start i : Nat) :
    windowAt (xs.map (w * ·)) start i = w * windowAt xs start i := by
  unfold windowAt
  split
  · simp only [List.getElem?_map]
    cases xs[i-start]? <;> simp
  · simp only [mul_zero]

theorem packedWindow_add (xs ys : Nat → QM31Exact) (g : Nat) :
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => xs (4*g+k.val)+ys (4*g+k.val)) =
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => xs (4*g+k.val)) +
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => ys (4*g+k.val)) := by
  unfold R0P.poseidonPackingFormula
  ring

theorem packedWindow_mul (xs : Nat → QM31Exact) (w : QM31Exact) (g : Nat) :
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => w*xs (4*g+k.val)) =
    w * R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => xs (4*g+k.val)) := by
  unfold R0P.poseidonPackingFormula
  ring

#print axioms windowAt_outside
#print axioms windowAt_append
#print axioms windowAt_map_mul
#print axioms packedWindow_add
#print axioms packedWindow_mul
end AspisRefine.Semantic
