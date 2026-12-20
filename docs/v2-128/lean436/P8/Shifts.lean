import P8.Boolean

noncomputable section
namespace V2.Sound.IOP.Payment
open Finset
open scoped Classical V2.Sound.Concrete
open V2.ZK.Concrete (shifted)

def wrap (k : ℕ) : Fin 1024 := ⟨k%1024,by omega⟩

theorem bitWrap (k : ℕ) (i : Fin 10) :
    cubePt (wrap k) i = if k.testBit (9-i.val) then 1 else 0 := by
  change (if (k%2^10).testBit (9-i.val) then (1:F) else 0) = _
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : 9-i.val < 10),Bool.true_and]

theorem carryBit (r : Fin 1024) (i : Fin 10) :
    (∏ j : Fin 10, if i < j then cubePt r j else 1) =
      if r.val % 2^(9-i.val) = 2^(9-i.val)-1 then 1 else 0 := by
  split
  · rename_i h
    apply prod_eq_one
    intro j _
    split
    · rename_i lt
      have a := congrArg (fun n : ℕ => n.testBit (9-j.val)) h
      simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
        decide_eq_true (show 9-j.val < 9-i.val by omega),Bool.true_and] at a
      exact if_pos a
    · rfl
  · rename_i h
    have ex : ∃ k, k < 9-i.val ∧ r.val.testBit k = false := by
      by_contra! he
      apply h
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
      by_cases lt : k < 9-i.val
      · simp [lt,he k lt]
      · simp [lt]
    obtain ⟨k,lt,hk⟩ := ex
    let j : Fin 10 := ⟨9-k,by omega⟩
    apply prod_eq_zero (mem_univ j)
    rw [if_pos (show i < j by change i.val < 9-k; omega)]
    change (if r.val.testBit (9-(9-k)) then (1:F) else 0) = 0
    rw [show 9-(9-k) = k by omega,hk,if_neg (by decide)]

theorem advanceBit (r : Fin 1024) (i : Fin 10) :
    shifted (pts (cubePt r)) 1 i = cubePt (wrap (r.val+1)) i := by
  simp only [shifted,pts,one_ne_zero,if_false,if_true,carryBit,bitWrap]
  let k := 9-i.val
  change (if r.val.testBit k then (1:F) else 0) + _ - 2 *
    (if r.val.testBit k then (1:F) else 0) * _ = _
  have carry : (r.val+1) / 2^k = r.val / 2^k +
      (if r.val % 2^k = 2^k-1 then 1 else 0) := by
    have pos : 0 < 2^k := by positivity
    have mod : (r.val+1)%2^k = (r.val%2^k+1)%2^k := (Nat.mod_add_mod _ _ _).symm
    have lt := Nat.mod_lt r.val pos
    split
    · apply Nat.succ_div_of_mod_eq_zero
      rw [mod,show r.val%2^k+1 = 2^k by omega,Nat.mod_self]
    · rw [Nat.add_zero]
      apply Nat.succ_div_of_mod_ne_zero
      rw [mod,Nat.mod_eq_of_lt (by omega)]
      omega
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,← show k = 9-i.val from rfl,carry]
  split_ifs <;> first | omega | ring

theorem flippedBit (r : Fin 1024) (i : Fin 10) :
    shifted (pts (cubePt r)) 2 i = cubePt (wrap (r.val ^^^ 12)) i := by
  have h : ∀ j : Fin 10, Nat.testBit 12 (9-j.val) = decide (j.val = 6 ∨ j.val = 7) := by decide
  rw [bitWrap,Nat.testBit_xor,h]
  change (if i.val = 6 ∨ i.val = 7 then 1-(if r.val.testBit (9-i.val) then (1:F) else 0)
    else (if r.val.testBit (9-i.val) then (1:F) else 0)) = _
  by_cases q : i.val = 6 ∨ i.val = 7 <;> cases a : r.val.testBit (9-i.val) <;> simp [q]

theorem rowNumber (r : Fin 1024) :
    (number (rowOrder r)).val = V2.ZK.Concrete.row r := by
  change (number (perm (number.symm r))).val = _
  rw [index,Equiv.apply_symm_apply]

theorem onRow (t : Trace F) (b : Fin 4) (c : Col) (r u : Fin 1024) (hb : b.val < 3)
    (hs : shifted (pts (cubePt r)) b.val = cubePt u) :
    openedAt t (cubePt r) b c = t c (rowOrder u) := by
  rw [openedAt,← Equiv.sum_comp rowOrder]
  have inv (k : Fin 1024) : V2.ZK.Concrete.row (number (rowOrder k)) = k.val := by
    rw [rowNumber]
    exact congrArg Fin.val (involution k)
  simp only [V2.ZK.Concrete.weights,if_pos hb,hs,inv]
  change (∑ k, t c (rowOrder k) * selector (cubePt u) k.val) = _
  simp [fun k : Fin 1024 => selBit u k.val k.isLt,Fin.val_inj]

theorem here (t : Trace F) (r : Fin 1024) (c : Col) :
    openedAt t (cubePt r) 0 c = t c (rowOrder r) :=
  onRow t 0 c r r (by decide) rfl

#print axioms carryBit
#print axioms advanceBit
#print axioms flippedBit
#print axioms onRow
end V2.Sound.IOP.Payment
