import I3LaneClaims
import I3MLEBoolean
import I3StatementPolynomial
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- At a Boolean point `x` (bits of the row `r`), the carry polynomial is the indicator that all
lower bits of `r` are one. -/
theorem carry_boolean23 (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact) (r : Nat)
    (hp : ∀ i : Fin 10, (p i).eval x = if (r/2^(9-i.val))%2=0 then 0 else 1) (i : Fin 10) :
    (carryPolynomial p i).eval x =
      if ∀ k : Fin 10, i.val<k.val → (r/2^(9-k.val))%2≠0 then 1 else 0 := by
  unfold carryPolynomial
  rw [Polynomial.eval_prod]
  have hf : ∀ k : Fin 10, (if i.val<k.val then p k else 1).eval x =
      if (i.val<k.val → (r/2^(9-k.val))%2≠0) then 1 else 0 := by
    intro k
    by_cases hk : i.val<k.val
    · simp only [hk,ite_true,hp k,true_implies]
      by_cases h0 : (r/2^(9-k.val))%2=0 <;> simp [h0]
    · simp [hk]
  rw [Finset.prod_congr rfl (fun k _ => hf k),Finset.prod_boole]
  simp

theorem succ_bit_nat23 : ∀ r < 1024, ∀ i < 10,
    (((r+1)%1024)/2^(9-i))%2 =
      (r/2^(9-i)%2 + (if (∀ k < 10, i<k → r/2^(9-k)%2≠0) then 1 else 0))%2 := by
  decide +kernel

theorem xor_bit_nat23 : ∀ r < 1024, ∀ k < 10,
    (r ^^^ 12)/2^k%2 = if k=2 ∨ k=3 then 1-(r/2^k%2) else r/2^k%2 := by
  decide +kernel

/-- Successor point: the coordinates `successorPolynomial` read the bits of `(r+1) % 1024`. -/
theorem succ_point_boolean23 (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact) (r : Nat)
    (hr : r<1024)
    (hp : ∀ i : Fin 10, (p i).eval x = if (r/2^(9-i.val))%2=0 then 0 else 1) (i : Fin 10) :
    (successorPolynomial p i).eval x =
      if (((r+1)%1024)/2^(9-i.val))%2=0 then 0 else 1 := by
  unfold successorPolynomial
  simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_ofNat,
    carry_boolean23 p x r hp i,hp i]
  have hall : (∀ k : Fin 10, i.val<k.val → (r/2^(9-k.val))%2≠0) ↔
      (∀ k < 10, i.val<k → r/2^(9-k)%2≠0) := by
    constructor
    · intro h k hk hik; exact h ⟨k,hk⟩ hik
    · intro h k hik; exact h k k.isLt hik
  have hn := succ_bit_nat23 r hr i.val i.isLt
  have hb : r/2^(9-i.val)%2<2 := Nat.mod_lt _ (by norm_num)
  by_cases hc : ∀ k : Fin 10, i.val<k.val → (r/2^(9-k.val))%2≠0
  · have hc' := hall.mp hc
    by_cases h0 : r/2^(9-i.val)%2=0
    · have : ((r+1)%1024)/2^(9-i.val)%2≠0 := by rw [hn,if_pos hc']; omega
      rw [if_pos hc,if_pos h0,if_neg this]; norm_num
    · have : ((r+1)%1024)/2^(9-i.val)%2=0 := by rw [hn,if_pos hc']; omega
      rw [if_pos hc,if_neg h0,if_pos this]; norm_num
  · have hc' : ¬ (∀ k < 10, i.val<k → r/2^(9-k)%2≠0) := fun h => hc (hall.mpr h)
    by_cases h0 : r/2^(9-i.val)%2=0
    · have : ((r+1)%1024)/2^(9-i.val)%2=0 := by rw [hn,if_neg hc']; omega
      rw [if_neg hc,if_pos h0,if_pos this]; norm_num
    · have : ((r+1)%1024)/2^(9-i.val)%2≠0 := by rw [hn,if_neg hc']; omega
      rw [if_neg hc,if_neg h0,if_neg this]; norm_num

/-- Xor-12 point: the coordinates `xorPolynomial` read the bits of `r ^^^ 12`. -/
theorem xor_point_boolean23 (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact) (r : Nat)
    (hr : r<1024)
    (hp : ∀ i : Fin 10, (p i).eval x = if (r/2^(9-i.val))%2=0 then 0 else 1) (i : Fin 10) :
    (xorPolynomial p i).eval x =
      if ((r ^^^ 12)/2^(9-i.val))%2=0 then 0 else 1 := by
  unfold xorPolynomial
  have hx := xor_bit_nat23 r hr (9-i.val) (by omega)
  by_cases h67 : i.val=6 ∨ i.val=7
  · have hk : 9-i.val=2 ∨ 9-i.val=3 := by omega
    rw [ite_eq_left h67,Polynomial.eval_sub,Polynomial.eval_one,hp i,hx,ite_eq_left hk]
    by_cases h0 : (r/2^(9-i.val))%2=0
    · have : 1-(r/2^(9-i.val)%2)=1 := by omega
      simp [h0,this]
    · have : 1-(r/2^(9-i.val)%2)=0 := by omega
      simp [h0,this]
  · have hk : ¬(9-i.val=2 ∨ 9-i.val=3) := by omega
    rw [ite_eq_right h67,hp i,hx,ite_eq_right hk]

#print axioms carry_boolean23
#print axioms succ_bit_nat23
#print axioms xor_bit_nat23
#print axioms succ_point_boolean23
#print axioms xor_point_boolean23
end I3
