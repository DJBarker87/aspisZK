import EarlyRows
noncomputable section
open scoped BigOperators
namespace I3
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def bitList42 {F : Type*} [Zero F] [One F] (n a : Nat) : List F :=
  List.ofFn (fun i : Fin n => if a/2^(n-1-i.val)%2=0 then 0 else 1)

theorem bit_period42 (a n k : Nat) (hk : k < n) :
    ((a+2^n)/2^k)%2 = (a/2^k)%2 := by
  have hpow : 2^n = (2^(n-k-1)*2)*2^k := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  rw [hpow, Nat.add_mul_div_right a (2^(n-k-1)*2) (by positivity)]
  exact Nat.add_mul_mod_self_right _ _ _

theorem bitList42_low {F : Type*} [Zero F] [One F] (n a : Nat) (ha : a < 2^n) :
    bitList42 (F := F) (n+1) a = 0 :: bitList42 n a := by
  rw [bitList42, List.ofFn_succ]
  have hhead : a/2^n%2=0 := by simp only [Nat.div_eq_of_lt ha, Nat.zero_mod]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, hhead, if_true]
  congr 1
  apply congrArg List.ofFn
  funext i
  have hi := i.isLt
  have hexp : n-i.succ.val = n-1-i.val := by simp only [Fin.val_succ]; omega
  rw [hexp]

theorem bitList42_high {F : Type*} [Zero F] [One F] (n a : Nat) (ha : a < 2^n) :
    bitList42 (F := F) (n+1) (a+2^n) = 1 :: bitList42 n a := by
  rw [bitList42, List.ofFn_succ]
  have hhead : (a+2^n)/2^n%2=1 := by
    have hp : 0 < (2:Nat)^n := by positivity
    have he := Nat.add_mul_div_left a 1 hp
    simp only [mul_one, Nat.div_eq_of_lt ha, zero_add] at he
    rw [he]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, hhead, show ¬(1:Nat)=0 by decide, if_false]
  congr 1
  apply congrArg List.ofFn
  funext i
  have hexp : n+1-1-i.succ.val = n-1-i.val := by simp only [Fin.val_succ]; omega
  change (if (a+2^n)/2^(n-i.succ.val)%2=0 then (0:F) else 1) = _
  rw [show n-i.succ.val = n-1-i.val by simp only [Fin.val_succ]; omega, bit_period42 a n (n-1-i.val) (by omega)]

#print axioms bit_period42
#print axioms bitList42_low
#print axioms bitList42_high
end I3
