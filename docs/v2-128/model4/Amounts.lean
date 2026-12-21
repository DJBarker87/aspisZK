import model4.Digests

noncomputable section
namespace V2Model.Withdrawal
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.ZK3.P15 (bitM bitM_sq_sub binaryValue_bitM)
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem binary (n : ℕ) (v : State)
    (eq : ∀ i < 30, v i = algebraMap M F (bitM n i))
    (bin : ∑ j : Fin 30, (2 : M)^j.val * bitM n j.val = (n : M)) :
    binaryValue v = algebraMap M F (n : M) ∧ ∀ i, bits v i = 0 := by
  constructor
  · rw [← binaryValue_bitM n bin]
    exact Finset.sum_congr rfl fun j _ => by rw [eq j.val j.isLt]
  intro i
  unfold bits
  split
  · rw [eq i (by assumption),bitM_sq_sub]
  rfl

variable {w : Witness M} (h : covers w)
local notation "A" => ordered V2.Sound.Geom.v2Geometry w
include h

theorem tailCell {r c : ℕ} (hr : 912 ≤ r) (hr' : r < 1023) (hc : c < 24) :
    cell A r c = algebraMap M F (value r c : M) :=
  readCell allCertified h hr' (Or.inl (by omega)) hc

theorem amountOf (r n i : ℕ) (hr : 912 ≤ r) (hr' : r+1 < 1023)
    (hx : 912 ≤ r ^^^ 12) (hx' : r ^^^ 12 < 1023)
    (a : value r 10 = n) (b : value (r+1) 10 = 0) (c : value (r ^^^ 12) 10 = 0)
    (vals : ∀ j : Fin 30,
      (if j.val < 10 then (value r j.val : M) else if j.val < 20 then
        (value (r+1) (j.val-10) : M) else (value (r ^^^ 12) (j.val-20) : M)) = bitM n j.val)
    (bin : ∑ j : Fin 30, (2 : M)^j.val * bitM n j.val = (n : M)) :
    Payment.amount (cell A r) (cell A (r+1)) (cell A (r ^^^ 12)) i = 0 := by
  let v : State := fun j => if j < 10 then cell A r j else if j < 20 then
    cell A (r+1) (j-10) else cell A (r ^^^ 12) (j-20)
  have eq (j : ℕ) (hj : j < 30) : v j = algebraMap M F (bitM n j) := by
    have e := vals ⟨j,hj⟩
    dsimp only at e
    unfold v
    rw [← e]
    split_ifs
    · exact tailCell h hr (by omega) (by omega)
    · exact tailCell h (by omega) hr' (by omega)
    exact tailCell h hx hx' (by omega)
  obtain ⟨u,t⟩ := binary n v eq bin
  unfold Payment.amount
  dsimp only
  split_ifs
  · rw [tailCell h hr (by omega) (by decide),a,sub_eq_zero]; exact u.symm
  · rw [tailCell h (by omega) hr' (by decide),b,Nat.cast_zero,map_zero]
  · rw [tailCell h hx hx' (by decide),c,Nat.cast_zero,map_zero]
  exact t i

theorem amounts (r i : ℕ) (hr : r = 1008 ∨ r = 1010 ∨ r = 1012) :
    Payment.amount (cell A r) (cell A (r+1)) (cell A (r ^^^ 12)) i = 0 := by
  rcases hr with rfl|rfl|rfl
  · apply amountOf h 1008 1000 <;> decide
  · apply amountOf h 1010 700 <;> decide
  · apply amountOf h 1012 263 <;> decide

theorem balance (i : ℕ) : conservation stmt (cell A 1014) (cell A 1015) i = 0 := by
  let v : State := fun j => if j < 16 then cell A 1014 (3+j) else cell A 1015 (j-14)
  have vals : ∀ j : Fin 30, (if j.val < 16 then (value 1014 (3+j.val) : M)
      else (value 1015 (j.val-14) : M)) = bitM 300 j.val := by decide
  have eq (j : ℕ) (hj : j < 30) : v j = algebraMap M F (bitM 300 j) := by
    have e := vals ⟨j,hj⟩
    dsimp only at e
    unfold v
    rw [← e]
    split <;> exact tailCell h (by decide) (by decide) (by omega)
  obtain ⟨u,t⟩ := binary 300 v eq (by decide)
  unfold conservation
  dsimp only
  split_ifs
  · rw [tailCell h (by decide) (by decide) (by decide),sub_eq_zero]
    exact u.symm
  · rw [tailCell h (by decide) (by decide) (by decide),
        tailCell h (by decide) (by decide) (by decide),
        tailCell h (by decide) (by decide) (by decide),← map_sub,← map_sub,
        show (value 1014 0 : M)-value 1014 1-value 1014 2 = 0 by decide,map_zero]
  · rw [tailCell h (by decide) (by decide) (by decide),
        tailCell h (by decide) (by decide) (by decide),← map_sub,← map_sub,
        show (value 1015 0 : M)-value 1015 1-stmt.fee = 0 by decide,map_zero]
  exact t i

#print axioms amounts
#print axioms balance
end V2Model.Withdrawal
