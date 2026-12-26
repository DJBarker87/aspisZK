import d1sound.Base
noncomputable section
namespace V2.Sound.IOP.Payment.Builder12
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def digit (x i : ℕ) := (x / 2^i) % 2

theorem split (x n : ℕ) :
    (∑ i : Fin n, 2^i.val * digit x i.val) + 2^n * (x / 2^n) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,Fin.val_last,pow_succ,← Nat.div_div_eq_div_mul,
      add_assoc,mul_assoc,← mul_add,digit,Nat.mod_add_div]
    exact ih

theorem decode (x : ℕ) (h : x < 2^30) (v : State)
    (get : ∀ i < 30, v i = (digit x i : F)) :
    binaryValue v = (x : F) ∧ ∀ i, bits v i = 0 := by
  constructor
  · have a := split x 30
    rw [Nat.div_eq_of_lt h,mul_zero,add_zero] at a
    unfold binaryValue
    have lift := congrArg (fun t : ℕ => (t : F)) a
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at lift
    refine Eq.trans (Finset.sum_congr rfl ?_) lift
    intro i _
    rw [get i.val i.isLt]
  · intro i
    unfold bits
    split
    next hi =>
      rw [get _ hi]
      have h : digit x i = 0 ∨ digit x i = 1 := by unfold digit; omega
      rcases h with h|h <;> simp [h]
    · rfl

-- Row offsets are 0, 1 and xor 12. Unwritten padding cells remain zero.
def limb (x n : ℕ) : State := fun i =>
  if i < 10 then (digit x (10*n+i) : F) else if i = 10 ∧ n = 0 then x else 0

theorem amountRows (x : ℕ) (h : x < 2^30) (i : ℕ) :
    amount (limb x 0) (limb x 1) (limb x 2) i = 0 := by
  let v : State := fun j => if j < 10 then limb x 0 j else
    if j < 20 then limb x 1 (j-10) else limb x 2 (j-20)
  have read (j : ℕ) (hj : j < 30) : v j = (digit x j : F) := by
    unfold v limb
    split_ifs <;> first | omega | congr 2 <;> omega
  obtain ⟨eq,b⟩ := decode x h v read
  change (if i = 30 then limb x 0 10 - binaryValue v else
    if i = 31 then limb x 1 10 else if i = 32 then limb x 2 10 else bits v i) = 0
  rw [eq,b]
  simp [limb]

def partialLow (x y : ℕ) : State := fun j =>
  if j = 0 then x else if j = 1 then y else if j = 2 then ((x-y : ℕ) : F)
  else (digit (x-y) (j-3) : F)
def partialHigh (x y z : ℕ) : State := fun j =>
  if j = 0 then ((x-y : ℕ) : F) else if j = 1 then z
  else (digit (x-y) (j+14) : F)

theorem valueRows (s : Statement) (x y z fee : ℕ) (h : x < 2^30)
    (sum : y+z+fee = x) (hf : algebraMap M F s.fee = (fee : F)) (i : ℕ) :
    conservation s (partialLow x y) (partialHigh x y z) i = 0 := by
  let v : State := fun j => if j < 16 then partialLow x y (3+j) else partialHigh x y z (j-14)
  have read (j : ℕ) (_ : j < 30) : v j = (digit (x-y) j : F) := by
    unfold v partialLow partialHigh
    split_ifs <;> first | omega | congr 2 <;> omega
  obtain ⟨eq,b⟩ := decode (x-y) (by omega) v read
  change (if i = 30 then partialLow x y 2 - binaryValue v else
    if i = 33 then partialLow x y 0 - partialLow x y 1 - partialLow x y 2 else
    if i = 34 then partialHigh x y z 0 - partialHigh x y z 1 - algebraMap M F s.fee
    else bits v i) = 0
  rw [eq,b,hf]
  have nat : x-y = z+fee := by omega
  have xf : (x:F) = (y:F) + z + fee := by rw [← sum,Nat.cast_add,Nat.cast_add]
  simp only [partialLow,partialHigh,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,
    one_ne_zero,ite_true,ite_false,nat,xf,Nat.cast_add]
  split_ifs <;> ring

def pathRow (b : Bool) (d : State) : State :=
  fun i => if i = 0 then if b then 1 else 0 else d (i-1)
def ordered (b : Bool) (d a : State) : State :=
  fun i => if i < 10 then (if b then a else d) i else (if b then d else a) (i-10)

theorem pathRows (b : Bool) (d a : State) (i : ℕ) :
    path (pathRow b d) (ordered b d a) i = 0 := by
  cases b <;> simp only [path,pathRow,ordered,Bool.false_eq_true,ite_true,ite_false]
  all_goals split_ifs <;> try omega
  all_goals simp [show i - 1 - 10 = i - 10 - 1 by omega]

theorem occupancy (b c : Bool) (ok : c = true → b = true) (i : ℕ) :
    occupancyB3 (fun j => if (if j = 0 then b else c) then 1 else 0) i = 0 := by
  cases c
  · cases b <;> simp [occupancyB3]
  · simp [occupancyB3,ok rfl]

#print axioms split
#print axioms decode
#print axioms amountRows
#print axioms valueRows
#print axioms pathRows
#print axioms occupancy
end V2.Sound.IOP.Payment.Builder12
