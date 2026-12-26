import ClientB3
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std Sound Sound.IOP Sound.IOP.Payment Coupling.R3.Witness
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

def required (r : Nat) :=
  (r / 16 < 57 ∧ r % 16 ≤ 12) ∨
  (57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1) ∨
  r = 1008 ∨ r = 1010 ∨ r = 1012 ∨ r = 1014

theorem outside (s : Statement) (D : Geometry M F G) (a : Args) (h : ValidInput a)
    (r : Nat) (off : ¬required r) (i : Nat) :
    paymentD1 s r (cell (matrix D (made a h)) r) (cell (matrix D (made a h)) (r+1))
      (cell (matrix D (made a h)) (r ^^^ 12)) i = 0 := by
  unfold required at off
  unfold paymentD1
  split
  · split
    · subst r; exact occupancyValid D a h i
    split
    · have big : 57 ≤ r / 16 := by omega
      unfold initialD1 fixedD1 Payment.note Payment.node
      split
      · omega
      split
      · omega
      rfl
    rfl
  split
  · split
    · omega
    split
    · omega
    rfl
  split
  · split
    · omega
    split
    · omega
    rfl
  split
  · unfold digests
    dsimp only
    split
    · split_ifs <;> first | omega | simp
    split
    · split <;> split
      all_goals first | omega | rfl
    rfl
  unfold scalar
  split_ifs <;> first | omega | rfl

theorem outsideLanes (s : Statement) (D : Geometry M F G) (a : Args) (h : ValidInput a)
    (i : Row) (off : ¬required (number i).val) (j : Fin 31) :
    Pin3.lanes s (matrix D (made a h)) i j = 0 := by
  unfold Pin3.lanes
  dsimp only
  split
  · unfold poseidon
    split
    · unfold required at off; omega
    rfl
  simp only [pack,Pin3.payment,outside s D a h _ off,mul_zero,Finset.sum_const_zero]

#print axioms outsideLanes
end V2.ClientProof.Construction
