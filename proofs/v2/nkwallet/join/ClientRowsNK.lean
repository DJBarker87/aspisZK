import nkwallet.join.ClientB3NK
import nkmodel.Base
import ClientRows

noncomputable section
namespace V2.ClientProof.Construction.NK
open Aeneas Aeneas.Std Sound Sound.IOP Sound.IOP.Payment Coupling.R3.Witness
open V2.ClientProof V2.ClientProof.NK V2.ClientProof.Construction
open V2Model.NK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

theorem outsideNK (s : Statement) (D : Geometry M F G) (a : ArgsNK) (h : ValidInputNK a)
    (r : Nat) (off : ¬required r) (i : Nat) :
    paymentNK s r (cell (matrix D (madeNK a h)) r) (cell (matrix D (madeNK a h)) (r + 1))
      (cell (matrix D (madeNK a h)) (r ^^^ 12)) i = 0 := by
  unfold required at off
  unfold paymentNK
  split
  · split
    · subst r; exact occupancyValidNK D a h i
    split
    · have big : 57 ≤ r / 16 := by omega
      unfold initialNK fixedNK Payment.note Payment.node
      split
      · omega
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

theorem outsideLanesNK (s : Statement) (D : Geometry M F G) (a : ArgsNK) (h : ValidInputNK a)
    (i : Row) (off : ¬required (number i).val) (j : Fin 31) :
    lanesNK s (matrix D (madeNK a h)) i j = 0 := by
  unfold lanesNK
  dsimp only
  split
  · unfold poseidon
    split
    · unfold required at off; omega
    rfl
  simp only [pack, outsideNK s D a h _ off, mul_zero, Finset.sum_const_zero]

#print axioms outsideNK
#print axioms outsideLanesNK
end V2.ClientProof.Construction.NK
