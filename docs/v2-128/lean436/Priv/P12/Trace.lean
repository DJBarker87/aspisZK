import Priv.P12.Circle
import Priv.P12.Cells

noncomputable section
namespace V2.ZK.Packed.Eval.Five
open Sound Concrete Concrete.Fibre Honest.Trial
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
local notation "p" => Base.sample Packed.vector

def weight (r j : ℕ) :=
  if r < 3 then earlyQ r j else if r = 3 then maskQ j else lateQ r j

theorem weight_eq (r j : ℕ) (hi : r < 7) :
    scale p (r+1) * weights p r j = inj (weight r j) := by
  unfold weight
  split
  next h =>
    rw [scale,if_neg (by omega),one_mul,earlyQ_eq _ _ h]
  split
  next h =>
    subst r
    rw [scale,if_neg (by omega),one_mul,maskQ_eq]
  exact lateQ_eq _ _ (by omega) hi

def base (i j : ℕ) :=
  if i < 35 then digitAt (weight (i%7) j) (i/7) else channel (i-35) j

theorem base_eq (i : Fin 119) (j : ℕ) : Base.cleared p i j = base i j := by
  unfold Base.cleared base
  split
  next h => rw [weight_eq _ _ (by omega),extract]
  next h =>
    simp only [channel,leaf,basis_eq,Base.sample,artificial,fixedNodes]

def trCell (i j : ℕ) :=
  let t := column common (Trace.columns.getD j 0 % 221)
  base i t - (if inactive t then base i 1023 else 0)

theorem trEntry (i j : Fin 119) :
    Base.matrix p i (select Trace.columns j) = trCell i j := by
  simp only [Base.matrix,base_eq]
  rfl

#print axioms weight_eq
#print axioms base_eq
#print axioms trEntry
end V2.ZK.Packed.Eval.Five
