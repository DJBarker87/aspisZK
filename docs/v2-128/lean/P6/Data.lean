import P6.Project
import P6.Run
import P5.Extract

namespace V2.Dense.Metered
open Sound Sound.IOP

def failures {I : Type} [Fintype I] (p : I → Bool) :=
  ∑ i, if p i then (0:ℕ) else 1

theorem noFailures {I : Type} [Fintype I] (p : I → Bool) :
    failures p = 0 ↔ ∀ i, p i = true := by
  simp [failures,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

variable {B E : Type} [Field E] [DecidableEq E] [DecidableEq (Polynomial E)]

def inspect (zero : Polynomial E) (R : Relation B E) (a : Witness B) :=
  failures (fun i : IOP.Row × Fin 31 => decide (R.lanes a i.1 i.2 = 0)) +
  failures (fun i : Link => decide (R.copies a i = zero))

theorem valid (R : Relation B E) (a : Witness B) : inspect 0 R a = 0 ↔ Valid R a := by
  simp only [inspect,Nat.add_eq_zero_iff,noFailures,decide_eq_true_eq,Prod.forall,Valid]

theorem size : Fintype.card (IOP.Row × Fin 31) + Fintype.card Link = 31877 := by simp

open scoped Classical V2.Sound.Concrete
noncomputable section
local notation "m" => Record.excluded
variable (D : Geometry M F G) (T : Messages M F G) (w : Coins D m)
  (perm : IOP.Row ≃ IOP.Row) (R : Relation M F)

def data : Data M G where
  good i := decide (IOP.left D m T w i = 0 ∧ IOP.right D m T w i = 0)
  left i j := (D.line.poly (Pi.single j 1)).eval (D.nodes.y i)
  right i j := observation D T j.1 j.2 i
  down := project
  move := perm
  check a := decide (inspect 0 R a = 0)

theorem agreement : Agreement D m T w perm R (data D T w perm R) := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ => rfl,projected D,fun _ => rfl,?_⟩
  · intro i
    simp only [data,decide_eq_true_eq,IOP.support,Finset.mem_filter,Finset.mem_univ,true_and]
  · intro a
    simp only [data,decide_eq_true_eq,valid]

#print axioms noFailures
#print axioms valid
#print axioms size
#print axioms agreement
end
end V2.Dense.Metered
