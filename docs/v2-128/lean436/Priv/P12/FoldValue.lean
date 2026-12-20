import Priv.P12.Siblings

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.RO Honest Trial.Domain Concrete Concrete.Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
local notation "φ" => algebraMap M G

variable (p : Points) (i : Fin 21) (y : Y)

def evalFold (x : M) : G :=
  ∑ s : Fin 4, φ (line x s.val 8) * read (chan i s) y

theorem basisAt (x : M) (hx : nextX (nextX x) = nextX (nextX (p.node i))) (j : Fin 1024) :
    evalFold i ((unrestricted p).col j) x = p.alpha^(j.val%4) * φ (line x (j.val/4) 8) := by
  let s : Fin 4 := ⟨j.val/4%4,by omega⟩
  have eq (k : Fin 4) : read (chan i k) ((unrestricted p).col j) =
      if s = k then p.alpha^(j.val%4) * basis p i (4*(j.val/16)) else 0 := by
    rw [chan,Dependence.channel p j i _ k.isLt]; simp only [← Fin.val_inj,s]
  simp only [evalFold,eq,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [splitLine x (j.val/4),Nat.div_div_eq_div_mul,siblingLine x _ hx,map_mul]
  unfold Dependence.basis
  rw [← IsScalarTower.algebraMap_apply M F G,mul_left_comm]

def reduced (q : V G 1024) (k : Fin 256) : G :=
  ∑ r : Fin 4, p.alpha^r.val * q (finProdFinEquiv (k,r))

theorem evaluation (x : M) (hx : nextX (nextX x) = nextX (nextX (p.node i))) (q : V G 1024) :
    evalFold i ((unrestricted p).mulVecLin q) x =
      ∑ k : Fin 256, φ (line x k.val 8) * reduced p q k := by
  have dec : (unrestricted p).mulVecLin q =
      ∑ j : Fin 1024, q j • (unrestricted p).col j := by
    funext r
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Matrix.col_apply,mul_comm]
  rw [dec]
  have linear : evalFold i (∑ j : Fin 1024, q j • (unrestricted p).col j) x =
      ∑ j : Fin 1024, q j * evalFold i ((unrestricted p).col j) x := by
    simp only [evalFold,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [linear,← Equiv.sum_comp (finProdFinEquiv (m := 256) (n := 4)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [reduced,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have eq : (finProdFinEquiv (k,r)).val = 4*k.val+r.val := by simp [finProdFinEquiv]; omega
  rw [basisAt p i x hx,eq,show (4*k.val+r.val)/4 = k.val by omega,
    show (4*k.val+r.val)%4 = r.val by omega]
  ring

#print axioms basisAt
#print axioms evaluation
end V2.ZK.Campaign.Seeded.Online.Wire
