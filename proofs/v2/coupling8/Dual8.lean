import Weights8
import Certificate8
import Priv3.Priv.P12.Siblings
noncomputable section
namespace V2.Coupling.R3.Cert
open Sound Sound.RO Sound.RO.Exchange ZK3 ZK3.Concrete ZK3.Honest
open ZK3.Campaign.Seeded.Online Wire Wire.Joint ProverRefine2 ProverRefine4
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
attribute [local irreducible] Trial.Domain.factored Trial.Domain.rev Trial.Domain.power
  Wire.points Concrete.W

theorem nodeEq (q : Line₁) :
    replayNode (Exchange.line q).val = nextX (nextX (Trial.Domain.node q)) := by
  have e : (Exchange.line q).val / 4 * 4 = (Exchange.line (q.1,0)).val := by
    simp [Exchange.line,finProdFinEquiv]; omega
  rw [replayNode,replayLineZ,e]
  change nextX (nextX (Trial.Domain.node (q.1,0))) = _
  exact (fourth (q.1,0)).trans (fourth q).symm

theorem lineEq (q : Line₁) (j : ℕ) :
    Concrete.line (replayNode (Exchange.line q).val) j 6 =
    Concrete.line (Trial.Domain.node q) (4*j) 8 := by
  rw [nodeEq]
  unfold Concrete.line
  have shift (k : ℕ) : (4*j).testBit (k+1+1) = j.testBit k := by
    have t := Nat.testBit_two_pow_mul (i := 2) (a := j) (j := k+2)
    simpa using t
  have zero : (4*j).testBit 0 = false := Nat.testBit_two_pow_mul (i := 2) (a := j) (j := 0)
  have one : (4*j).testBit 1 = false := Nat.testBit_two_pow_mul (i := 2) (a := j) (j := 1)
  conv_rhs => rw [Finset.prod_range_succ',Finset.prod_range_succ']
  simp only [zero,one,shift,Bool.false_eq_true,ite_false,mul_one]
  apply Finset.prod_congr rfl
  intro k _
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
  rfl

variable (p : Points)
def circles (i : Fin 3) := ((1-p.t i^2)/(1+p.t i^2),2*p.t i/(1+p.t i^2))
def weightsAt (j : ℕ) :=
  ∑ k : Fin 8, dualRawWeightG p.x (circles p) k.val j p.alpha p.beta *
    algebraMap F G (p.kappa ^ k.val)

theorem relation (j : ℕ) (hj : j < 64) : weightsAt p j = relationWeight p j := by
  have r (k : Fin 8) (s : Fin 16) :=
    rawWeightF_eq_concrete_W p (circles p) (fun _ => rfl) k.val (16*j+s.val) k.isLt (by omega)
  simp only [weightsAt,dualRawWeightG,r,permVal,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  rw [Finset.sum_comm,relationWeight,← Fin.sum_univ_eq_sum_range
    (fun s => dualWeight p (16*j+s) * p.alpha^((4-s%4)%4) * p.beta^((4-s/4)%4)) 16,
    div_eq_inv_mul]
  rw [mul_one,div_eq_inv_mul]
  apply congrArg (fun x : G => (16 : G)⁻¹*x)
  apply Finset.sum_congr rfl
  intro s _
  rw [dualWeight,← Fin.sum_univ_eq_sum_range (fun k => p.kappa^k * Concrete.W p k (16*j+s.val)) 8]
  simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

local notation "e₀" => Cost2.v2EquivF_comp
variable (u : Prefix)
def lineAt (i : Fin 21) := Trial.Lines.sequence (challenges u) i.rev
def queryAt (j : ℕ) :=
  ∑ i : Fin 21, algebraMap F G (Wire.scalar e₀ u 222 ^ i.val) *
    algebraMap M G (Concrete.line (replayNode (Exchange.line (lineAt u i)).val) j 6)

theorem query (j : ℕ) : queryAt u j = queryWeight (challenges u) e₀ u j := by
  simp only [queryAt,lineEq,lineAt,queryWeight]

def replayDual (j : ℕ) := weightsAt (points e₀ (challenges u)) j +
  algebraMap F G (Wire.scalar e₀ u 225) * queryAt u j

theorem dual (j : ℕ) (hj : j < 64) : replayDual u j = dualAt u j := by
  rw [replayDual,relation _ j hj,query]; rfl

#print axioms nodeEq
#print axioms lineEq
#print axioms relation
#print axioms query
#print axioms dual
end V2.Coupling.R3.Cert
