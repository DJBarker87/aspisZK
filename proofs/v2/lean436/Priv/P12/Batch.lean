import Priv.P12.FoldOpen

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.IOP Sound.RO Honest Concrete Concrete.Fibre
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
local notation "ι" => algebraMap M F
local notation "φ" => algebraMap F G

def baseWeight (b : Base M) (c : Fin 27) (i : Fin 92) : F :=
  if i.val = 0 then 0 else if h : i.val < 8 then
    ∑ k : Fin 5, b c ⟨i.val-1+7*k.val,by omega⟩ • Base.basis k
  else ι (b c ⟨35+(i.val-8),by omega⟩)

variable (p : Points) (t : IOP.Witness M) (c : Fin 27)
def weighted (i : Fin 92) := ∑ j : Fin 1024, W p i j * ι (coeffs t c j)

theorem baseSum (i : Fin 119) :
    Concrete.full p t c i = ∑ j : Fin 1024, baseEntry p i j * coeffs t c j := by
  simp only [Concrete.full,Concrete.observe,LinearMap.pi_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,coeffs]

theorem byComponent (i : Fin 92) (lo : i.val ≠ 0) (hi : i.val < 8) (k : Fin 5) :
    Concrete.full p t c ⟨i.val-1+7*k.val,by omega⟩ = Base.proj k (weighted p t c i) := by
  rw [baseSum,weighted,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [baseEntry,if_pos (by omega : i.val-1+7*k.val < 35),
    show (i.val-1+7*k.val)%7 = i.val-1 by omega,
    show (i.val-1+7*k.val)/7 = k.val by omega,Base.coefficient,
    W,if_neg lo,if_pos hi]
  rw [mul_comm _ (ι _),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem weightRecovered (i : Fin 92) (balanced : weighted p t c 0 = 0) :
    baseWeight (Concrete.full p t) c i = weighted p t c i := by
  unfold baseWeight
  split
  next he => rw [show i = 0 by ext; exact he,balanced]
  next lo =>
    split
    next hi =>
      simp only [byComponent p t c i lo hi,Base.component]
      exact Base.unpack _
    next hi =>
      rw [baseSum,map_sum,weighted]
      apply Finset.sum_congr rfl
      intro j _
      simp only [baseEntry,if_neg (by omega : ¬35+(i.val-8) < 35),
        show 35+(i.val-8)-35 = i.val-8 by omega,map_mul,W,if_neg lo,if_neg hi]

def combine (g : Fin 27 → G) (b : Base M) (i : Fin 92) :=
  ∑ c : Fin 27, g c * φ (baseWeight b c i)

def batchBase (g : Fin 27 → G) (t : IOP.Witness M) (j : Fin 1024) :=
  ∑ c : Fin 27, g c * φ (ι (coeffs t c j))

theorem reference (g : Fin 27 → G) (h : ∀ d, weighted p t d 0 = 0) :
    combine g (Concrete.full p t) = outputW p (batchBase g t) := by
  funext i
  simp only [combine,weightRecovered p t _ i (h _),weighted,map_sum,map_mul,
    outputW,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,unrestricted,if_pos i.isLt,
    batchBase,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  ring

#print axioms byComponent
#print axioms weightRecovered
#print axioms reference
end V2.ZK.Campaign.Seeded.Online.Wire
