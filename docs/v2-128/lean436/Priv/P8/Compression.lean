import Priv.P8.Coordinates

noncomputable section
namespace V2.ZK.Concrete
open Sound LinearMap Module
open scoped Classical V2.Sound.Concrete
variable (p : Points)
abbrev JointSpace := V F 600

def entry (i : ℕ) (h : i < 600) : JointSpace →ₗ[F] F := LinearMap.proj ⟨i,h⟩

def collapse : JointSpace →ₗ[F] V G 254 :=
  LinearMap.pi fun i : Fin 254 =>
    if h : i.val < 92 then
      ((entry i.val (by omega)).smulRight (p.g 0) +
       (entry (92+i.val) (by omega)).smulRight (p.g 1)) +
       (entry (184+i.val) (by omega)).smulRight (p.g 2)
    else unpack.comp ((entry (276+2*(i.val-92)) (by omega)).prod
      (entry (277+2*(i.val-92)) (by omega)))

def third : JointSpace →ₗ[F] V F 92 :=
  LinearMap.pi fun i : Fin 92 => entry (184+i.val) (by omega)

theorem faithful (onto : Function.Surjective (basisPair p)) :
    Function.Injective ((collapse p).prod third) := by
  intro x y he
  have e := congrArg Prod.fst he
  have d (i : Fin 92) : x ⟨184+i.val,by omega⟩ = y ⟨184+i.val,by omega⟩ :=
    congrFun (congrArg Prod.snd he) i
  have ab (i : Fin 92) : (x ⟨i.val,by omega⟩,x ⟨92+i.val,by omega⟩) =
      (y ⟨i.val,by omega⟩,y ⟨92+i.val,by omega⟩) := by
    have t : collapse p x ⟨i.val,by omega⟩ = collapse p y ⟨i.val,by omega⟩ :=
      congrFun e _
    simp only [collapse,pi_apply,dif_pos i.isLt,LinearMap.add_apply,smulRight_apply,entry,proj_apply,d i] at t
    exact pairInj onto (add_right_cancel t)
  have cd (n : ℕ) (hn : n < 162) :
      (x ⟨276+2*n,by omega⟩,x ⟨277+2*n,by omega⟩) =
      (y ⟨276+2*n,by omega⟩,y ⟨277+2*n,by omega⟩) := by
    have t : collapse p x ⟨92+n,by omega⟩ = collapse p y ⟨92+n,by omega⟩ := congrFun e _
    simp only [collapse,pi_apply,dif_neg (show ¬92+n < 92 by omega),Nat.add_sub_cancel_left] at t
    exact unpackInj t
  funext i
  rcases i with ⟨i,hi⟩
  by_cases a : i < 92
  · exact congrArg Prod.fst (ab ⟨i,a⟩)
  by_cases b : i < 184
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a)
    exact congrArg Prod.snd (ab ⟨k,by omega⟩)
  by_cases c : i < 276
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt b)
    exact d ⟨k,by omega⟩
  let n := (i-276)/2
  have lt : n < 162 := by unfold n; omega
  rcases (show i = 276+2*n ∨ i = 277+2*n by unfold n; omega) with h|h
  · simp only [h]; exact congrArg Prod.fst (cd n lt)
  · simp only [h]; exact congrArg Prod.snd (cd n lt)

def unrestricted : Matrix (Fin 254) (Fin 1024) G := fun i j =>
  if i.val < 92 then algebraMap F G (W p i j) else L p (i.val-92) j

def groupOf (k : Fin 3072) : Fin 3 := ⟨k.val/1024,by omega⟩
def withinCol (k : Fin 3072) : Fin 1024 := ⟨k.val%1024,by omega⟩

attribute [local irreducible] W L
theorem collapsed (k : Fin 3072) :
    collapse p ((jointMatrix p).col k) =
    p.g (groupOf k) • (unrestricted p).col (withinCol k) := by
  funext i
  by_cases h : i.val < 92
  · have g : k.val / 1024 < 3 := by omega
    simp only [collapse,pi_apply,dif_pos h,LinearMap.add_apply,smulRight_apply,entry,proj_apply,
      Matrix.col_apply,jointMatrix,if_pos (show i.val < 276 by omega),
      if_pos (show 92+i.val < 276 by omega),if_pos (show 184+i.val < 276 by omega),
      Nat.div_eq_of_lt h,show (92+i.val)/92 = 1 by omega,show (184+i.val)/92 = 2 by omega,
      Nat.mod_eq_of_lt h,show (92+i.val)%92 = i.val by omega,show (184+i.val)%92 = i.val by omega,
      Pi.smul_apply,unrestricted,if_pos h,withinCol,Algebra.smul_def]
    generalize hg : groupOf k = a
    have eq : k.val / 1024 = a.val := congrArg Fin.val hg
    fin_cases a <;> simp [eq,mul_comm]
  · let n := i.val - 92
    simp only [collapse,pi_apply,dif_neg h,comp_apply,LinearMap.prod_apply,Function.prod,entry,proj_apply,Matrix.col_apply,
      jointMatrix,if_neg (show ¬276+2*n < 276 by omega),if_neg (show ¬277+2*n < 276 by omega),
      show (276+2*n-276)/2 = n by omega,show (277+2*n-276)/2 = n by omega,
      show (276+2*n)%2 = 0 by omega,show (277+2*n)%2 = 1 by omega,
      Pi.smul_apply,unrestricted,if_neg h,withinCol,smul_eq_mul,← show n = i.val-92 from rfl]
    rw [recover]; rfl

#print axioms faithful
#print axioms collapsed
end V2.ZK.Concrete
