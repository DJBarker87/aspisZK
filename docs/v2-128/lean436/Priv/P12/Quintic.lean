import Priv.P12.Weights
import Priv.P10.Transform

noncomputable section
namespace V2.ZK.Packed.Eval.Five
open Sound Concrete Concrete.Fibre Honest.Trial
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
local notation "ι" => algebraMap M F
local notation "α" => AdjoinRoot.root quintic

abbrev Q := M × M × M × M × M
def one : Q := (1,0,0,0,0)

def mul (x y : Q) : Q :=
  let (a,b,c,d,e) := x
  let (f,g,h,i,j) := y
  let u := b*j+c*i+d*h+e*g
  let v := c*j+d*i+e*h
  let w := d*j+e*i
  let t := e*j
  (a*f+6*u,a*g+b*f+u+6*v,a*h+b*g+c*f+v+6*w,
    a*i+b*h+c*g+d*f+w+6*t,a*j+b*i+c*h+d*g+e*f+t)

def inj (x : Q) : F :=
  ι x.1 + ι x.2.1*α + ι x.2.2.1*α^2 + ι x.2.2.2.1*α^3 + ι x.2.2.2.2*α^4

theorem relation : (α : F)^5 - α - 6 = 0 := by
  have h : Polynomial.aeval (α : F) quintic = 0 := by
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  change Polynomial.aeval (α : F) (Polynomial.X^5 - Polynomial.X - Polynomial.C (6:M)) = 0 at h
  rw [map_sub,map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,map_ofNat] at h
  exact h

theorem unit : inj one = 1 := by simp [inj,one]
theorem plus (x y : Q) : inj (x+y) = inj x + inj y := by simp [inj]; ring
theorem minus (x y : Q) : inj (x-y) = inj x - inj y := by simp [inj]; ring

theorem times (x y : Q) : inj (mul x y) = inj x * inj y := by
  obtain ⟨a,b,c,d,e⟩ := x
  obtain ⟨f,g,h,i,j⟩ := y
  simp only [inj,mul,map_add,map_mul,map_ofNat]
  linear_combination -(ι b*ι j+ι c*ι i+ι d*ι h+ι e*ι g +
    (ι c*ι j+ι d*ι i+ι e*ι h)*α + (ι d*ι j+ι e*ι i)*α^2 + ι e*ι j*α^3) * relation

def digitAt (x : Q) (i : ℕ) :=
  if i = 0 then x.1 else if i = 1 then x.2.1 else if i = 2 then x.2.2.1
  else if i = 3 then x.2.2.2.1 else x.2.2.2.2

theorem expansion (x : Q) : inj x = ∑ i : Fin 5, ι (digitAt x i) * Base.basis i := by
  have b (i : Fin 5) : Base.basis i = (α : F)^i.val := by
    rw [Base.basis,Base.pb.basis_eq_pow]; rfl
  simp only [b]
  simp [Fin.sum_univ_succ,digitAt,inj]
  ring

theorem extract (x : Q) (i : Fin 5) : Base.proj i (inj x) = digitAt x i := by
  rw [expansion]
  simp only [← Algebra.smul_def,map_sum,map_smul,Base.proj,Base.basis,Module.Basis.coord_apply,
    Module.Basis.repr_self,Finsupp.single_apply,Base.index,Equiv.apply_eq_iff_eq]
  simp

#print axioms relation
#print axioms times
#print axioms expansion
#print axioms extract
end V2.ZK.Packed.Eval.Five
