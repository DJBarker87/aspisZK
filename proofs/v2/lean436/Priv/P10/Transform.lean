import Priv.P10.Base

noncomputable section
namespace V2.ZK.Concrete.Fibre.Base
open Sound Sound.RO Honest.Trial MvPolynomial Exchange.Payload
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

def cleared (p : Points) (i : Fin 119) (j : ℕ) : M :=
  if h : i.val < 35 then proj ⟨i.val/7,by omega⟩
    (scale p (i.val%7+1) * weights p (i.val%7) j)
  else leaf p (i.val-35) j

def matrix (p : Points) : Matrix (Fin 119) (Fin 221) M :=
  fun i k =>
    let j := column common k.val
    cleared p i j - (if inactive j then cleared p i 1023 else 0)

def pos (i : Fin 119) (k : Fin 5) : Fin 119 := ⟨7*k.val+i.val%7,by omega⟩
def transform (p : Points) : Matrix (Fin 119) (Fin 119) M :=
  fun i => if h : i.val < 35 then ∑ k : Fin 5, Pi.single (pos i k)
    (proj ⟨i.val/7,by omega⟩ (scale p (i.val%7+1) * basis k)) else Pi.single i 1

theorem recover (z t : F) (i : Fin 5) :
    ∑ k, proj i (t * basis k) * proj k z = proj i (t * z) := by
  conv_rhs => rw [← unpack z,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm,component]

theorem expansion (p : Points) (i : Fin 119) (j : ℕ) :
    ∑ l : Fin 119, transform p i l * baseEntry p l.val j = cleared p i j := by
  have one (c : M) (a : Fin 119) :
      ∑ l : Fin 119, (Pi.single a c : Fin 119 → M) l * baseEntry p l.val j =
        c * baseEntry p a.val j := by simp [Pi.single_apply]
  simp only [transform,cleared]
  split
  · simp only [Finset.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [one]
    refine Eq.trans ?_ (recover (weights p (i.val%7) j) (scale p (i.val%7+1)) ⟨i.val/7,by omega⟩)
    apply Finset.sum_congr rfl
    intro k _
    have lt : (pos i k).val < 35 := by simp only [pos]; omega
    have m : (pos i k).val % 7 = i.val%7 := by simp only [pos]; omega
    have d : (pos i k).val / 7 = k.val := by simp only [pos]; omega
    rw [baseEntry,if_pos lt,m,d,coefficient]
  · rw [one,one_mul,baseEntry,if_neg (by assumption)]

attribute [local irreducible] column
theorem identity (p : Points) : matrix p = transform p * traceMatrix p := by
  ext i k
  simp only [matrix,Matrix.mul_apply,traceMatrix,mul_sub,Finset.sum_sub_distrib,expansion]
  split <;> simp only [expansion,mul_zero,Finset.sum_const_zero]

theorem traceMinor (p : Points) (c : Fin 119 → Fin 221)
    (nz : ((matrix p).submatrix id c).det ≠ 0) : Dependence.Minor (traceMatrix p) 119 := by
  have eq : (matrix p).submatrix id c = transform p * (traceMatrix p).submatrix id c := by
    rw [identity]
    rfl
  rw [eq,Matrix.det_mul] at nz
  exact ⟨id,c,(mul_ne_zero_iff.mp nz).2⟩

theorem agrees (e : Fin orderF ≃ F) (w : Pool) (ok : circleOK e w) :
    matrix (sample (Sampling.coords e w)) = matrix (fixedPoints e w) := by
  let u := sample (Sampling.coords e w)
  let v := fixedPoints e w
  have x : u.x = v.x := by
    funext i
    let l : Fin 18 := ⟨i.val+3,by omega⟩
    change vector _ l = _
    rw [valid e w l (by change i.val+3 < 13; omega),Sampling.draw,
      dif_neg (show ¬ l.val < 3 by change ¬i.val+3 < 3; omega)]
    simp only [l,Nat.add_sub_cancel]
    rfl
  have t : u.t = v.t := by
    funext i
    let l : Fin 18 := ⟨i.val,by omega⟩
    have hc : circles e w.1.1 ≠ none := ok
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hc
    change vector (Sampling.coords e w) l = _
    rw [valid e w l (by change i.val < 13; omega),Sampling.draw,dif_pos (show l.val < 3 from i.isLt)]
    simp only [v,fixedPoints,atNodes,pointsOf,remaining,hy,Option.map_some,Option.getD_some]
    exact Sampling.agreed e w.1.1 y hy i
  have l : u.node = v.node := rfl
  change matrix u = matrix v
  ext i k
  simp only [matrix,cleared,scale,weights,shifted,leaf,x,t,l]

#print axioms expansion
#print axioms identity
#print axioms traceMinor
#print axioms agrees
end V2.ZK.Concrete.Fibre.Base
