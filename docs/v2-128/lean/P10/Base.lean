import P10.Degrees

noncomputable section
namespace V2.ZK.Concrete.Fibre.Base
open Sound Sound.RO Honest.Trial MvPolynomial Exchange.Payload
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

theorem substitution {K : Type} [Field K] {n m : ℕ} (P : MvPolynomial (Fin n) K)
    (f : Fin n → MvPolynomial (Fin m) K) (d : ∀ i, (f i).totalDegree ≤ 1) :
    ∃ Q : MvPolynomial (Fin m) K, Q.totalDegree ≤ P.totalDegree ∧
      ∀ x, eval x Q = eval (fun i => eval x (f i)) P := by
  refine ⟨∑ s ∈ P.support, C (MvPolynomial.coeff s P) *
    s.prod (fun i k => f i ^ k),?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro s hs
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add,Finsupp.prod]
    apply (totalDegree_finsetProd _ _).trans
    apply le_trans _ (le_totalDegree hs)
    exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (d i)).trans_eq (Nat.mul_one _))
  intro x
  conv_rhs => rw [as_sum P]
  simp only [map_sum,map_mul,eval_C,eval_monomial,Finsupp.prod,map_prod,map_pow]

abbrev Vec := Fin 65 → M
abbrev Pol := MvPolynomial (Fin 65) F
local notation "ι" => algebraMap M F
def pb := AdjoinRoot.powerBasis quintic_irreducible.ne_zero
theorem dim : pb.dim = 5 := (AdjoinRoot.powerBasis_dim _).trans degree_f
def index (i : Fin 5) := (finCongr dim).symm i
def basis (i : Fin 5) := pb.basis (index i)
def proj (i : Fin 5) : F →ₗ[M] M := pb.basis.coord (index i)

theorem component (z : F) (i : Fin 5) : proj i z = quinticBasis z i := rfl

theorem unpack (z : F) : ∑ i, quinticBasis z i • basis i = z := by
  have t := pb.basis.sum_repr z
  rw [← Equiv.sum_comp (finCongr dim).symm] at t
  exact t

theorem coefficient (z : F) (i : Fin 5) :
    coord quintic_irreducible.ne_zero z i.val = proj i z := by
  have lt : i.val < pb.dim := by rw [dim]; exact i.isLt
  rw [coord]
  exact (dif_pos lt).trans rfl

def variableAt (i : Fin 18) : Pol :=
  if h : i.val < 13 then
    ∑ k : Fin 5, X (Sampling.loc.symm (⟨i.val,h⟩,k)) * C (basis k) else 0

theorem linear (i) : (variableAt i).totalDegree ≤ 1 := by
  unfold variableAt
  split
  · apply totalDegree_finsetSum_le
    intro k _
    apply (totalDegree_mul _ _).trans
    simp
  · simp

def vector (x : Vec) (i : Fin 18) := eval (ι ∘ x) (variableAt i)
def sample (x : Vec) := artificial (vector x)

theorem valid (e : Fin orderF ≃ F) (w : Pool) (i : Fin 18) (h : i.val < 13) :
    vector (Sampling.coords e w) i = Sampling.draw e w i := by
  simp only [vector,variableAt,dif_pos h,map_sum,map_mul,eval_X,eval_C,Function.comp_apply,
    Sampling.coords,Sampling.groupAt,Equiv.apply_symm_apply]
  refine Eq.trans ?_ (unpack (Sampling.draw e w i))
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def]
  rfl

theorem entry (e : Fin orderF ≃ F) (r j : ℕ) (hr : r < 7) (k : Fin 5) :
    ∃ f : MvPolynomial (Fin 65) M, f.totalDegree ≤ rowCost r ∧
      ∀ x, eval x f = proj k (scale (sample x) (r+1) * weights (sample x) r j) := by
  obtain ⟨p,d,v⟩ := sharp e r j hr
  obtain ⟨q,dq,eq⟩ := substitution p variableAt linear
  obtain ⟨f,df,ef⟩ := descend q (proj k)
  refine ⟨f,df.trans (dq.trans d),fun x => ?_⟩
  rw [ef,eq]
  exact congrArg (proj k) (v (.inr (vector x)) trivial)

#print axioms substitution
#print axioms coefficient
#print axioms valid
#print axioms entry
end V2.ZK.Concrete.Fibre.Base
