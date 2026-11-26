import GuardModelPrefixDegree

/-! G1 algebraic closure. Finite cube sums are handled symbolically; no
specific Boolean carrier is enumerated. -/
noncomputable section
namespace PTOP.GuardModel
open Polynomial PTOP.EarlyRows
open scoped BigOperators

 theorem prefixDegree_zero {F : Type*} [Field F] (n : Nat) :
    PrefixDegree n (fun _ : List F => 0) := by
  intro x q hx
  refine ⟨0,by simp,?_⟩
  intro X
  have hz : ∀ q, cube q (fun _ : List F => 0)=0 := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => simpa only [cube,ih,zero_add]
  simp [hz]

 theorem prefixDegree_add {F : Type*} [Field F] {n : Nat}
    (O Q : List F → F) (hO : PrefixDegree n O) (hQ : PrefixDegree n Q) :
    PrefixDegree n (fun s => O s+Q s) := by
  intro x q hx
  obtain ⟨p,hp,he⟩ := hO x q hx
  obtain ⟨r,hr,hf⟩ := hQ x q hx
  refine ⟨p+r,lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hp hr),?_⟩
  intro X
  rw [Polynomial.eval_add,he,hf,cube_add]

 theorem prefixDegree_smul {F : Type*} [Field F] {n : Nat}
    (a : F) (O : List F → F) (hO : PrefixDegree n O) :
    PrefixDegree n (fun s => a*O s) := by
  intro x q hx
  obtain ⟨p,hp,he⟩ := hO x q hx
  refine ⟨C a*p,?_,?_⟩
  · have hd := Polynomial.natDegree_mul_le (p:=C a) (q:=p)
    simp only [Polynomial.natDegree_C,zero_add] at hd
    exact lt_of_le_of_lt hd hp
  · intro X
    rw [Polynomial.eval_mul,Polynomial.eval_C,he,cube_mul]

 theorem prefixDegree_sum {F I : Type*} [Field F] (s : Finset I)
    (O : I → List F → F) (n : Nat) (h : ∀ i ∈ s, PrefixDegree n (O i)) :
    PrefixDegree n (fun x => ∑ i ∈ s, O i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using prefixDegree_zero (F:=F) n
  | @insert i s hi ih =>
    have hh := prefixDegree_add (O i) (fun x => ∑ j ∈ s, O j x)
      (h i (Finset.mem_insert_self i s)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.sum_insert hi] using hh

/-- Sum polynomial witnesses through the cube recursion, with the same
strict degree bound at every Boolean suffix. -/
 theorem cube_polynomial {F : Type*} [Field F] (q : Nat)
    (O : F → List F → F)
    (h : ∀ s, ∃ p : Polynomial F, p.natDegree < 28 ∧ ∀ X, p.eval X=O X s) :
    ∃ p : Polynomial F, p.natDegree < 28 ∧ ∀ X, p.eval X=cube q (O X) := by
  induction q generalizing O with
  | zero => exact h []
  | succ q ih =>
    obtain ⟨p,hp,he⟩ := ih (fun X s => O X (0::s)) (fun s => h (0::s))
    obtain ⟨r,hr,hf⟩ := ih (fun X s => O X (1::s)) (fun s => h (1::s))
    refine ⟨p+r,lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hp hr),?_⟩
    intro X
    rw [Polynomial.eval_add,he,hf]
    rfl

#print axioms prefixDegree_zero
#print axioms prefixDegree_add
#print axioms prefixDegree_smul
#print axioms prefixDegree_sum
#print axioms cube_polynomial
end PTOP.GuardModel
