import GuardModelSemanticCell
import GuardBridgeEarlyMGIndexed8

/-! G1 pure core: derive the recursive degree condition from polynomial
suffix sums at every prefix. No public weight, source shape, or desired
rank is an assumption. Prefixes range over the actual field values. -/
noncomputable section
namespace PTOP.GuardModel
open Polynomial PTOP.EarlyRows

/-- A polynomial description at every possible prefix, before challenges
are installed. The bound concerns one variable and never unfolds a cube. -/
def PrefixDegree {F : Type*} [Field F] (n : Nat) (O : List F → F) : Prop :=
  ∀ (x : List F) (q : Nat), x.length+(q+1)=n →
    ∃ p : Polynomial F, p.natDegree < 28 ∧
      ∀ X, p.eval X = cube q (fun s => O (x++X::s))

theorem prefixDegree_tail {F : Type*} [Field F] {n : Nat}
    (O : List F → F) (h : PrefixDegree (n+1) O) (a : F) :
    PrefixDegree n (fun s => O (a::s)) := by
  intro x q hx
  obtain ⟨p,hp,he⟩ := h (a::x) q (by simp only [List.length_cons]; omega)
  exact ⟨p,hp,by simpa using he⟩

theorem degree27_of_prefixDegree {F : Type*} [Field F] (n : Nat)
    (alpha : Fin n → F) (O : List F → F) (h : PrefixDegree n O) :
    Degree27 n alpha O := by
  induction n generalizing O with
  | zero => trivial
  | succ n ih =>
    constructor
    · simpa using h [] n (by simp)
    · exact ih _ _ (prefixDegree_tail O h (alpha 0))

/-- Smallest nonempty carrier test of the recursive interface. -/
theorem prefixDegree_one_constant (a : ZMod 3) :
    PrefixDegree 1 (fun _ : List (ZMod 3) => a) := by
  intro x q hx
  have hq : q=0 := by omega
  subst q
  refine ⟨C a,by simp,?_⟩
  intro X
  simp [cube]

#print axioms prefixDegree_tail
#print axioms degree27_of_prefixDegree
#print axioms prefixDegree_one_constant
end PTOP.GuardModel
