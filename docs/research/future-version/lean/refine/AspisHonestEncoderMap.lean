import Wide.EncoderConjugation

/-! The exact mathematical circle encoder commutes with embeddings between
prime-characteristic fields. No circle point or coefficient table is evaluated. -/
set_option autoImplicit false
namespace AspisRefine.HonestEncoderMap
open AspisCircleTensorBinding AspisV5FriConcreteEncoderApplicability
open AspisV5FriInitialCircleEncoderIdentity AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialEncoder
variable {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L]
  [DecidableEq K] [DecidableEq L]
  [Algebra (ZMod AspisCircleGroupOrder.P) K] [Algebra (ZMod AspisCircleGroupOrder.P) L]

theorem doubled (f : K →+* L) (x : K) (n : Nat) :
    f (doubledFactor x n) = doubledFactor (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [doubledFactor, map_sub, map_mul, map_pow, map_ofNat, map_one, ih]

theorem line (f : K →+* L) (x : K) (n : Nat) :
    f (naturalLineValue x n) = naturalLineValue (f x) n := by
  simp only [naturalLineValue, map_prod, doubled]

theorem polynomial_eval (f : K →+* L) {n : Nat} (hn : 0 < n)
    (a : Fin n → K) (x : K) :
    f ((naturalCoefficientPolynomial a).eval x) =
      (naturalCoefficientPolynomial (fun i => f (a i))).eval (f x) := by
  rw [naturalCoefficientPolynomial_eval_eq_sum hn, naturalCoefficientPolynomial_eval_eq_sum hn]
  simp only [map_sum, map_mul, line]

theorem prime (f : K →+* L) (x : ZMod AspisCircleGroupOrder.P) :
    f (algebraMap (ZMod AspisCircleGroupOrder.P) K x) =
      algebraMap (ZMod AspisCircleGroupOrder.P) L x := by
  have h : f.comp (algebraMap (ZMod AspisCircleGroupOrder.P) K) =
      algebraMap (ZMod AspisCircleGroupOrder.P) L := Subsingleton.elim _ _
  exact DFunLike.congr_fun h x

theorem encoder (f : K →+* L) (m : InitialMessage K) :
    exactInitialEncoder (fun i => f (m i)) = fun i => f (exactInitialEncoder m i) := by
  funext i
  simp only [exactInitialEncoder, map_add, map_mul, initialP0, initialP1,
    polynomial_eval f (by omega : 0 < 512), prime]
  rfl

#print axioms doubled
#print axioms line
#print axioms polynomial_eval
#print axioms prime
#print axioms encoder
end AspisRefine.HonestEncoderMap
