import Sound.Support
import Mathlib.Tactic.LinearCombination

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]

def Recorded {l d : ℕ} (s : Polys K l d) (f : K[X]) := ∃ j, (s j).val = f

theorem keep {l d : ℕ} {s : Polys K l d} {x : K} (safe : ¬ cancel s x)
    {f : K[X]} (reg : Recorded s f) (h : f.eval x = 0) : f = 0 := by
  obtain ⟨i,rfl⟩ := reg
  exact Classical.byContradiction fun hn => safe ⟨i,hn,h⟩

theorem unpack {n : ℕ} {v : Fin n → K} (h : ofFn n v = 0) : ∀ i, v i = 0 := by
  have eq := injective_ofFn n (h.trans (ofFn_zero n).symm)
  exact fun i => congrFun eq i

/-- Evaluate at one point after collecting each coefficient of an inner product. -/
theorem collect [Fintype I] {n : ℕ} (a : K) (u : I → K) (v : Fin n → I → K) :
    (ofFn n (fun j => dot u (v j))).eval a =
      dot u (fun i => (ofFn n (fun j => v j i)).eval a) := by
  have eq : (fun j => dot u (v j)) = ∑ i, u i • (fun j => v j i) := by
    ext j
    rw [Finset.sum_apply]
    rfl
  rw [eq,map_sum,eval_finsetSum]
  simp only [map_smul,eval_smul,smul_eq_mul,dot]

theorem linear_pair (u v : K) (h : C u + C v * X = 0) : u = 0 ∧ v = 0 := by
  have ha := congrArg (eval (0 : K)) h
  have hb := congrArg (eval (1 : K)) h
  simp only [eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero,eval_zero] at ha
  simp only [eval_add,eval_C,eval_mul,eval_X,mul_one,ha,zero_add,eval_zero] at hb
  exact ⟨ha,hb⟩

variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))

def lastError := C (secondOut D m T w - dot T.final (folded D A m w)) +
  C (queryClaim D m T w - dot T.final (query D A m w)) * X

/-- The true quadratic partial sums are indexed by the prefix. The equations
are the Boolean sum rule and the multilinear terminal evaluation. -/
structure FinalTests : Prop where
  evaluation : ∀ v i, (D.last.poly v).eval (D.nodes.z i) = dot v (A.queryWeight i)
  residuals : Recorded (msg D m w p .residual : Polys K 2 20) (residual D m w (left D m T w)) ∧
    Recorded (msg D m w p .residual : Polys K 2 20) (residual D m w (right D m T w))
  pair : Recorded (msg D m w p .finalBatch : Polys K 1 1) (lastError D A m T w)
  partialSums : ∃ t : Fin 6 → K[X],
    Chain t (lastPoint D m w) (dot T.final (lastWeight D A m w))
      (A.finalEval T.final (lastPoint D m w) * A.finalEval (lastWeight D A m w) (lastPoint D m w)) ∧
    ∀ i, Recorded ((msg D m w p .finalRounds : Sequence E K 6 1 2) i
      (prefixAt i (w .finalRounds : Fin 6 → E))) ((T.certificate i).val - t i)

omit [Fintype K] in
theorem chain_start {n : ℕ} {s t : Fin (n+1) → K[X]} {r : Fin (n+1) → K} {a b z : K}
    (hs : Chain s r a z) (ht : Chain t r b z)
    (step : ∀ i, (s i).eval (r i) = (t i).eval (r i) → s i = t i) : a = b := by
  have all (i : Fin (n+1)) : s i = t i := by
    induction i using Fin.reverseInduction with
    | last => exact step _ (hs.last.trans ht.last.symm)
    | cast i ih =>
      apply step
      rw [← hs.step, ← ht.step, ih]
  rw [← hs.first, ← ht.first, all]

theorem lastPair (tests : FinalTests D A m T w p) (safe : Safe D m w p)
    (acc : Accept D A m T w) :
    secondOut D m T w = dot T.final (folded D A m w) ∧
    queryClaim D m T w = dot T.final (query D A m w) := by
  obtain ⟨t,ht,hreg⟩ := tests.partialSums
  have eq := chain_start acc.final ht (by
    intro i hi
    apply sub_eq_zero.mp
    apply keep (x := lastPoint D m w i) (fun h => safe .finalRounds ⟨i,h⟩) (hreg i)
    exact (eval_sub _ _ _).trans (sub_eq_zero.mpr hi))
  have hz : (lastError D A m T w).eval (D.e (w .finalBatch)) = 0 := by
    unfold lastError
    rw [eval_add,eval_mul,eval_C,eval_C,eval_X]
    unfold lastWeight lastClaim dot at eq
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,
      mul_left_comm _ (D.e (w .finalBatch)) _, ← mul_sum] at eq
    unfold dot
    linear_combination eq
  have hp := linear_pair _ _ (keep (safe .finalBatch) tests.pair hz)
  exact ⟨sub_eq_zero.mp hp.1,sub_eq_zero.mp hp.2⟩

theorem weighted (tests : FinalTests D A m T w p) :
    (residual D m w (right D m T w)).eval (rho D m w) =
    queryClaim D m T w - dot T.final (query D A m w) := by
  let v := fun j => A.queryWeight (index D m w j).1
  have eq : residual D m w (right D m T w) =
      residual D m w (rightValue D m T w) - ofFn 21 (fun j => dot T.final (v j)) := by
    unfold residual
    rw [← map_sub]
    congr 1
    ext j
    exact congrArg (rightValue D m T w (index D m w j) - ·) (tests.evaluation _ _)
  rw [eq,eval_sub,collect]
  rfl

attribute [local irreducible] support

theorem sampled (o : Oracles D m T w p) (tests : FinalTests D A m T w p)
    (safe : Safe D m w p) (acc : Accept D A m T w) : Hit D m w p := by
  have l := keep (safe .residual) tests.residuals.1 acc.check
  have r := keep (safe .residual) tests.residuals.2 ((weighted D A m T w p tests).trans
    (sub_eq_zero.mpr (lastPair D A m T w p tests safe acc).2))
  unfold Hit
  rw [o.set]
  intro i hi
  obtain ⟨j,rfl⟩ := (reads_sample D m w i).mp hi
  exact (in_support D m T w (index D m w j)).mpr ⟨unpack l j,unpack r j⟩

#print axioms sampled
#print axioms lastPair
end V2.Sound.IOP
