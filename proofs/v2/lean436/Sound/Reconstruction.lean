import Sound.Decision
import Mathlib.LinearAlgebra.Lagrange

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]

theorem uniqueOn (x : I → K) (inj : Function.Injective x) {S : Finset I}
    {d : ℕ} (size : d < S.card) {f g : K[X]} (df : f.natDegree ≤ d)
    (dg : g.natDegree ≤ d) (h : ∀ i ∈ S, f.eval (x i) = g.eval (x i)) : f = g := by
  by_contra ne
  have le := root_count (sub_ne_zero.mpr ne)
    ((natDegree_sub_le _ _).trans (max_le df dg)) (S.image x) (by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rw [eval_sub, h i hi, sub_self])
  rw [card_image_of_injective _ inj] at le
  exact size.not_ge le

/-- Interpolate d+1 matches over the smaller field and compare over the extension. -/
theorem descent (e : E →+* K) (x v : I → E) (inj : Function.Injective x)
    {S : Finset I} {d : ℕ} (size : d < S.card) {f : K[X]} (df : f.natDegree ≤ d)
    (h : ∀ i ∈ S, f.eval (e (x i)) = e (v i)) :
    ∃ p : E[X], p.natDegree ≤ d ∧ p.map e = f ∧ ∀ i ∈ S, p.eval (x i) = v i := by
  obtain ⟨R,sub,card⟩ := exists_subset_card_eq size
  let p := Lagrange.interpolate R x v
  have deg : p.natDegree ≤ d := by
    have le := Lagrange.degree_interpolate_le v (inj.injOn (s := ↑R))
    rw [card, Nat.succ_sub_one] at le
    exact natDegree_le_of_degree_le le
  have eq : p.map e = f := by
    apply uniqueOn (e ∘ x) (e.injective.comp inj) (S := R) (d := d) (by omega)
      (natDegree_map_le.trans deg) df
    intro i hi
    rw [Function.comp_apply, eval_map_apply, h i (sub hi)]
    exact congrArg e (Lagrange.eval_interpolate_at_node v inj.injOn hi)
  refine ⟨p,deg,eq,?_⟩
  intro i hi
  apply e.injective
  rw [← eval_map_apply, eq, h i hi]

/-- Basis laws for a single four-point transform. The last identity is local
on a fibre, for arbitrary coefficients and without any agreement premise. -/
structure Layer (x : I → K) (y : I × Lane → K) (d n : ℕ)
    (low : Basis J K) (high : Basis (J × Lane) K)
    (inv : I → (Lane → K) ≃ (Lane → K)) : Prop where
  degree : ∀ c, (low.poly c).natDegree ≤ d
  injective : Function.Injective low.poly
  spans : ∀ p : K[X], p.natDegree ≤ d → ∃ c, low.poly c = p
  upper : ∀ c, (high.poly c).natDegree ≤ n
  localEval : ∀ c i j, inv i (fun k => (high.poly c).eval (y (i,k))) j =
    (low.poly (fun t => c (t,j))).eval (x i)

structure Codes (D : Geometry B E K) : Prop where
  coord : ∀ i, D.nodes.x i = D.e (D.b (D.t i))
  first : Layer D.nodes.y D.nodes.x 255 1024 D.line D.circle D.inv₀
  second : Layer D.nodes.z D.nodes.y 63 255 D.last D.line D.inv₁
  readBase : ∀ p i, D.read (p.map D.b) i = D.b (D.baseRead p i)
  parityZero : ∀ c, D.parity (D.circle.poly c) = 0
  inverse : ∀ p : E[X], p.natDegree ≤ 1024 → D.parity (p.map D.e) = 0 →
    D.circle.poly (fun i => D.e (D.read p i)) = p.map D.e
  four : (4 : K) ≠ 0

theorem fold_eval (b : Basis J K) (a : K) (u : Block J K) (x : K) :
    (b.poly (fold a u)).eval x =
      ∑ j : Lane, a ^ j.val * (b.poly (fun i => u (i,j))).eval x := by
  have eq : fold a u = ∑ j : Lane, a ^ j.val • (fun i => u (i,j)) := by
    ext i
    rw [Finset.sum_apply]
    rfl
  rw [eq, map_sum, eval_finsetSum]
  simp only [map_smul, eval_smul, smul_eq_mul]

/-- Reassemble the four channel interpolants and identify the folded message. -/
theorem rebuild {x : I → K} {y : I × Lane → K} {d n : ℕ}
    {low : Basis J K} {high : Basis (J × Lane) K} {inv : I → (Lane → K) ≃ (Lane → K)}
    (L : Layer x y d n low high inv) (inj : Function.Injective x)
    (S : Finset I) (size : d < S.card) (W : I × Lane → K) (a : K) (v : J → K)
    (hit : ∀ i ∈ S, mix (channels inv W) a i = (low.poly v).eval (x i))
    (fit : ∀ j, fits x d S (channels inv W j)) :
    ∃ c, fold a c = v ∧ ∀ i ∈ S ×ˢ (univ : Finset Lane), (high.poly c).eval (y i) = W i := by
  have each (j : Lane) : ∃ c, ∀ i ∈ S, (low.poly c).eval (x i) = channels inv W j i := by
    obtain ⟨p,hp,he⟩ := fit j
    obtain ⟨c,rfl⟩ := L.spans p hp
    exact ⟨c,he⟩
  choose t ht using each
  let c : Block J K := fun i => t i.2 i.1
  refine ⟨c,L.injective (uniqueOn x inj size (L.degree _) (L.degree _) ?_),?_⟩
  · intro i hi
    rw [fold_eval, ← hit i hi]
    exact sum_congr rfl fun j _ => congrArg (a ^ j.val * ·) (ht j i hi)
  · rintro ⟨i,k⟩ hi
    have eq : (fun j => (high.poly c).eval (y (i,j))) = fun j => W (i,j) := by
      apply (inv i).injective
      ext j
      rw [L.localEval]
      exact ht j i (mem_product.mp hi).1
    exact congrFun eq k

variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)

def listed (p : Tuple E) :=
  (∀ j, (p j).natDegree ≤ 1024) ∧ ∃ S : Finset Circle, 101951 ≤ S.card ∧
    ∀ i ∈ S, ∀ j, (p j).eval (D.b (D.t i)) = word D T i j

def data (p : Tuple E) : Trace E := fun j => D.read (p j)
def baseCol (i : Fin 27) : Col := ⟨i.val, by omega⟩
def trace (p : Tuple E) (j : Fin 27) := data D p (baseCol j)

omit [Fintype E] [Fintype K] in
theorem distinctNodes (C : Codes D) : Function.Injective D.t := by
  intro i j h
  apply D.nodes.ix
  rw [C.coord, C.coord, h]

omit [Fintype E] [Fintype K] in
theorem match_at [Fintype I] {x : I → E} {v : I → J → E} {p : J → E[X]} {i}
    (h : i ∈ matching.matchesAt x v p) (j : J) : (p j).eval (x i) = v i j :=
  (mem_filter.mp h).2 j

omit [Fintype E] [Fintype K] in
theorem base_descent (C : Codes D) {p : Tuple E} (hp : listed D T p) :
    ∃ a : Fin 27 → Row → B, ∀ j i, trace D p j i = D.b (a j i) := by
  obtain ⟨S,size,h⟩ := hp.2
  have each (j : Fin 27) : ∃ v : Row → B, ∀ i, trace D p j i = D.b (v i) := by
    obtain ⟨q,_,eq,_⟩ := descent D.b D.t (fun i => T.base i j) (distinctNodes D C)
      (lt_of_lt_of_le (by decide : 1024 < 101951) size) (hp.1 (baseCol j)) (by
        intro i hi
        exact (h i hi (baseCol j)).trans (by simp only [word, baseCol, j.isLt, ↓reduceDIte]))
    refine ⟨D.baseRead q,fun i => ?_⟩
    unfold trace data
    rw [← eq, C.readBase]
  choose a ha using each
  exact ⟨a,ha⟩

#print axioms descent
#print axioms base_descent
#print axioms rebuild
end V2.Sound.IOP
