import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.FieldSimp

namespace V2.Eliminate
open Finset
variable {I J K : Type} [DecidableEq I] [Fintype I] [Fintype J] [Field K]

abbrev Row (I J K : Type) := I ⊕ J → K
abbrev System (I J K : Type) := I → Row I J K

/-- Columns on the left and right share a single augmented row. -/
def action (v : I → K) : Row I J K →ₗ[K] K :=
  ∑ j : I, v j • (LinearMap.proj (.inl j) : Row I J K →ₗ[K] K)

omit [DecidableEq I] [Fintype J] in
theorem apply_action (v : I → K) (r : Row I J K) :
    action v r = ∑ j, v j * r (.inl j) := by
  simp [action,LinearMap.sum_apply]

def Zero (A : System I J K) (f : Row I J K →ₗ[K] K) := ∀ i, f (A i) = 0

def Regular (A : System I J K) := ∀ v : I → K, Zero A (action v) → ∀ i, v i = 0

def Reduced (A : System I J K) (todo : List I) :=
  ∀ j, j ∉ todo → ∀ i, A i (.inl j) = if i = j then 1 else 0

/-- Swap the pivot into row i and divide once across that row.
Every remaining row subtracts a multiple of the normalised row. -/
def pivot (A : System I J K) (i k : I) : System I J K :=
  let B := A ∘ Equiv.swap i k
  let u := (A k (.inl i))⁻¹ • A k
  fun r => if r = i then u else B r - (B r (.inl i)) • u

variable (A : System I J K) {i k : I} {todo : List I}

omit [Fintype I] [Fintype J] in
theorem preserve (nz : A k (.inl i) ≠ 0) (f : Row I J K →ₗ[K] K) :
    Zero (pivot A i k) f ↔ Zero A f := by
  constructor
  · intro h
    have hk : f (A k) = 0 := by simpa [pivot,nz] using h i
    intro r
    by_cases hr : r = k
    · exact hr.symm ▸ hk
    have ne : Equiv.swap i k r ≠ i := by
      intro he
      exact hr ((Equiv.swap i k).injective (he.trans (Equiv.swap_apply_right _ _).symm))
    simpa [pivot,ne,hk] using h (Equiv.swap i k r)
  · intro h r
    simp [pivot,apply_ite f,h _]

omit [Fintype I] [Fintype J] in
theorem reduce (red : Reduced A (i::todo)) (hk : k ∈ i::todo)
    (nz : A k (.inl i) ≠ 0) : Reduced (pivot A i k) todo := by
  intro j hj r
  by_cases h : j = i
  · subst j
    by_cases e : r = i <;> simp [pivot,e,nz]
  have old : j ∉ i::todo := by simp [h,hj]
  have ne : k ≠ j := fun eq => old (eq ▸ hk)
  have fixed : Equiv.swap i k j = j := Equiv.swap_apply_of_ne_of_ne h ne.symm
  have matchRow : Equiv.swap i k r = j ↔ r = j := by
    exact ⟨fun e => (Equiv.swap i k).injective (e.trans fixed.symm),fun e => e.symm ▸ fixed⟩
  have z : A k (.inl j) = 0 := by rw [red j old,if_neg ne]
  by_cases e : r = i
  · subst r; simp [pivot,z,Ne.symm h]
  · simp [pivot,e,z,red j old,matchRow]

omit [Fintype J] in
theorem exists_pivot (reg : Regular A) (red : Reduced A (i::todo)) :
    ∃ k ∈ i::todo, A k (.inl i) ≠ 0 := by
  by_contra! h
  let v : I → K := fun j =>
    (if j = i then 1 else 0) - (if j ∈ i::todo then 0 else A j (.inl i))
  have clear : Zero A (action v) := by
    intro r
    rw [apply_action]
    simp only [v,sub_mul,sum_sub_distrib,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,if_true]
    apply sub_eq_zero.mpr
    rw [sum_eq_single r]
    · by_cases hr : r ∈ i::todo
      · simp [h r hr,hr]
      · simp [hr,red r hr]
    · intro j _ hne
      by_cases hj : j ∈ i::todo
      · simp [hj]
      · simp [red j hj,Ne.symm hne]
    · simp
  simpa [v] using reg v clear i

variable [DecidableEq K]

def sweep (A : System I J K) : List I → Option (System I J K)
  | [] => some A
  | i::is => match (i::is).find? (fun k => decide (A k (.inl i) ≠ 0)) with
    | none => none
    | some k => sweep (pivot A i k) is

omit [Fintype J] in
theorem sweep_correct (reg : Regular A) (red : Reduced A todo) :
    ∃ B, sweep A todo = some B ∧ Reduced B [] ∧
      ∀ f : Row I J K →ₗ[K] K, Zero A f → Zero B f := by
  induction todo generalizing A with
  | nil => exact ⟨A,rfl,red,fun _ h => h⟩
  | cons i is ih =>
    rw [sweep]
    cases e : (i::is).find? (fun k => decide (A k (.inl i) ≠ 0)) with
    | none =>
      obtain ⟨k,hk,nz⟩ := exists_pivot A reg red
      exact (nz (by simpa using List.find?_eq_none.mp e k hk)).elim
    | some k =>
      have nz : A k (.inl i) ≠ 0 := by simpa using List.find?_some e
      have reg' : Regular (pivot A i k) :=
        fun v hv => reg v ((preserve A nz _).mp hv)
      obtain ⟨B,hb,hr,he⟩ := ih _ reg' (reduce A red (List.mem_of_find?_eq_some e) nz)
      exact ⟨B,hb,hr,fun f h => he f ((preserve A nz f).mpr h)⟩

/-- In the field-operation model charge one inverse per pivot. For a dense
materialisation, scale the pivot row and multiply and subtract once
per entry of each other row. Row swaps and zero comparisons are separate. -/
def work (width height : ℕ) : List I → ℕ
  | [] => 0
  | _::is => 1 + width + (height-1)*(2*width) + work width height is

omit [DecidableEq I] [Fintype I] in
theorem operations (width height : ℕ) (l : List I) :
    work width height l = l.length * (1 + width + (height-1)*(2*width)) := by
  induction l with
  | nil => simp [work]
  | cons i is ih => rw [work,ih,List.length_cons,Nat.add_mul is.length 1,Nat.one_mul]; exact Nat.add_comm _ _

/-- Each successful pivot charges the full dense row update. -/
def counted (cache : System I J K → System I J K) (width height : ℕ)
    (A : System I J K) : List I → Option (System I J K) × ℕ
  | [] => (some A,0)
  | i::is => match (i::is).find? (fun k => decide (A k (.inl i) ≠ 0)) with
    | none => (none,0)
    | some k =>
      let t := counted cache width height (cache (pivot A i k)) is
      (t.1,1 + width + (height - 1) * (2 * width) + t.2)

omit [Fintype I] [Fintype J] in
theorem accounting (cache : System I J K → System I J K) (hc : ∀ M, cache M = M)
    (width height : ℕ) (l : List I) :
    (counted cache width height A l).1 = sweep A l ∧
    (counted cache width height A l).2 ≤ work width height l := by
  induction l generalizing A with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i is ih =>
    rw [counted,sweep,work]
    split
    · exact ⟨rfl,Nat.zero_le _⟩
    · rename_i k _
      dsimp only
      rw [hc]
      exact ⟨(ih _).1,Nat.add_le_add_left (ih _).2 _⟩

omit [Fintype J] in
theorem solve (reg : Regular A) (all : ∀ i, i ∈ todo)
    (x : J → I → K) (eq : ∀ j i, action (x j) (A i) = A i (.inr j)) :
    ∃ B, sweep A todo = some B ∧ ∀ j i, B i (.inr j) = x j i := by
  obtain ⟨B,hb,hr,he⟩ := sweep_correct (todo := todo) A reg
    (fun j hj => (hj (all j)).elim)
  refine ⟨B,hb,fun j i => ?_⟩
  have h := he (action (x j) - LinearMap.proj (.inr j))
    (fun r => sub_eq_zero.mpr (eq j r)) i
  have e : action (x j) (B i) = B i (.inr j) := sub_eq_zero.mp h
  simpa [apply_action,fun c => hr c (by simp) i] using e.symm

#print axioms accounting
#print axioms solve
#print axioms preserve
#print axioms reduce
#print axioms exists_pivot
#print axioms sweep_correct
#print axioms operations
end V2.Eliminate
