import Priv.P9.Distinct
import Priv.P9.Allocation

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open PMF Sound.RO Sound.RO.Exchange Observer
open scoped Classical
set_option autoImplicit false

variable (p : Public) (b : Payload) (f : Fin 8 → Frames)
  {a : ℕ} (h : History Bytes radix a)
abbrev Exposure (a : ℕ) := Fin internal × (Fin internal ⊕ Fin a)
def riskAt (i : Exposure a) (x : AllWords) :=
  match i.2 with
  | .inl j => i.1 ≠ j ∧ x i.1 = x j
  | .inr j => x (sourceAt f (address.symm i.1)) = fieldAt f (h.prior j) (address.symm i.1)

theorem small (i : Exposure a) :
    avg (uniformOfFintype AllWords) (fun x => if riskAt f h i x then 1 else 0) ≤ 1/(radix : ℝ) := by
  rcases i with ⟨i,j|j⟩
  · by_cases e : i = j
    · exact guess i (fun _ => 0) (fun _ _ _ => rfl) _ (fun _ ht => False.elim (ht.1 e))
    exact guess i (fun x => x j) (fun _ _ he => he j (Ne.symm e)) _ (fun _ ht => ht.2)
  · exact guess (sourceAt f (address.symm i)) (fun _ => fieldAt f (h.prior j) (address.symm i))
      (fun _ _ _ => rfl) _ (fun _ ht => ht)

theorem fresh (d : Digest) (x : AllWords) (ok : ∀ i, ¬riskAt f h i x) :
    Fresh h (program p d b f) x := by
  have hx : Function.Injective x := fun i j eq =>
    by_contra fun ne => ok (i,.inl j) ⟨ne,eq⟩
  constructor
  · intro i j k hi hj
    exact address.symm.injective (distinctKeys p d b f x hx _ _ k hi hj)
  · intro i j hi
    exact ok (i,.inr j) (pinAt p d b f x i _ hi).symm

def real (w : AllWords) :=
  let z := prefetch h (List.ofFn p.bytes)
  run z.2 (program p z.1 b f) w internal

def cost (a : ℕ) := (internal : ℝ) * (internal + ((a : ℝ)+1)) / radix

theorem cached {V : Type} (k : AllWords → PMF V) :
    Close (experiment (fun w : AllWords => k (real p b f h w).1)) (experiment k) (cost a) := by
  let z := prefetch h (List.ofFn p.bytes)
  have size : Fintype.card (Exposure (a+1)) = internal * (internal + (a+1)) := by
    simp only [Exposure,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have r := sites (uniformOfFintype AllWords) (fun w => k (real p b f h w).1) k
    (riskAt f z.2) (fun w good => congrArg k (replay z.2 (program p z.1 b f) w
      (fresh p b f z.2 z.1 w good)).1) (small f z.2)
  rw [size] at r
  push_cast at r
  exact r

def treeSlot (i : Outputs) := prior (out i)
def both := Sum.elim selected treeSlot
theorem disjoint : Function.Injective both := by
  have t : Function.Injective treeSlot := by
    intro i j he
    simpa only [treeSlot,prior,out,Equiv.apply_eq_iff_eq,Sum.inl.injEq,Sum.inr.injEq] using he
  have ne (i : Chosen) (j : Outputs) : selected i ≠ treeSlot j := by
    obtain ⟨i,k|k|k⟩ := i <;> simp only [Ne,selected,treeSlot,prior,atRow,old,out,
      Equiv.apply_eq_iff_eq,reduceCtorEq,Sum.inl.injEq,not_false_eq_true]
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl (selectedInj eq)
  · exact False.elim (ne _ _ eq)
  · exact False.elim (ne _ _ eq.symm)
  · exact congrArg Sum.inr (t eq)

#print axioms fresh
#print axioms cached
#print axioms disjoint
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
