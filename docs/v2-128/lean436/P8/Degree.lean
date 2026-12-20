import P8.Partial

noncomputable section
namespace V2.Sound.IOP.Payment.Degree
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

variable {m n : ℕ} {f g : F → F} {I : Type}

theorem const (x : F) : Degree n (fun _ => x) :=
  ⟨⟨C x,by simp⟩,fun _ => eval_C⟩

theorem variableX : Degree 1 (fun x => x) :=
  ⟨⟨X,natDegree_X.le⟩,fun _ => eval_X⟩

theorem weaken (h : Degree n f) (le : n ≤ m) : Degree m f := by
  obtain ⟨p,hp⟩ := h
  exact ⟨⟨_,p.property.trans le⟩,hp⟩

theorem add (h : Degree n f) (k : Degree n g) : Degree n (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨⟨_,natDegree_add_le_of_degree_le p.property q.property⟩,fun x => by
    simp only [eval_add,hp,hq]⟩

theorem sub (h : Degree n f) (k : Degree n g) : Degree n (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨⟨_,(natDegree_sub_le _ _).trans (max_le p.property q.property)⟩,fun x => by
    simp only [eval_sub,hp,hq]⟩

theorem mul (h : Degree m f) (k : Degree n g) : Degree (m+n) (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨⟨_,natDegree_mul_le.trans (Nat.add_le_add p.property q.property)⟩,fun x => by
    simp only [eval_mul,hp,hq]⟩

theorem scale (a : F) (h : Degree n f) : Degree n (fun x => a * f x) := by
  simpa only [zero_add] using (const (n := 0) a).mul h

theorem right (h : Degree n f) (a : F) : Degree n (fun x => f x * a) :=
  h.mul (const (n := 0) a)

theorem pow (h : Degree n f) (k : ℕ) : Degree (n*k) (fun x => f x ^ k) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨⟨p.val^k,natDegree_pow_le.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right k p.property)⟩,
    fun x => by simp only [eval_pow,hp]⟩

theorem sum {u : F → I → F} (s : Finset I) (h : ∀ i, Degree n (fun x => u x i)) :
    Degree n (fun x => ∑ i ∈ s, u x i) := by
  choose p hp using h
  exact ⟨⟨∑ i ∈ s, (p i).val,natDegree_sum_le_of_forall_le _ _ fun i _ => (p i).property⟩,
    fun x => by simp only [eval_finsetSum,hp]⟩

theorem prod [Fintype I] {u : F → I → F} (d : I → ℕ) (h : ∀ i, Degree (d i) (fun x => u x i))
    (bound : ∑ i, d i ≤ n) : Degree n (fun x => ∏ i, u x i) := by
  choose p hp using h
  refine ⟨⟨∏ i, (p i).val,?_⟩, fun x => by simp only [eval_prod,hp]⟩
  exact (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => (p i).property).trans bound)

theorem oneVariable [Fintype I] {u : F → I → F} (a : I → Fin 10)
    (ha : Function.Injective a) (i : Fin 10)
    (h : ∀ j, Degree (if a j = i then 1 else 0) (fun x => u x j))
    (bound : ∀ j, a j = i → 1 ≤ n) : Degree n (fun x => ∏ j, u x j) := by
  apply prod _ h
  by_cases e : ∃ j, a j = i
  · obtain ⟨j,rfl⟩ := e
    rw [sum_eq_single j]
    · simpa only [if_true] using bound j rfl
    · exact fun k _ hk => if_neg (ha.ne hk)
    · simp
  · push Not at e
    simp [e]

theorem atVar (r : Point) (i j : Fin 10) :
    Degree (if j = i then 1 else 0) (fun t => Function.update r i t j) := by
  by_cases h : j = i
  · simpa only [h,if_true,Function.update_self] using variableX
  · simpa only [if_neg h,Function.update_of_ne h] using const (n := 0) (r j)

theorem chooseSide (b : Bool) (h : Degree n f) :
    Degree n (fun x => if b then f x else 1-f x) := by
  cases b
  · exact (const 1).sub h
  · exact h

theorem sel (r : Point) (i : Fin 10) (k : ℕ) :
    Degree 1 (fun t => selector (Function.update r i t) k) :=
  oneVariable id Function.injective_id i (fun j => chooseSide _ (atVar r i j)) (fun _ _ => le_rfl)

#print axioms oneVariable
#print axioms sel
end V2.Sound.IOP.Payment.Degree
