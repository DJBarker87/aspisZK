import P8.PaymentDegree

noncomputable section
namespace V2.Sound.IOP.Payment.Degree
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

theorem batched {n m : ℕ} {u : F → Fin n → F}
    (a : F) (h : ∀ j, Degree m (fun t => u t j)) :
    Degree m (fun t => (ofFn n (u t)).eval a) := by
  simp only [ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial]
  exact sum _ fun j => (h j).right _

variable (s : Statement) (r : Point) (i : Fin 10)
local notation "X₀" => fun t => Function.update r i t

theorem activeD : Degree 1 (fun t => activeAt (X₀ t)) :=
  sum _ fun j => branch _ (const 0) (sel r i j.val)

variable {a : F → Opening} (h : ∀ j, Degree 1 (fun t => a t 0 j))
include h

theorem patternD (j : Link) (e : Endpoint) (z : F) :
    Degree 1 (fun t => (pattern (fun c _ => a t 0 (baseCol c)) j e).eval z) := by
  simp only [pattern,eval_add,eval_C,eval_mul,eval_X,eval_finsetSum,eval_pow,cell]
  exact (const _).add (scale _ (sum _ fun k => (h _).right _))

theorem slotD (side : Edge → Endpoint) (k : ℕ) (z : F × F) :
    Degree 2 (fun t => (atSlot s (X₀ t) (a t) side k z).1) ∧
    Degree 1 (fun t => (atSlot s (X₀ t) (a t) side k z).2) := by
  unfold atSlot
  exact ⟨(const _).sub (sum _ fun j => (sel r i _).mul (patternD h j _ _)),
    sum (univ.filter fun j => (side (edge j)).slot = k) fun j : Link => branch (enabled s j) (sel r i (side (edge j)).r) (const 0)⟩

theorem helperD (z : F × F) (c : Col) :
    Degree 18 (fun t => helperAt s (X₀ t) (a t) z (a t 0 c)) := by
  have u := slotD s r i h Edge.src 0 z
  have v := slotD s r i h Edge.src 1 z
  have w := slotD s r i h Edge.dst 0 z
  have y := slotD s r i h Edge.dst 1 z
  have pd := u.1.mul v.1
  have cd := w.1.mul y.1
  have pn := (u.2.mul v.1).add (v.2.mul u.1)
  have cn := (w.2.mul y.1).add (y.2.mul w.1)
  exact (activeD r i).mul ((pd.mul cd).mul
    ((pd.mul (((h c).mul cd).add (cn.weaken (by decide)))).sub
      ((cd.mul pn).weaken (by decide))))

variable (hy : ∀ j, Degree 10 (fun t => a t 1 j)) (hx : ∀ j, Degree 1 (fun t => a t 2 j))
include hy hx

theorem laneD (z : Challenges F) (j : Fin 33) :
    Degree 26 (fun t => atPoint s z (X₀ t) (a t) j) := by
  let state := fun (b : Fin 4) (t : F) (k : ℕ) => a t b (baseCol ⟨k%27,by omega⟩)
  have hz : Vector 1 (state 0) := fun _ => h _
  have hs : Vector 10 (state 1) := fun _ => hy _
  have hf : Vector 1 (state 2) := fun _ => hx _
  unfold atPoint
  apply branch
  · exact roundD r i hz hs hf _
  apply branch
  · apply sum
    intro k
    exact ((sel r i k.val).mul (packD (paymentD s k.val
      (widen hz (by decide)) hs (widen hf (by decide))) _)).weaken (by decide)
  exact branch _ ((helperD s r i h z.1 27).weaken (by decide : 18 ≤ 26))
    ((helperD s r i h z.2 28).weaken (by decide))

theorem terminalD (hm : Degree 27 (fun t => a t 3 29)) (z : Challenges F)
    (θ : F) (y : Point) (μ η : F) :
    Degree 27 (fun t => terminalAt s z θ y μ η (X₀ t) (a t)) := by
  have eq : Degree 1 (fun t => ∏ j, ((1-y j)*(1-X₀ t j)+y j*X₀ t j)) :=
    oneVariable id Function.injective_id i
      (fun j => (scale _ ((const 1).sub (atVar r i j))).add (scale _ (atVar r i j)))
      (fun _ _ => le_rfl)
  have u := (const μ).add (scale (μ^2) ((const 1).sub (activeD r i)))
  have v := (h 27).add (scale (μ^2) (h 28))
  exact hm.add (scale η ((eq.mul (batched θ (laneD s r i h hy hx z))).add
    ((u.mul v).weaken (by decide))))

#print axioms helperD
#print axioms laneD
#print axioms terminalD
end V2.Sound.IOP.Payment.Degree
