import CarrierTransport
noncomputable section
open Classical
namespace PTOP.PrivacyGame.Chain.Carrier
variable {A U B Z : Type} [Fintype A] [Fintype U] [Fintype B] [Nonempty B]
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

def extend (e : A → U) (h : U → B) (g : A → B) (x : U) : B :=
  if hx : ∃ a, e a = x then g (Classical.choose hx) else h x

theorem extend_in (e : A → U) (he : Function.Injective e) (h : U → B) (g : A → B) (a : A) :
    extend e h g (e a) = g a := by
  have hx : ∃ b, e b = e a := ⟨a,rfl⟩
  have eq := he (Classical.choose_spec hx)
  simp only [extend,dif_pos hx,eq]

theorem extend_out (e : A → U) (h : U → B) (g : A → B) (x : U)
    (hx : ¬∃ a, e a = x) : extend e h g x = h x := by
  simp only [extend,dif_neg hx]

/-- Outside queries retain their fixed-table answer and spend one query slot.
The local dummy anchor is shared, so touching it cannot create a hidden hit. -/
def restrictObserver (e : A → U) (anchor : A) (h : U → B) :
    {n : Nat} → Tree U B Z n → Tree A B Z n
  | _, .done z => .done z
  | _, .skip p => .skip (restrictObserver e anchor h p)
  | _, .ask m x k =>
      if hx : ∃ a, e a = x then
        .ask m (Classical.choose hx) (fun b => restrictObserver e anchor h (k b))
      else .ask m anchor (fun _ => restrictObserver e anchor h (k (h x)))

theorem real_restrict (e : A → U) (anchor : A) (h : U → B) {n : Nat}
    (p : Tree U B Z n) (g : A → B) :
    real (restrictObserver e anchor h p) g = real p (extend e h g) := by
  induction p with
  | done z => rfl
  | skip p ih => exact ih
  | ask m x k ih =>
    by_cases hx : ∃ a, e a = x
    · simp only [restrictObserver,dif_pos hx,real,extend]
      exact ih _
    · simp only [restrictObserver,dif_neg hx,real,extend]
      exact ih _

theorem touched_restrict (e : A → U) (anchor : A) (h : U → B)
    (badA : A → Prop) (badU : U → Prop) (anchor_safe : ¬badA anchor)
    (inside : ∀ a, badA a ↔ badU (e a))
    (outside : ∀ x, (¬∃ a, e a = x) → ¬badU x)
    {n : Nat} (p : Tree U B Z n) (g : A → B) :
    touchedTree badA (restrictObserver e anchor h p) g ↔ touchedTree badU p (extend e h g) := by
  induction p with
  | done z => rfl
  | skip p ih => exact ih
  | ask m x k ih =>
    by_cases hx : ∃ a, e a = x
    · have eq := Classical.choose_spec hx
      simp only [restrictObserver,dif_pos hx,touchedTree,extend]
      exact or_congr ((inside _).trans (by rw [eq])) (ih _)
    · simp only [restrictObserver,dif_neg hx,touchedTree,extend]
      have safe := outside x hx
      simpa only [iff_false_intro anchor_safe,iff_false_intro safe,false_or] using ih (h x)

def constantTree (z : Z) : (n : Nat) → Tree A B Z n
  | 0 => .done z
  | n+1 => .skip (constantTree z n)

theorem real_constantTree (z : Z) (n : Nat) (h : A → B) : real (constantTree z n) h = z := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

#print axioms extend_in
#print axioms real_restrict
#print axioms touched_restrict
#print axioms real_constantTree
end PTOP.PrivacyGame.Chain.Carrier
