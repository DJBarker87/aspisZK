import extract10.Games

noncomputable section
namespace V2Model.Extract10
open V2.Redirect2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- One random function on a tagged domain. The none input requests
the owner digest. All other inputs select a salt and a role. -/
def unpack {A B : Type} : (A × (B → A)) ≃ (Option B → A) where
  toFun u
    | none => u.1
    | some b => u.2 b
  invFun f := (f none, fun b => f (some b))
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl

theorem uniform_equiv {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : A → ℝ) : avg f = avg (fun b => f (e.symm b)) := by
  unfold avg
  rw [Fintype.card_congr e]
  exact congrArg (· / (Fintype.card B : ℝ))
    (Fintype.sum_equiv e _ _ (fun a => by rw [Equiv.symm_apply_apply]))

/-- The ideal term can be written as a uniform average over all functions,
with no real-key side oracle or independent-per-call resampling. -/
theorem ordinary (F : Key → Port) (v : ℕ) (δ : ℝ) :
    PRF F v δ ↔
      ∀ (a : Machine) (d : Test), a.work ≤ v →
        |avg (fun x => bit (accept a d (F x))) -
          avg (fun g : Option Side → Key => bit (accept a d (unpack.symm g)))| ≤ δ := by
  unfold PRF
  apply forall_congr'
  intro a
  apply forall_congr'
  intro d
  rw [uniform_equiv unpack (fun u : Port => bit (accept a d u))]

/-- Indexed private coins are independent of the Pre challenge. -/
theorem product_avg {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  unfold avg
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← Finset.sum_div]
  ring

theorem independent (H : Key → Key) (v : ℕ) (ε : ℝ) :
    Pre H v ε ↔
      ∀ (a : Machine) (loc : Option Reg), a.work ≤ v →
        avg (fun x => avg (fun coins : Table =>
          bit (H (result a loc (H x,coins)) = H x))) ≤ ε := by
  unfold Pre
  apply forall_congr'
  intro a
  apply forall_congr'
  intro loc
  rw [product_avg]

#print axioms uniform_equiv
#print axioms ordinary
#print axioms product_avg
#print axioms independent
end V2Model.Extract10
