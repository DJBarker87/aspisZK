import Priv.P10.Adaptive

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Secret
open PMF
open scoped Classical
set_option autoImplicit false
variable {K Z V I : Type} {U m a q n : ℕ} [NeZero U] {ε : ℝ}
local notation "Game" => Play K Z V I U m ε
local notation "W" => Labels m U

/-- Use a reserved background key for padding. A repeated request
retrieves the answer already in the cache. -/
def resume (pad : K) (h : History K U a) (b : Batch K Z U m I)
    (w : W) : History K U (a+m) where
  base := extended h b w
  prior := Fin.append h.prior (fun i => (b.input i (answers h b w).1).getD pad)

def real (pad : K) : {n q a : ℕ} → Game n q → History K U a → PMF V
  | _,_,_,.done v,_ => v
  | _,_,_,.ask k t,h => real pad (t (h.base k)) ⟨h.base,Fin.cons k h.prior⟩
  | _,_,_,.pay b _ _ t,h =>
      experiment fun w => real pad (t (b.emit (answers h b w).1)) (resume pad h b w)

variable [Fintype I] (pad : K)

theorem changeOne (h : History K U a) (b : Batch K Z U m I) (sim : PMF Z) (law)
    (t : Z → Game n q) :
    Close (experiment fun w => ideal (t (b.emit (answers h b w).1)) (extended h b w))
      (ideal (.pay b sim law t) h.base)
      (cost m (Fintype.card I) (a+q) U) := by
  rw [payIdeal]
  unfold ideal experiment
  rw [bind_comm (uniformOfFintype W),bind_comm (uniformOfFintype W)]
  exact mix _ (fun x => one h b (suffix t x))

theorem cost_mono (m g U : ℕ) {s t : ℕ} (h : s ≤ t) : cost m g s U ≤ cost m g t U := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)) _

theorem erase (t : Game n q) (h : History K U a) (R : ℕ)
    (budget : a+q+(n-1)*m ≤ R) :
    Close (real pad t h) (ideal t h.base) (n * cost m (Fintype.card I) R U) := by
  induction t generalizing a R with
  | done v =>
    simp only [ideal,dry,bind_const,real,Nat.cast_zero,zero_mul]
    exact Close.same _
  | @ask n q k t ih =>
    exact ih _ (a := a+1) ⟨h.base,Fin.cons k h.prior⟩ R (by omega)
  | @pay n q b sim law t ih =>
    rw [real,Nat.cast_succ,add_mul,one_mul]
    have size : (a+m)+q+(n-1)*m ≤ R ∨ n = 0 := by
      cases n with
      | zero => exact .inr rfl
      | succ n =>
        left
        simp only [Nat.add_sub_cancel,Nat.succ_mul] at budget ⊢
        omega
    refine Close.trans ?_ ((changeOne h b sim law t).mono (cost_mono _ _ _ (by omega)))
    apply mix
    intro w
    rcases size with size|rfl
    · exact ih _ (resume pad h b w) R size
    · have l := ih (b.emit (answers h b w).1) (resume pad h b w)
      have hz := l _ (le_refl _)
      rw [Nat.cast_zero,zero_mul] at hz ⊢
      exact hz

theorem many (t : Game n q) (h : History K U a) (R : ℕ)
    (budget : a+q+(n-1)*m ≤ R) :
    Close (real pad t h) (simulation t h.base)
      (min 1 (n * (cost m (Fintype.card I) R U + ε))) := by
  have cmp := (erase pad t h R budget).trans (simulate t h.base)
  rw [← mul_add] at cmp
  exact fun k => le_min (Close.one _ _ k) (cmp k)

#print axioms changeOne
#print axioms cost_mono
#print axioms erase
#print axioms many
end V2.ZK.Hybrid.Lazy.Secret
