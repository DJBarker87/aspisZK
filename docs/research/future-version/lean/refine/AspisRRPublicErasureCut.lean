import AspisRRCoinReject
import AspisRRLazyContext
import AspisRRTightScope

/-! Unqueried-region erasure for an adaptive continuation, and unnormalised
survivor density at one cut. Source freshness and first-hit mass are open. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.PublicErasureCut
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisRR.LazyContext

variable {I A O : Type}

/-- Only hidden oracle entries are replaced. Public prefix answers must be
outside hidden. Non-oracle state (nonce ledger and entropy cursor) is kept in
P's input/outcome, never reset by this operation. -/
def erase [DecidableEq I] (hidden : List I) (H replacement : I → A) : I → A :=
  fun a => if a ∈ hidden then replacement a else H a

def Hit (hidden : List I) (H : I → A) (P : Program I A O) : Prop :=
  ∃ av ∈ (eval H P).1, av.1 ∈ hidden

/-- The event is defined on the original adaptive run; no universal restriction
on all branches is needed. Induction also proves equality of the entire suffix
trace, so subsequent branching, publication and bottom coincide. -/
theorem adaptive_erasure [DecidableEq I] (hidden : List I) (H replacement : I → A)
    (P : Program I A O) (good : ¬ Hit hidden H P) :
    eval (erase hidden H replacement) P = eval H P := by
  induction P with
  | done o => rfl
  | ask a next ih =>
    have ha : a ∉ hidden := fun ha => good ⟨(a,H a),by simp [eval],ha⟩
    have he : erase hidden H replacement a = H a := by simp [erase,ha]
    have tail : ¬ Hit hidden H (next (H a)) := by
      rintro ⟨av,hm,hhidden⟩
      exact good ⟨av,List.mem_cons_of_mem _ hm,hhidden⟩
    simp only [eval,he,ih (H a) tail]

/-- Exact public outcome equality off Hit. This is not an estimate of Hit:
salted grammar alone does not establish entropy conditional on the cut. -/
theorem public_erasure [DecidableEq I] (hidden : List I) (H replacement : I → A)
    (P : Program I A O) (good : ¬ Hit hidden H P) :
    (eval (erase hidden H replacement) P).2 = (eval H P).2 :=
  congrArg Prod.snd (adaptive_erasure hidden H replacement P good)

/-- One-cut publication SUBMEASURE, including any common suffix kernel f.
There is no division by eventual publication/success probability. -/
def survivor [Fintype A] (μ : A → ℚ) (pole : A → Prop) (f : A → ℚ) : ℚ := by
  classical
  exact ∑ a, if pole a then 0 else μ a * f a

def coinSurvivor [Fintype A] (μ f : A → ℚ) (δ : ℚ) : ℚ :=
  (1-δ) * ∑ a, μ a * f a

theorem cut_submeasure [Fintype A] (μ f : A → ℚ) (pole : A → Prop)
    (δ : ℚ) (hδ : δ < 1) (hμ : ∀ a, 0 ≤ μ a) (hf : ∀ a, 0 ≤ f a) :
    survivor μ pole f ≤ poleFactor δ * coinSurvivor μ f δ := by
  classical
  have cancel : poleFactor δ * (1-δ) = 1 := inv_mul_cancel₀ (by linarith)
  unfold coinSurvivor
  rw [← mul_assoc,cancel,one_mul]
  apply Finset.sum_le_sum
  intro a _
  by_cases hp : pole a
  · simp only [if_pos hp]
    exact mul_nonneg (hμ a) (hf a)
  · simp only [if_neg hp,le_refl]

/-- Conditional fresh-chi atom law plus PoleSetBound's cardinality gives the
one-stage pole mass. μ must be the actual conditional law at that cut; cached
chi need not satisfy hFreshChi. No uniform-K substitution is made. -/
theorem fresh_chi_pole_mass [Fintype A] (μ : A → ℚ) (poles : Finset A)
    (atom : ℚ) (ha : 0 ≤ atom) (hFreshChi : ∀ a, μ a ≤ atom)
    (PoleSetBound : poles.card ≤ 856) :
    (∑ a ∈ poles, μ a) ≤ 856 * atom := by
  calc
    _ ≤ ∑ _a ∈ poles, atom := Finset.sum_le_sum (fun a _ => hFreshChi a)
    _ = (poles.card : ℚ) * atom := by simp
    _ ≤ 856 * atom := mul_le_mul_of_nonneg_right (by exact_mod_cast PoleSetBound) ha

#check @adaptive_erasure
#print axioms adaptive_erasure
#check @public_erasure
#print axioms public_erasure
#check @cut_submeasure
#print axioms cut_submeasure
#check @fresh_chi_pole_mass
#print axioms fresh_chi_pole_mass
end AspisRR.PublicErasureCut
end
