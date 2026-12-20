import P13.Limit
import P14.Compare
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


variable (e : Fin orderF ≃ F) {a : Online.Input} (w : Witness a)
local notation "μ" => uniformOfFintype AllWords
local notation "out" => report e (renderPayment e a) w

def saltHit (b : Bucket) (x : AllWords) :=
  ∃ i s l, out x = .published i s l ∧ (l (top i)).isSome = true ∧
    ∃ j : Inactive, blank (x (saltSlot i j)) ∉ disclosed (out x) ∧
      ∃ k, query b k = blank (x (saltSlot i j))

attribute [local irreducible] report
theorem manyHits : ∃ b, 1414108 / 2^160 ≤ chance μ (saltHit e w b) := by
  let f := fun b x => if saltHit e w b x then (1:ℝ) else 0
  let E := fun x => seen (out x) ∧ unique ∅ x
  have point (x) : 1571232 * (@ite ℝ (E x) (Classical.propDecidable _) 1 0) ≤ ∑ b, f b x := by
    have nn (b) : 0 ≤ f b x := by unfold f; split <;> norm_num
    split
    next ok =>
      rw [mul_one]
      obtain ⟨⟨small,i,s,l,eq,yes⟩,uniq⟩ := ok
      have h : 785616 ≤ ∑ b, f b x / 2 := by
        refine manyBuckets ∅ x uniq i (out x) small (fun b => f b x / 2)
          (fun b => div_nonneg (nn b) (by norm_num)) ?_
        intro j no
        let d := x (saltSlot i j)
        have hit : saltHit e w (bucket d) x := by
          refine ⟨i,s,l,eq,yes,j,no,(layout d).2,?_⟩
          change blank (layout.symm ((layout d).1,(layout d).2)) = blank d
          rw [Prod.mk.eta,Equiv.symm_apply_apply]
        rw [show f (bucket d) x = 1 from if_pos hit]
      rw [← Finset.sum_div] at h
      linarith only [h]
    · rw [mul_zero]; exact Finset.sum_nonneg (fun b _ => nn b)
  have total : (∑ _ : Bucket, (1414108:ℝ) / 2^160) ≤ ∑ b, avg μ (f b) := by
    rw [sumMean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    refine le_trans ?_ (meanMono μ point)
    rw [scaled μ E 1571232]
    have t : 9/10 ≤ chance μ E := typical e w ∅ (by simp)
    linarith only [t]
  obtain ⟨b,_,hb⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty total
  exact ⟨b,hb⟩

theorem actualKey (b : Bucket) (x : AllWords) (hit : saltHit e w b x) (R : Finset Bytes) (h : Store)
    (agree : (runPayment R e (request w) h x).1 = out x) :
    ∃ k, query b k ∉ disclosed (out x) ∧
      (runPayment R e (request w) h x).2 (query b k) ≠ none := by
  obtain ⟨i,s,l,eq,yes,j,no,k,hk⟩ := hit
  refine ⟨k,?_⟩
  rw [hk]
  exact ⟨no,stored R e (request w) i j h x s l (agree.trans eq) yes⟩

variable {A : Type} [Fintype A] [Nonempty A] (E : A → Prop)
def anyHit (n : ℕ) := chance (uniformOfFintype (Fin n → A)) fun x => ∃ i, E (x i)

theorem addHit (n : ℕ) :
    anyHit E (n+1) = anyHit E n + chance (uniformOfFintype A) E * (1-anyHit E n) := by
  let test := fun x : Fin (n+1) → A => PMF.pure (decide (∃ i, E (x i)))
  have eq : anyHit E (n+1) = yes ((uniformOfFintype (Fin (n+1) → A)).bind test) := by
    rw [yes_bind]
    simp [test,yes,anyHit,chance,apply_ite ENNReal.toReal]; congr 1; funext u; split <;> simp_all only
  rw [eq,split (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm,yes_bind]
  have inner (x : A) : yes ((uniformOfFintype (Fin n → A)).bind fun y =>
      test (Fin.cons x y)) = (if E x then 1 else 0) * (1-anyHit E n) + anyHit E n := by
    rw [yes_bind]
    have iff (y : Fin n → A) : (∃ i, E ((Fin.cons x y : Fin (n+1) → A) i)) ↔ E x ∨ ∃ i, E (y i) := by
      rw [Fin.exists_fin_succ]; simp
    by_cases h : E x
    · simp [test,iff,h,yes,constantMean]
    · simp [test,iff,h,yes,chance,anyHit,apply_ite ENNReal.toReal]; congr 1; funext u; split <;> simp_all only
  change avg (uniformOfFintype A) (fun x => yes ((uniformOfFintype (Fin n → A)).bind
    fun y => test (Fin.cons x y))) = _
  simp only [inner]
  rw [average,add_comm]
  unfold chance avg
  rw [Finset.sum_mul]
  simp only [mul_assoc]

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
