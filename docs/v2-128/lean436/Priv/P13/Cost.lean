import Priv.P13.Mismatch
import Priv.P13.Frequency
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

def coversStore (S : Finset Bytes) (h : Store) := ∀ k, k ∉ S → h k = none

theorem manyBuckets (S : Finset Bytes) (x : AllWords) (ok : unique S x) (i : Fin 8)
    (o : Outcome) (small : (disclosed o).card ≤ 1632) (f : Bucket → ℝ)
    (nn : ∀ b, 0 ≤ f b)
    (hit : ∀ j, blank (x (saltSlot i j)) ∉ disclosed o → 1/2 ≤ f (bucket (x (saltSlot i j)))) :
    785616 ≤ ∑ b, f b := by
  let addr := fun j => x (saltSlot i j)
  have inj : Function.Injective (bucket ∘ addr) := ok.1.comp (saltInj i)
  let good := Finset.univ.image (bucket ∘ addr) \ (disclosed o).image (bucket ∘ fun k => digest k 162)
  have size : 1571232 ≤ good.card := by
    apply le_trans _ (Finset.le_card_sdiff _ _)
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
    have bd : ((disclosed o).image (bucket ∘ fun k => digest k 162)).card ≤ 1632 :=
      Finset.card_image_le.trans small
    rw [show Fintype.card Inactive = 1572864 from Fintype.card_fin _]
    omega
  have le (b) (hb : b ∈ good) : 1/2 ≤ f b := by
    obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp yes
    apply hit
    intro h
    exact no (Finset.mem_image.mpr ⟨_,h,by simp only [Function.comp_apply,readSalt,addr]⟩)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
    (fun b _ _ => nn b))
  apply le_trans _ (Finset.sum_le_sum le)
  rw [Finset.sum_const,nsmul_eq_mul]
  have : (1571232 : ℝ) ≤ good.card := by exact_mod_cast size
  linarith only [this]

variable {V : Type} {n r : ℕ} (R : Bucket → Finset Bytes) (e : Fin orderF ≃ F)
  {a : Online.Input} (w : Witness a) (t : Bucket → Outcome → Calls V n r) (h : Store)
  (S : Finset Bytes)
local notation "μ" => uniformOfFintype AllWords
local notation "out" => report e (renderPayment e a) w
attribute [local irreducible] report runPayment
theorem scaled {A : Type} [Fintype A] (p : PMF A) (E : A → Prop) (c : ℝ) :
    avg p (fun x => c * (if E x then (1:ℝ) else 0)) = c * chance p E := by
  unfold chance avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

theorem paymentCost (size : S.card ≤ 2^50) (past : coversStore S h)
    (mem : ∀ d, blank d ∈ R (bucket d))
    (read : ∀ d o, visited e (t (bucket d) o) (blank d)) :
    707054 ≤ ∑ b, risk (R b) e w (renderPayment e a) (t b) h := by
  let f := fun b x => chance (uniformOfFintype (Future (R b) n))
    (exposure (R b) e w (renderPayment e a) (t b) h x)
  have nn (x b) : 0 ≤ f b x := by
    unfold f chance avg
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split <;> norm_num)
  let E := fun x => seen (out x) ∧ unique S x
  have point (x) : 785616 * (@ite ℝ (E x) (Classical.propDecidable _) 1 0) ≤ ∑ b, f b x := by
    split
    next ok =>
      rw [mul_one]
      obtain ⟨⟨small,i,s,l,eq,yes⟩,uniq⟩ := ok
      refine manyBuckets S x uniq i (out x) small (fun b => f b x) (nn x) ?_
      intro j free
      exact mismatch (R (bucket (x (saltSlot i j)))) e w h x (t (bucket (x (saltSlot i j))))
        (blank (x (saltSlot i j))) (mem (x (saltSlot i j))) (read (x (saltSlot i j)) _)
        (emptyAt h _ _ (past _ (uniq.2 _)) free)
        (fun agree => stored (R (bucket (x (saltSlot i j)))) e (request w) i j h x s l (agree.trans eq) yes)
    · rw [mul_zero]; exact Finset.sum_nonneg (fun b _ => nn x b)
  change _ ≤ ∑ b, avg μ (f b)
  rw [sumMean]
  apply le_trans _ (meanMono μ point)
  have bound : 9/10 ≤ chance μ E := typical e w S size
  rw [scaled μ E 785616]
  linarith only [bound]
#print axioms manyBuckets
#print axioms scaled
#print axioms paymentCost
end V2.ZK.Campaign.Seeded.Online.Wire
