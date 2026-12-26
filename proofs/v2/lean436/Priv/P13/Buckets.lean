import Priv.P12.Owner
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

abbrev Bucket := Fin (2^160)
abbrev Offset := Fin (2^96)
def layout : Digest ≃ Bucket × Offset := (finCongr (show radix = 2^160 * 2^96 by decide)).trans finProdFinEquiv.symm
def bucket (d : Digest) := (layout d).1
def blank (d : Digest) : Bytes := [0x10,0x72] ++ List.replicate 160 0 ++ octets d
theorem readSalt (d : Digest) : digest (blank d) 162 = d := by
  let a : Bytes := [0x10,0x72] ++ List.replicate 160 0
  have l : a.length = 162 := by simp [a]
  have h := Forest.recover a [] d
  rw [List.append_nil,l] at h
  exact h

def unique (S : Finset Bytes) (x : AllWords) :=
  Function.Injective (bucket ∘ x) ∧ ∀ j, blank (x j) ∉ S


theorem meanMono {A : Type} [Fintype A] (p : PMF A) {f g : A → ℝ}
    (h : ∀ i, f i ≤ g i) : avg p f ≤ avg p g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg

theorem constantMean {A : Type} [Fintype A] (p : PMF A) (v : ℝ) :
    avg p (fun _ => v) = v := by rw [avg,← Finset.sum_mul,mass,one_mul]

theorem sumMean {A B : Type} [Fintype A] [Fintype B] (p : PMF A) (f : B → A → ℝ) :
    ∑ b, avg p (f b) = avg p fun a => ∑ b, f b a := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem coverMean {A B : Type} [Fintype A] [Fintype B] (p : PMF A)
    (E : A → Prop) (F : B → A → Prop) (h : ∀ x, E x → ∃ j, F j x)
    (c : ℝ) (cost : ∀ j, chance p (F j) ≤ c) :
    chance p E ≤ Fintype.card B * c := by
  let f := fun j x => if F j x then (1:ℝ) else 0
  have upper (x : A) : (if E x then (1:ℝ) else 0) ≤ ∑ j, f j x := by
    have nn (j) (_ : j ∈ Finset.univ) : 0 ≤ f j x := by unfold f; split <;> simp
    split
    next bad =>
      obtain ⟨j,hj⟩ := h x bad
      exact (show (1:ℝ) = f j x from (if_pos hj).symm).le.trans
        (Finset.single_le_sum nn (Finset.mem_univ j))
    · exact Finset.sum_nonneg nn
  unfold chance
  refine le_trans (b := avg p fun x => ∑ j, f j x) (meanMono p upper) ?_
  rw [← sumMean p f]
  apply le_trans (Finset.sum_le_sum (fun j _ => cost j))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

abbrev Clash (S : Finset Bytes) := Fin internal × ((Fin internal × Offset) ⊕ ↥S)
def conflict (S : Finset Bytes) (j : Clash S) (x : AllWords) : Prop :=
  match j.2 with
  | .inl (k,r) => j.1 ≠ k ∧ x j.1 = layout.symm (bucket (x k),r)
  | .inr b => x j.1 = digest b.val 162

local notation "μ" => uniformOfFintype AllWords
theorem sparse (S : Finset Bytes) (h : S.card ≤ 2^50) :
    chance μ (fun x => ¬unique S x) ≤ 1/1000 := by
  let f := fun j x => if conflict S j x then (1:ℝ) else 0
  have each (j : Clash S) : avg μ (f j) ≤ 1 / (radix : ℝ) := by
    rcases j with ⟨i,⟨k,r⟩|b⟩
    · by_cases e : i = k
      · exact guess i (fun _ => 0) (fun _ _ _ => rfl) (conflict S (i,.inl (k,r)))
          (fun _ ht => False.elim (ht.1 e))
      exact guess i (fun x => layout.symm (bucket (x k),r))
        (fun _ _ eq => by rw [eq k (Ne.symm e)]) (conflict S (i,.inl (k,r))) (fun _ ht => ht.2)
    · exact guess i (fun _ => digest b.val 162) (fun _ _ _ => rfl)
        (conflict S (i,.inr b)) (fun _ ht => ht)
  have hit (x) (bad : ¬unique S x) : ∃ j, conflict S j x := by
    by_contra! no
    apply bad
    constructor
    · intro i k eq
      by_contra ne
      apply no (i,.inl (k,(layout (x i)).2))
      refine ⟨ne,?_⟩
      change bucket (x i) = bucket (x k) at eq
      rw [← eq]; exact (layout.symm_apply_apply _).symm
    · intro i hi
      exact no (i,.inr ⟨_,hi⟩) (readSalt _).symm
  apply le_trans (coverMean μ (fun x => ¬unique S x) (conflict S) hit (1 / (radix : ℝ)) each)
  have size : Fintype.card (Clash S) ≤ 2^154 := by
    unfold Clash Offset
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_fin,Fintype.card_fin]
    unfold internal
    omega
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr size)
    (by positivity : (0:ℝ) ≤ 1 / (radix : ℝ))).trans (by norm_num [radix])

#print axioms readSalt
#print axioms meanMono
#print axioms constantMean
#print axioms sumMean
#print axioms coverMean
#print axioms sparse
end V2.ZK.Campaign.Seeded.Online.Wire
