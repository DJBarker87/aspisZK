import redirect3.Offset

noncomputable section
namespace V2Model.Redirect3
open FG.Capacity FG.Unlink V2.Campaign V2.Redirect2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {h n r k t : ℕ} {O S : Type} [Fintype S]

def keyCost (m h k t words : ℕ) : ℝ :=
  ((exclusions m (t-m) + k*h : ℕ) : ℝ) / ((V2.Sound.p^words : ℕ) : ℝ)

namespace Offset

theorem scale :
    Nat.card (Hidden h) * Nat.card (View h) = Nat.card (Secret h) * Nat.card (RowId h → W) := by
  simp only [Nat.card_eq_fintype_card,Hidden,View,Secret,W,Slot,Fintype.card_fun,
    Fintype.card_sum,Fintype.card_prod,pow_add,mul_pow,mul_assoc]

theorem limbs : Fintype.card FG.Chain.Head = V2.Sound.p ^ 4 := by
  have m (q : ℕ) [NeZero q] : Nat.card (ZMod q) = q :=
    Nat.card_eq_fintype_card.trans (ZMod.card q)
  rw [Fintype.card_fun,Fintype.card_fin, ← Nat.card_eq_fintype_card]
  exact congrArg (fun x : ℕ => x ^ 4) (m V2.Sound.p)

structure Meter (a : Reader h O) (t k : ℕ) where
  extra : View h → Equiv.Perm W → Work.Receipt k
  paid : ∀ v π, (a.log (a.play v π)).length + (extra v π).total + 3*h ≤ t
  regime : t < 2^128

private theorem generated {A I K D V B P : Type} [Fintype A] [Fintype V]
    (G : FG.Capacity.Game A I K D V B P) (x) (hx : x ∈ transcripts G) :
    ∃ v π, (v,G.play v π) = x := by
  obtain ⟨⟨v,π⟩,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨v,π,rfl⟩

theorem controlled [NeZero h] (a : Reader h O) (b : Meter a t k) :
    Controlled (rows a) (exclusions (3*h) (t-3*h)) where
  regular x _ := regular a x.1 x.2
  cap x hx := by
    obtain ⟨v,π,rfl⟩ := generated _ _ hx
    change exclusions (Fintype.card (Fin h × Phase)) (a.log (a.play v π)).length ≤ _
    rw [Fintype.card_prod,Fintype.card_fin,show Fintype.card Phase = 3 by decide,Nat.mul_comm h 3]
    have l : (a.log (a.play v π)).length ≤ t-3*h := by have := b.paid v π; omega
    unfold exclusions
    exact Nat.add_le_add (Nat.mul_le_mul_left _ l)
      (Nat.add_le_add (Nat.mul_le_mul_left _ l) le_rfl)

variable (μ : PMF (Sample h n r)) (out : Sample h n r → Answers k)

structure Model (S O : Type) [Fintype S] (t : ℕ) where
  coins : Ideal.Coins S
  reader : S → Reader h O
  meter : ∀ s, Meter (reader s) t k
  guess : S → Ideal.Guess (View h) O FG.Chain.Head k
  law : Ideal.Realises coins (fun s => rows (reader s)) Sum.inl guess part μ out

theorem estimate [NeZero h] (a : Model μ out S O t) :
    mass μ (fun z => guessed z.1 (out z)) ≤ keyCost (3*h) h k t 4 := by
  unfold keyCost
  rw [← limbs]
  exact Ideal.ownerBound a.coins _ _ _ _ _ _ _ scale
    (fun s => controlled (a.reader s) (a.meter s)) a.law

end Offset

namespace D1
open FG.Chain
variable (μ : PMF (Sample h n r)) (out : Sample h n r → Answers k)

def part (x : V2.Redirect2.Key) : Tail := fun j => x ⟨j.val,by omega⟩

structure Model (S O : Type) [Fintype S] (t : ℕ) where
  coins : Ideal.Coins S
  reader : S → Reader h O
  route : ∀ s, Plan (reader s)
  meter : ∀ s, Budget (reader s) t k
  guess : S → Ideal.Guess (FG.Chain.View h) O Tail k
  law : Ideal.Realises coins (fun s => campaign (route s)) Sum.inl guess part μ out

theorem estimate [NeZero h] (a : Model μ out S O t) :
    mass μ (fun z => guessed z.1 (out z)) ≤ keyCost (6*h) h k t 6 := by
  unfold keyCost
  rw [← limbs]
  exact Ideal.ownerBound a.coins _ _ _ _ _ _ _ scale
    (fun s => checked (a.route s) (a.meter s)) a.law

end D1

#print axioms Offset.scale
#print axioms Offset.limbs
#print axioms Offset.controlled
#print axioms Offset.estimate
#print axioms D1.estimate
end V2Model.Redirect3
