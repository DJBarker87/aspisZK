import joint.Limits

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open FG.Routed FG.Chain V2.Redirect

variable {h n r k t m : ℕ} {S O : Type} [Fintype S]
    (μ : PMF (Sample h n r)) (out : Sample h n r → Answers k)

/-- Only a one-sided comparison for a single event is needed. An additive
gap allows different probabilities in the fixed and ideal models. -/
structure Route (S O : Type) [Fintype S] (m t : ℕ) (gap : ℝ) where
  coins : Ideal.Coins S
  reader : S → Reader m h O
  path : ∀ s, Plan (reader s)
  meter : ∀ s, Budget (reader s) t k
  guess : S → Ideal.Guess (PubView m h) O Tail k
  compare : mass μ (fun z => Ideal.matchKey (D1.part ∘ z.1)
      (fun i => (out z i).map (D1.part ∘ keyPart))) ≤
    (∑ s, coins.weight s * projected (path s) (guess s) Ideal.matchKey) + gap

def exactRoute (d : D1Route.Model μ out S O m t) : Route μ out S O m t 0 :=
  ⟨d.coins,d.reader,d.route,d.meter,d.guess,by rw [d.law,add_zero]⟩

theorem charge [NeZero h] {gap : ℝ} (d : Route μ out S O m t gap) :
    mass μ (fun z => guessed z.1 (out z)) ≤ keyCost (h+5*m) h k t 6 + gap := by
  refine (yes_pure_decide_le _ _ _ ?_).trans (d.compare.trans (add_le_add ?_ le_rfl))
  · rintro z ⟨i,y,eq,j,same⟩
    exact ⟨i,j,by simp only [eq,Option.map_some,Function.comp_apply,same]⟩
  · refine (Finset.sum_le_sum (s := Finset.univ) fun s _ =>
      mul_le_mul_of_nonneg_left (listBound (d.path s) (d.guess s) (d.meter s))
        (d.coins.pos s)).trans_eq ?_
    rw [← Finset.sum_mul,d.coins.total,one_mul]

/-- The candidate type alone permits a function that reads a private key.
This is a counterexample to inferring the law from the types. -/
def privateInput (z : Sample 1 n r) : Answers 1 :=
  fun _ => some (joinInput (z.1 0) (z.1 0))

theorem noUniversalLaw (law : PMF (Sample 1 n r)) :
    ¬ Nonempty (D1Route.Model law privateInput S O 1 100) := by
  rintro ⟨d⟩
  have all : (fun z : Sample 1 n r => guessed z.1 (privateInput z)) = fun _ => True := by
    funext z
    exact propext (iff_true_intro ⟨0,_,rfl,0,keyPart_joinInput _ _⟩)
  have h := D1Route.estimate _ _ d
  rw [all] at h
  have one : mass law (fun _ => True) = 1 := by
    simp [V2.Campaign.mass,V2.ZK.yes]
  rw [one] at h
  exact (show keyCost (1+5*1) 1 1 100 6 < 1 by
    norm_num [keyCost,FG.Capacity.exclusions,V2.Sound.p]) |>.not_ge h

#print axioms exactRoute
#print axioms charge
#print axioms noUniversalLaw
end V2Model.B3.Hist
