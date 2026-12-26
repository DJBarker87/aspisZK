import d1route.Counting
import redirect3.Instances

noncomputable section
namespace V2Model.FG.Routed
open Capacity Chain Finset Redirect3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

private theorem batchSize {A J K D : Type} [Fintype J] [Fintype K] [Fintype D]
    {k a R : ℕ} (log : List (Row A)) (x y : (K → D) → J → A)
    (b : Fin k → Option D) (port : Fin a → K) (reg : Regular x y (fun _ => False))
    (cap : exclusions (Fintype.card J) log.length ≤ R) :
    (Fintype.card (K → D) - (safe log x y (fun h => Ideal.matchKey (h ∘ port) b)).card) *
      Fintype.card D ≤ (R+k*a) * Fintype.card (K → D) := by
  let bad := univ.filter (fun h : K → D => ∃ i j, b i = some (h (port j)))
  have sub : (safe log x y (fun h => Ideal.matchKey (h ∘ port) b))ᶜ ⊆
      (safe log x y (fun _ => False))ᶜ ∪ bad := by
    intro h hh
    simp only [safe,mem_compl,mem_filter,mem_univ,true_and] at hh
    by_cases sep : separate log (x h) (y h)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Classical.byContradiction
        fun no => hh ⟨sep,no⟩⟩)
    · exact mem_union_left _ (by simp [safe,sep])
  rw [← card_compl,Nat.add_mul]
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [Nat.add_mul,card_compl]
  exact Nat.add_le_add ((hidden log x y _ reg).trans (Nat.mul_le_mul_right _ cap))
    (Ideal.guesses b port)

variable {m a k t : ℕ} {O : Type} {c : Reader m a O}
variable (P : Plan c) (guess : Ideal.Guess (PubView m a) O Tail k)

/-- Sample the public view from one permutation and one vector of account keys. -/
def draw (z : Oracle × AccountKey a) :=
  let v := (totalRun P z.1 z.2).choose
  (z.2, guess v (c.play v z.1))

def projected (E : Ideal.Test Tail a k) :=
  Unlink.chance (univ.filter fun z => E (draw P guess z).1 (draw P guess z).2)

theorem projectedLaw (E : Ideal.Test Tail a k) :
    projected P guess E = rate (planGame P) (fun v o keys => E keys (guess v o)) := by
  unfold projected Unlink.chance rate
  apply congrArg (fun f : Finset (Oracle × AccountKey a) => (f.card : ℝ) / (Nat.card (Oracle × AccountKey a) : ℝ))
  ext z
  let v := (totalRun P z.1 z.2).choose
  obtain ⟨mv,h,keys,run⟩ := (totalRun P z.1 z.2).choose_spec
  rw [observed_iff, mem_filter, and_iff_right (mem_univ z)]
  constructor
  · exact fun hit => ⟨v,mv,h,keys,run,hit⟩
  · rintro ⟨w,l,g,key,other,hit⟩
    obtain ⟨eq,_,_⟩ := (planGame P).det run other (keys.trans key.symm)
    subst w
    exact hit

theorem listBound [NeZero a] (meter : Budget c t k) :
    projected P guess Ideal.matchKey ≤ keyCost (a+5*m) a k t 6 := by
  rw [projectedLaw,keyCost,← limbs]
  refine upperHit _ _ _ ?_ (planSplit P)
  intro x hx mv
  exact batchSize _ _ _ (guess x.1 x.2) Sum.inl (sparse P x.1 x.2 mv)
    (budget_cap P meter x hx)

#print axioms projectedLaw
#print axioms listBound
end V2Model.FG.Routed

namespace V2Model.D1Route
open FG.Routed FG.Chain Redirect3 V2.Campaign V2.Redirect2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable {a n r k t m : ℕ} {S O : Type} [Fintype S]
    (μ : PMF (Sample a n r)) (out : Sample a n r → Answers k)

/-- The implementation must realise the joint projection, including all
candidate prefixes. Each slice has m spend rows and a account keys. -/
structure Model (S O : Type) [Fintype S] (m t : ℕ) where
  coins : Ideal.Coins S
  reader : S → Reader m a O
  route : ∀ s, Plan (reader s)
  meter : ∀ s, Budget (reader s) t k
  guess : S → Ideal.Guess (PubView m a) O Tail k
  law : ∀ E : Ideal.Test Tail a k, mass μ (fun z => E (D1.part ∘ z.1)
    (fun i => (out z i).map (D1.part ∘ keyPart))) =
    ∑ s, coins.weight s * projected (route s) (guess s) E

theorem estimate [NeZero a] (d : Model μ out S O m t) :
    mass μ (fun z => guessed z.1 (out z)) ≤ keyCost (a+5*m) a k t 6 := by
  have sub : mass μ (fun z => guessed z.1 (out z)) ≤
      mass μ (fun z => Ideal.matchKey (D1.part ∘ z.1)
        (fun i => (out z i).map (D1.part ∘ keyPart))) := by
    apply V2.SimSound3.yes_pure_decide_le
    rintro z ⟨i,y,eq,j,same⟩
    exact ⟨i,j,by simp only [eq,Option.map_some,Function.comp_apply,same]⟩
  refine sub.trans ?_
  rw [d.law]
  refine (Finset.sum_le_sum (s := Finset.univ) fun s _ =>
    mul_le_mul_of_nonneg_left (listBound (d.route s) (d.guess s) (d.meter s))
      (d.coins.pos s)).trans_eq ?_
  rw [← Finset.sum_mul,d.coins.total,one_mul]

#print axioms estimate
end V2Model.D1Route
