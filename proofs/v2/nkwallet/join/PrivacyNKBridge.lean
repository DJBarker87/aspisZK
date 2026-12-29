import nkwallet.join.LazyCampaignNK
import nkwallet.join.LogUpPoleNK

noncomputable section
namespace V2.MultiRho.NK
open PMF ZK Sound.RO Sound.RO.Exchange ZK.Hybrid ZK.Hybrid.Lazy
open ZK.Campaign ZK.Campaign.Deferred ZK.Campaign.Seeded ZK.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

open Wire Joint Attempted ProverRefine2.NK
variable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F) (H : Hash)

/-- Fresh private digest words, retaining the same public hash function and all
failure branches of the sampler. -/
def independent : {n r : ℕ} → Online.Calls V n r → PMF V
  | _,_,.done v => v
  | _,_,.ask b t => independent (t (H b))
  | _,_,.pay c t => (uniformOfFintype AllWords).bind fun y =>
      independent (t (resultOf e H c (coinsAt e y)))

theorem independentEq (t : Online.Calls V n r) :
    Secret.ideal (Online.compile e t) H = independent e H t := by
  induction t with
  | done => simp only [Online.compile,Secret.ideal,Secret.dry,bind_const,independent]
  | ask b t ih => rw [askIdeal,independent,ih]
  | pay c t ih =>
    rw [Online.payIdeal,independent]
    apply congrArg (PMF.bind _)
    funext y
    rw [← ih]
    simp only [Online.issue,Secret.ideal,dryDrive,resultOf,logOf]

variable (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
  (t : Client I V n r)

def freshCampaign :=
  (uniformOfFintype (Table (keys e family w t))).bind fun u =>
    independent e (Deferred.oracle _ start u) (calls family w t)

def seedCost (n q k p : ℕ) :=
  (n : ℝ) * Secret.cost internal 200 (Seeded.Strict.limit n q k p) radix

theorem seededToFresh (law : PMF (Randomness (keys e family w t) n))
    (entropy : CSPRNGUniform law) (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) :
    ZK.Close (campaignFrom e family w t law) (freshCampaign e family w t)
      (seedCost n q k p) := by
  rw [campaignEq e family w t law entropy]
  have cmp := Online.many e (uniformOfFintype (Table (keys e family w t)))
    (fun _ => calls family w t) (Deferred.oracle _ start) q k p budget
  simp only [Online.fresh,independentEq] at cmp
  exact cmp

/-- Record both directions of the interaction in order, including aborts and repeats. -/
abbrev EventLog (I : Type) := List ((Bytes × Digest) ⊕ (I × Wire.Result))

def recordAll : {n r : ℕ} → Client I V n r → EventLog I → Client I (EventLog I) n r
  | _,_,.done _,l => .done (PMF.pure l.reverse)
  | _,_,.ask b u,l => .ask b fun d => recordAll (u d) (.inl (b,d) :: l)
  | _,_,.pay i u,l => .pay i fun a => recordAll (u a) (.inr (i,a) :: l)

theorem jointView (law : PMF (Randomness (keys e family w (recordAll t [])) n))
    (entropy : CSPRNGUniform law) (Q : ℕ) (budget : r ≤ Q) :
    ZK.Close (campaignFrom e family w (recordAll t []) law)
      (freshCampaign e family w (recordAll t [])) (seedCost n Q 0 0) :=
  seededToFresh e family w _ law entropy Q 0 0 (by omega)

/-- The joint privacy theorem starts from the seeded game. Its first summand
already includes the cost of replacing private derivation by fresh digest words. -/
theorem seededPrivacy (law : PMF (Randomness (keys e family w t) n))
    (entropy : CSPRNGUniform law) (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p)
    (masked : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2) :
    ZK.Close (campaignFrom e family w t law) (interact e family t start)
      (campaignBound n q k p) := by
  rw [campaignEq e family w t law entropy]
  exact campaignPrivacy_rustSkipOnPole e family w t q k p budget masked

theorem ownerSeedCost :
    seedCost (2^20) (2^96) (2^20) (2^20) =
      ((2:ℝ)^20 * (151520064^2 + 200 * (1 + 2^96 + 1369*2^20 + 2^28*2^21))) / 2^256 ∧
    seedCost (2^20) (2^96) (2^20) (2^20) < dy 132 := by
  norm_num [seedCost,Secret.cost,internal,Seeded.Strict.limit,radix,dy]

theorem ownerPrivacy {r : ℕ} (u : Client I V (2^20) r)
    (law : PMF (Randomness (keys e family w u) (2^20))) (entropy : CSPRNGUniform law)
    (budget : r ≤ 2^96 + 1369*2^20 + 2^28*2^20)
    (masked : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2) :
    ZK.Close (campaignFrom e family w u law) (interact e family u start)
      (620901 / 10^45) ∧ (620901 / 10^45 : ℝ) < dy 130 := by
  exact ⟨(seededPrivacy e family w u law entropy _ _ _ budget masked).mono
    owner_campaignBound_enclosure.2.le,by norm_num [dy]⟩

#print axioms jointView
#print axioms seededToFresh
#print axioms seededPrivacy
#print axioms ownerSeedCost
#print axioms ownerPrivacy
end V2.MultiRho.NK
