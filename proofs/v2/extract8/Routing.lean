import extract8.Counting

noncomputable section
namespace V2Model.Extract8
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2Model.Extract7
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V O : Type} {h n r k m t : ℕ} {c : Reader m h O}
    (path : Plan c) (guess : Ideal.Guess (PubView m h) O Tail k)
    (out : Sample h n r → Answers k)

def loss (h k : ℕ) : ℝ :=
  h / (V2.Sound.p : ℝ)^10 + (k*h : ℕ) / (V2.Sound.p : ℝ)^6

/-- Test each slot separately. The log and every offer may vary with x. -/
def unlisted (w : Live.Tape n r) (x : Keys h) (i : Fin k) (a : Tail) :=
  GoodKey x ∧ candidates (out (x,w)) i = some a ∧
  ¬ ∀ π : Oracle, ∃ l, (draw path guess (π,projKeys x)).2 l = some a

def Local : Prop :=
  ∀ w ∈ (simWorldLaw v2EquivF_comp n r).support, Separates (unlisted path guess out w)

theorem fixed (w : Live.Tape n r) (sep : Separates (unlisted path guess out w)) :
    mass (Extract7.keys h) (fun x => Ideal.matchKey (projKeys x) (candidates (out (x,w)))) ≤
    projected path guess Ideal.matchKey + loss h k := by
  let bad := fun x : Keys h => ¬ GoodKey x
  let hit := fun x => ∃ i j, unlisted path guess out w x i (projKeys x j)
  have estimate := perSubmission _ sep
  rw [limbs,Nat.cast_pow] at estimate
  refine (splitMass _ _ (fun x => certain path guess (projKeys x)) (fun x => bad x ∨ hit x) ?_).trans
    (add_le_add (baseline path guess) ((splitMass _ _ bad hit (fun _ e => e)).trans
      (add_le_add (delta_uniform h) estimate)))
  rintro x ⟨i,j,e⟩
  by_cases ok : GoodKey x
  · by_cases listed : ∀ π : Oracle, ∃ l, (draw path guess (π,projKeys x)).2 l = some (projKeys x j)
    · left
      intro π
      obtain ⟨l,hl⟩ := listed π
      exact ⟨l,j,hl⟩
    · exact .inr (.inr ⟨i,j,ok,e,listed⟩)
  · exact .inr (.inl ok)

theorem compare (sep : Local path guess out) :
    mass (Live.simTapeJoint (Extract7.keys h) n r) (fun z =>
      Ideal.matchKey (projKeys z.1) (candidates (out z))) ≤
      projected path guess Ideal.matchKey + loss h k := by
  unfold Live.simTapeJoint V2.Campaign.mass
  rw [PMF.map_bind]
  simp only [PMF.map_comp]
  change V2.ZK.yes ((Extract7.keys h).bind fun x => (simWorldLaw v2EquivF_comp n r).bind fun w =>
    PMF.pure (decide (Ideal.matchKey (projKeys x) (candidates (out (x,w)))))) ≤ _
  rw [PMF.bind_comm]
  apply yes_bind_le
  · unfold projected Unlink.chance loss
    positivity
  · exact fun w hw => fixed path guess out w (sep w hw)

def route (meter : Budget c t k) (sep : Local path guess out) :
    Route (Live.simTapeJoint (Extract7.keys h) n r) out Unit O m t (loss h k) where
  coins := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  reader _ := c
  path _ := path
  meter _ := meter
  guess _ := guess
  compare := by
    simp only [Finset.univ_unique,Finset.sum_singleton,one_mul]
    exact compare path guess out sep

variable (g : Game d1 I V h n r k) (send : Submit g)
    (P : ReplayLog (I × Option V) V n r k)
    (valid : ∀ z a, g.accept z a → V2.Sound.IOP.Payment.validPublic a.pay)

local notation "G" => Hist.extended g send
local notation "R" => recovery G (batch G P valid)
local notation "Y" => answers G R
def onPacket (z : Sample h n r) := Extract7.read (packet g send P z.1 z.2)

/-- Route the existing PIN-5 reader on the sampled packet, including any
answers on unready tapes or rejected offers required by the joint theorem. -/
def pinned (meter : Budget c t k) (sep : Local path guess (onPacket g send P)) :
    Route (Live.simTapeJoint (Extract7.keys h) n r) Y Unit O m t (loss h k) :=
  route path guess _ meter sep

theorem owner [NeZero h] {Q u : ℕ} (meter : Budget c (budget Q u n k) k)
    (sep : Local path guess (onPacket g send P)) :
    mass (Live.simTapeJoint (Extract7.keys h) n r) (fun z => guessed z.1 (Y z)) ≤
      keyCost (h+5*m) h k (budget Q u n k) 6 + loss h k :=
  charge _ _ (pinned path guess g send P valid meter sep)

#print axioms fixed
#print axioms compare
#print axioms route
#print axioms pinned
#print axioms owner
end V2Model.Extract8
