import extract7.Example

noncomputable section
namespace V2Model.Extract7
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2Model.B3Replay.Joint3Wired
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096


open V2Model.FG.Capacity (exclusions)

def bound (h n k m Q u L : ℕ) : ℝ :=
  let d := h + 5*m
  let t := Q + (u + (8769*(Q + 1124*n) + 141981181480*k + k*(18334*n + 3)))
  ((exclusions d (t-d) + k*h + L*k*h : ℕ) : ℝ) / (V2.Sound.p : ℝ)^6 +
    h / (V2.Sound.p : ℝ)^10

theorem formula (h n k m Q u L : ℕ) :
    keyCost (h+5*m) h k (budget Q u n k) 6 + gap h k L = bound h n k m Q u L := by
  rw [budget,Joint3.workExt_eq,Nat.mul_comm n 18334]
  have card : Fintype.card Tail = V2.Sound.p ^ 6 := by simp
  unfold gap keyCost bound
  rw [card]
  push_cast
  ring

/-- The branching record includes the final submission decision. Each of the
k offers can have s alternatives, with dependencies between all choices. -/
theorem counted {I V O : Type} {h n r k m Q u a b s : ℕ} [NeZero h]
    (g : Game d1 I V h n r k) (send : Submit g)
    (P : ReplayLog (I × Option V) V n r k)
    (valid : ∀ z p, g.accept z p → V2.Sound.IOP.Payment.validPublic p.pay)
    {c : Reader m h O} (path : Plan c) (guess : Ideal.Guess (PubView m h) O Tail k)
    (meter : Budget c (budget Q u n k) k)
    (decode : Live.Tape n r → ((Fin r → Fin b) × (Fin n → Fin a) × Fin (s^k)) → Packet k)
    (records : ∀ x w, GoodKey x → ∃ j, packet g send P x w = decode w j) :
    let G := Hist.extended g send
    let R := recovery G (batch G P valid)
    mass (Live.simTapeJoint (keys h) n r) (fun z => guessed z.1 (answers G R z)) ≤
      bound h n k m Q u (b^r * (a^n * s^k)) := by
  intro G R
  rw [← formula]
  exact charge _ _ (route path guess _ meter (coverOfSize g send P valid path guess
    (fun w => (size g send P path guess w).trans
      (historyBound g send P path guess decode records))))

theorem single {I V O : Type} {h n r k m : ℕ}
    (g : Game d1 I V h n r k) (send : Submit g)
    (P : ReplayLog (I × Option V) V n r k)
    {c : Reader m h O} (path : Plan c) (guess : Ideal.Guess (PubView m h) O Tail k)
    (u : Packet k) (uniq : ∀ x w, ¬ predicted path guess (projKeys x) (packet g send P x w) →
      packet g send P x w = u) : Extract7.width g send P path guess ≤ 1 := by
  apply Finset.sup_le
  intro l hl
  obtain ⟨w,hw⟩ := (Finset.mem_filter.mp hl).2
  have sub : residual g send P path guess w ⊆ {u} := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_singleton.mpr (uniq x w (Finset.mem_filter.mp hx).2.2)
  change l ≤ _
  rw [← hw]
  exact (Finset.card_le_card sub).trans_eq (Finset.card_singleton _)

namespace Example
open V2Model.Extract6.Example (routing)

attribute [local irreducible] Pin3.runBatch B3Replay.offers Extract6.logAt game logs send

theorem oneExtra : Extract7.width game send logs routing guess ≤ 1 := by
  have baseline (y : Accounts 1) : predicted routing guess y (input 0) := by
    intro i d hit π
    by_cases first : i = 0
    · subst i
      exact ⟨0,hit⟩
    have miss := blank (Extract6.logAt 0) (offersAt 0) i (by rw [offersAt,ite_eq_right first])
    change (((Pin3.runBatch (Extract6.logAt 0) (offersAt 0)).val i).map _).map _ = _ at hit
    rw [miss] at hit
    contradiction
  apply single game send logs routing guess (input 1)
  intro x w no
  rw [(selected x w).2.2.1] at no ⊢
  generalize branch x w = j at no ⊢
  fin_cases j
  · exact (no (baseline _)).elim
  · rfl

theorem constants :
    gap 1 2 1 = 1 / (V2.Sound.p : ℝ)^10 + 2 / (V2.Sound.p : ℝ)^6 ∧
    gap 1 2 1 < 1 / (2:ℝ)^184 ∧
    keyCost 11 1 2 (2^60) 6 + gap 1 2 1 < 1 / (2:ℝ)^121 := by
  norm_num [gap,keyCost,exclusions,limbs,V2.Sound.p]

#print axioms formula
#print axioms counted
#print axioms oneExtra
#print axioms constants
end Example
end V2Model.Extract7
