import redirect3.Secure
import redirect3.D1

noncomputable section
namespace V2Model.Redirect3
open V2.Redirect2 V2.Campaign V2.SimSound3 FG
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {h n r k : ℕ} {f : Derive}

/-- Compare with every requested instruction, even if a second instruction
for the same note would authorise the submitted bytes. -/
def altered (g : Game f I V h n r k) (x : Keys h) (v : View I) :=
  ∃ i, let a := (plan g x).submit v i
       g.accept v.1 a ∧ ∃ j ∈ v.2,
         a.pay.nullifier = (g.wallet x j).data.nullifier ∧ changed a.pay (g.wallet x j).data

def conflict (g : Game f I V h n r k) (x : Keys h) (v : View I) :=
  ∃ l ∈ v.2, ∃ j ∈ v.2, (g.spend x l).origin = (g.spend x j).origin ∧
    changed (g.wallet x l).data (g.wallet x j).data

/-- The conflict charge only needs to cover actually requested instructions.
In particular, two mutually exclusive branches may choose different amounts. -/
theorem alternatives (g : Game f I V h n r k) (x : Keys h) (v : View I)
    (bad : altered g x v) : win g x v ∨ conflict g x v := by
  obtain ⟨i,acc,j,hj,serial,diff⟩ := bad
  let a := (plan g x).submit v i
  by_cases auth : authorised g x v (g.spend x j) a
  · obtain ⟨l,hl,same,bytes⟩ := auth
    refine .inr ⟨l,hl,j,hj,same,?_⟩
    have equal : ¬ changed a.pay (g.wallet x l).data := fun d => binds d bytes
    unfold changed at *
    push Not at equal
    obtain ⟨tr,rc,wd,fee,payout⟩ := equal
    rcases diff with d | ⟨t,d⟩ | ⟨t,d⟩ | d | d
    · exact .inl (tr ▸ d)
    · exact .inr (.inl ⟨tr ▸ t,(rc t) ▸ d⟩)
    · obtain ⟨addr,amt⟩ := wd t
      exact .inr (.inr (.inl ⟨tr ▸ t,by rw [← addr,← amt]; exact d⟩))
    · exact .inr (.inr (.inr (.inl (fee ▸ d))))
    · exact .inr (.inr (.inr (.inr (payout ▸ d))))
  · exact .inl ⟨i,acc,g.spend x j,List.mem_append_left _ (List.mem_map_of_mem hj),
      serial.trans (g.serial x j).symm,auth⟩

theorem chargeConflict (g : Game f I V h n r k) (μ : PMF (Keys h × Live.CampaignOut I V))
    (bad : Keys h → View I → Prop) (sub : ∀ x v, win g x v → bad x v)
    {B : ℝ} (cost : mass μ (liftEvent bad) ≤ B) :
    mass μ (liftEvent fun x v => altered g x v ∨ bad x v) ≤
      min 1 (B + mass μ (liftEvent (conflict g))) := by
  refine le_min (yes_le_one _) ((splitMass μ _ (liftEvent bad) (liftEvent (conflict g)) ?_).trans
    (add_le_add cost le_rfl))
  rintro z (diff|loss)
  · exact (alternatives g z.1 _ diff).imp_left (sub _ _)
  · exact .inl loss

variable {S O : Type} [Fintype S] {Q u : ℕ} [NeZero h] {curve : ℕ → ℚ}

theorem pin3Payments (g : Game offset I V h n r k) (W : Pin.Wallet g) (p : Pin.Pool g)
    (reg : Pin.Registry g W p) (law : PMF (Keys h)) (a : Pin.Meter g W law Q)
    (w : Checks g (Pin.recovery g W) (Pin.history g W p reg.present) law Q u 4)
    (b : Binding g (Pin.recovery g W) (Pin.history g W p reg.present) (Pin.spends g W) law Q u curve)
    (ideal : Offset.Model (Live.simTapeJoint law n r) (answers g (Pin.recovery g W)) S O (Q+u)) :
    let actual := Pin.run g W law
    mass actual (liftEvent fun x v => altered g x v ∨ Pin.joint g W p x v) ≤
      min 1 (fullBound n Q u 4 (keyCost (3*h) h k (Q+u) 4) curve +
        mass actual (liftEvent (conflict g))) :=
  chargeConflict g _ _ (fun _ _ h => .inr (.inl h))
    (secureAdaptive g W p reg law a w b ideal).2.2.2

theorem d1Payments (g : Game d1 I V h n r k) (R : Recovery g)
    (H : History g R) (E : Spends g R) (reg : D1.Complete g R H)
    (law : PMF (Keys h)) (dist : Keys h → PMF (Live.CampaignOut I V))
    (s : Simulation g R law dist Q) (w : Checks g R H law Q u 6)
    (b : Binding g R H E law Q u curve)
    (ideal : D1.Model (Live.simTapeJoint law n r) (answers g R) S O (Q+u)) :
    let actual := Live.jointCampaign law dist
    mass actual (liftEvent fun x v => altered g x v ∨ D1.joint g R H E x v) ≤
      min 1 (fullBound n Q u 6 (keyCost (6*h) h k (Q+u) 6) curve +
        mass actual (liftEvent (conflict g))) :=
  chargeConflict g _ _ (fun _ _ h => .inl h)
    (secureD1Adaptive g R H E reg law dist s w b ideal).2

#print axioms alternatives
#print axioms chargeConflict
#print axioms pin3Payments
#print axioms d1Payments
end V2Model.Redirect3
