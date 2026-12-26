import extract10.Games

noncomputable section
namespace V2Model.Extract10
open V2Model.B3 V2Model.B3.Joint3 V2Model.B3.Hist V2Model.B3.Together
open Redirect3 FG V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2
open V2.Sound.Geom V2.ZK3 V2.Sound.RO V2.Sound.RO.Exchange.Strict.Run
open Extract9 (algorithm solve_eq ownerMatch eps classify)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {h n r k Q u level : ℕ} {I V : Type}
local notation "μ" => Live.simTapeJoint (Extract7.keys h) n r

theorem mass_avg (E : Keys h → Prop) :
    mass (Extract7.keys h) E = V2.Redirect2.avg (fun x => bit (E x)) := by
  have e := (yes_map_bool_eq_chance E).trans (prob_eq_chance E).symm
  rw [V2.Sound.prob,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at e
  rw [show mass (Extract7.keys h) E = _ from e]
  simp only [V2.Redirect2.avg,bit,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    mul_one,V2.Sound.event]

def oneLoss (level h k t : ℕ) := cappedWork level (t + Extract10.overhead h k)

def ownerLimit (level h k t : ℕ) : ℝ :=
  h / (V2.Sound.p : ℝ)^10 + h * (oneLoss level h k t + oneLoss level h k t)

variable (g : Game d1 I V h n r k) (w : Extract9.Wallet g) (send : Submit g)
    (P : ReplayLog (I × Option V) V n r k)
    (valid : ∀ z a, g.accept z a → V2.Sound.IOP.Payment.validPublic a.pay)
local notation "G" => extended g send
local notation "R" => recovery G (batch G P valid)
local notation "T" => Extract7.budget Q u n k

/-- Fix the independent tape before choosing code. Require all k answers
on every good key vector. Charge invalid and repeated queries as well.
The whole program must fit the caller, auxiliary and extraction allowances. -/
def Metered (Q u : ℕ) : Prop :=
  ∀ sw ∈ (simWorldLaw v2EquivF_comp n r).support, ∃ c : Code k,
    (∀ x : Keys h, (run (ports (Extract9.expose x)) c.body (fun _ => 0)).cost.total ≤
      Q + (u + stepsExt G P (x,sw))) ∧
    ∀ x : Keys h, GoodKey x → ∀ i, read c (ports (Extract9.expose x)) i =
      (algorithm g w send P (Extract9.expose x) sw i).getD 0

variable (pre : Pre V2.Redirect2.owner (Extract7.budget Q u n k + Extract10.overhead h k)
      (oneLoss level h k (Extract7.budget Q u n k)))
    (prf : PRF family (Extract7.budget Q u n k + Extract10.overhead h k)
      (oneLoss level h k (Extract7.budget Q u n k)))
    (meter : Metered g w send P Q u)
    (size : ∀ z, stepsExt (Hist.extended g send) P z ≤ workExt (Q + 1124*n) k n)

include pre prf meter size in
theorem fixed (sw : Live.Tape n r) (hs : sw ∈ (simWorldLaw v2EquivF_comp n r).support) :
    mass (Extract7.keys h) (fun x => ownerMatch g send P valid (x,sw)) ≤
      ownerLimit level h k T := by
  obtain ⟨c,price,eq⟩ := meter sw hs
  have cost : bill c.body ≤ T := by
    have e := price 0
    rw [charged] at e
    exact e.trans (Nat.add_le_add_left (Nat.add_le_add_left (size _) _) _)
  let allHits := fun x : Keys h => ∃ j, hit c x j
  have counted : mass (Extract7.keys h) allHits ≤
      h * (oneLoss level h k T + oneLoss level h k T) := by
    rw [mass_avg]
    exact Extract10.many pre prf c cost
  refine (splitMass _ _ (fun x => ¬ GoodKey x) allHits ?_).trans
    (add_le_add (delta_uniform h) counted)
  rintro x ⟨i,_,a,ha,j,hj⟩
  by_cases ok : GoodKey x
  · refine .inr ⟨j,i,?_⟩
    have e := eq x ok i
    rw [expose_eq,Extract9.algorithm,solve_eq g w send P valid x ok sw,ha] at e
    rw [e]
    exact hj
  · exact .inl ok

include pre prf meter size in
theorem owners : mass μ (ownerMatch g send P valid) ≤ ownerLimit level h k T := by
  unfold Live.simTapeJoint V2.Campaign.mass
  rw [PMF.map_bind]
  simp only [PMF.map_comp]
  change V2.ZK.yes ((Extract7.keys h).bind fun x => (simWorldLaw v2EquivF_comp n r).bind
    fun sw => PMF.pure (decide (ownerMatch g send P valid (x,sw)))) ≤ _
  rw [PMF.bind_comm]
  apply yes_bind_le
  · unfold ownerLimit oneLoss cappedWork workCurve
    split <;> positivity
  · exact fun sw hs => fixed g w send P valid pre prf meter size sw hs

include pre prf meter size in
theorem eps_le (serial : mass μ (nfHit G R) ≤ cappedWork level (T + 4)) :
    eps g send P valid ≤ min 1 (ownerLimit level h k T + cappedWork level (T + 4)) :=
  le_min (yes_le_one _) ((yes_pure_decide_le _ _ _ (classify g send P valid)).trans
    ((union μ _ _).trans (add_le_add (owners g w send P valid pre prf meter size) serial)))

#print axioms mass_avg
#print axioms fixed
#print axioms owners
#print axioms eps_le
end V2Model.Extract10
