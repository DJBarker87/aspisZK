import Priv.P13.Disclosure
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

def observeRoot (o : Outcome) := PMF.pure (decide (seen o))

variable (e : Fin orderF ≃ F) (a : Online.Input)
local notation "guard₀" => StrictRank.check e Trial.Domain.node
local notation "μ" => uniformOfFintype Trial.Pool
attribute [local irreducible] StrictRank.check Trial.model renderPayment
theorem firstTrial (u : Rest) :
    9102557/10000000 ≤ yes ((generate e (renderPayment e a) u).bind observeRoot) := by
  apply (Packed.Eval.uniform e).1.le.trans
  unfold generate
  rw [retry,PMF.bind_bind,yes_bind]
  apply meanMono
  intro z
  dsimp only
  split
  next ok =>
    rw [ok]
    have success (b y) : observeRoot (renderPayment e a u [] z b y) = PMF.pure true := by
      simp only [observeRoot,decide_eq_true (firstSeen e a u z ok b y)]
    simp only [simulated,terminal,simTape]
    unfold dummy
    simp only [PMF.bind_bind,PMF.pure_bind,success,PMF.bind_const]
    simp [yes]
  · exact ENNReal.toReal_nonneg

theorem frequent {a : Online.Input} (w : Witness a) :
    91/100 ≤ chance (uniformOfFintype AllWords) (fun x => seen (report e (renderPayment e a) w x)) := by
  have cmp := masked e (renderPayment e a) w observeRoot
  have floor : Strict.loss < 1/10000000 := by rw [Strict.floorValue]; norm_num
  rw [PMF.bind_map,yes_bind,simulate,PMF.bind_bind,yes_bind] at cmp
  have lo := meanMono (uniformOfFintype Rest) (f := fun _ => (9102557:ℝ)/10000000)
    (g := fun u => yes ((generate e (renderPayment e a) u).bind observeRoot)) (firstTrial e a)
  rw [constantMean] at lo
  have eq (o : Outcome) : yes (observeRoot o) = if seen o then 1 else 0 := by
    by_cases h : seen o <;> simp [yes,observeRoot,h]
  simp only [Function.comp_apply,eq] at cmp
  unfold chance
  linarith only [lo,floor,(abs_le.mp cmp).1]

theorem typical {a : Online.Input} (w : Witness a) (S : Finset Bytes) (size : S.card ≤ 2^50) :
    9/10 ≤ chance (uniformOfFintype AllWords) (fun x =>
      seen (report e (renderPayment e a) w x) ∧ unique S x) := by
  have h := subdivide (uniformOfFintype AllWords)
    (bad := fun x => seen (report e (renderPayment e a) w x))
    (left := fun x => seen (report e (renderPayment e a) w x) ∧ unique S x)
    (fun _ p => or_iff_not_imp_right.mpr fun q => ⟨p,not_not.mp q⟩) le_rfl (sparse S size)
  linarith only [h,frequent e w]

#print axioms firstTrial
#print axioms frequent
#print axioms typical
end V2.ZK.Campaign.Seeded.Online.Wire
