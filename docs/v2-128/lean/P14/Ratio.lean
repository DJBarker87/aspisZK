import P14.History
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
namespace Joint
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


def indicator {A : Type} (E : A → Prop) (x : A) : PMF Bool := PMF.pure (decide (E x))
def selectTest {A : Type} (E : A → Prop) (T : A → PMF Bool) (x : A) :=
  if E x then T x else PMF.pure false

theorem conditioned {A : Type} (p q : PMF A) (E : A → Prop) (T : A → PMF Bool)
    (z : PMF Bool) (ε : ℝ) (bound : Close p q ε)
    (prod : yes (q.bind (selectTest E T)) = yes (q.bind (indicator E)) * yes z)
    (pos : 0 < yes (p.bind (indicator E))) :
    |yes (p.bind (selectTest E T)) / yes (p.bind (indicator E)) - yes z| ≤
      2 * ε / yes (p.bind (indicator E)) := by
  have u : yes z ≤ 1 := by simpa [yes] using ENNReal.toReal_mono ENNReal.one_ne_top (z.coe_le_one true)
  have v : 0 ≤ yes z := ENNReal.toReal_nonneg
  have d := bound (selectTest E T)
  rw [prod] at d
  have b := mul_le_mul_of_nonneg_right (bound (indicator E)) v
  have nn := (abs_nonneg _).trans (bound (indicator E))
  have a := b.trans (mul_le_of_le_one_right nn u)
  rw [← abs_of_nonneg v,← abs_mul,sub_mul] at a
  rw [div_sub' pos.ne',abs_div,abs_of_pos pos]
  refine div_le_div_of_nonneg_right ?_ pos.le
  rw [abs_sub_comm] at a
  exact (abs_sub_le _ _ _).trans ((add_le_add d a).trans_eq (two_mul ε).symm)

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
