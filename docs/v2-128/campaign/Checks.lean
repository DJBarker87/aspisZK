import Campaign
import Priv.V2GeomLink

noncomputable section
namespace V2.Campaign.Checks

open V2.Campaign V2.Cost2 V2.Cost2.Security V2.Sound.Geom V2.ZK.GeomLink
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ZK.P15 V2.SimSound V2.SimSound.NonVacuity
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

attribute [local irreducible] wTraceLog realArith

def data : HonestData wFamily :=
  fun _ =>
    ⟨v2Geometry,
     ⟨wTraceLog, by rw [show (statement (wFamily ())).statement = wStmt from wPublic_stmt_eq]
                    exact wTraceLog_valid_v2⟩,
     fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩,
     realArith v2EquivF_comp (statement wPublic) (Attempted.coeffWitness wTraceLog) (wActOf ())⟩

theorem honest : RealWitnesses v2EquivF_comp wFamily data wActOf := by
  intro i
  cases i
  refine ⟨⟨wTraceCoeff_normal, rfl⟩, ?_⟩
  exact validPayment_of_valid (statement wPublic) v2Geometry
    ⟨wTraceLog, by rw [wPublic_stmt_eq]; exact wTraceLog_valid_v2⟩

theorem redirectWithWitness :
    Payment.validPublic wRedirectDest ∧
    publicBytes wRedirectDest wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    Valid (Payment.relation wRedirectDest.toStatement v2Geometry) wTraceLog := by
  obtain ⟨⟨p,d,f,fp,wd⟩,tr,ct,ct'⟩ := wData_validPublic
  have nz : wAddrTwo ≠ 0 := by
    intro h
    exact absurd (congrArg Fin.val (congrFun h 0)) (by decide)
  exact ⟨⟨⟨p,d,f,fp,fun hf => ⟨(wd hf).1,(wd hf).2.1,nz⟩⟩,tr,ct,ct'⟩,
    wRedirect_publicBytes_ne.1,wTraceLog_valid_v2⟩

/-- Observe the first payment before querying the new initial absorption.
    Repeat the query after a second payment, then use a dependent suffix. -/
def adaptive (r : ℕ) (more : Exchange.Bytes → Client Unit Bool (2^20-2) r) : Client Unit Bool (2^20) (r+4) :=
  .ask [0xaa] fun d =>
    .pay () fun result =>
      let root := match result with
        | .proof _ bs => Strict.Sequential.slice bs 16 32
        | _ => octets d
      let key := Exchange.header ++ publicBytes wRedirectDest wPublic.envelope ++ root
      .ask key fun y => .pay () fun _ => .ask key fun _ => .ask (octets y ++ [1]) fun z => more (octets z)

def redirects (_ : Unit) (a : Offer) :=
  a.pay.nullifier = wData.nullifier ∧ a.pay.destination ≠ wData.destination

-- Only the reference games with no recorded violation are instantiated here.
-- Extracted redirects remain in the conclusion.
theorem noViolation (n Q t h : ℕ) :
    mass (simWorldLaw v2EquivF_comp n Q) (fun _ => False) ≤ (poseidonBound t h : ℝ) := by
  have zero : ∀ {A : Type} (μ : PMF A), mass μ (fun _ => False) = 0 := by
    intro A μ
    simp [mass, yes, PMF.map_apply]
  rw [zero]
  exact Rat.cast_nonneg.mpr (poseidonBound_nonneg t h)

set_option exponentiation.threshold 512 in
theorem numeric :
    V2.Campaign.budget (2^20) (2^96) (2^20) (3840*2^96) (2^20) < dy 37 := by
  have h₁ : overhead (2^20) (2^96) < (6591 / 10000 : ℝ) * dy 37 := by
    apply lt_of_le_of_lt _ p0_simSoundBound_lt.1
    refine le_trans ?_ (simSoundBound_mono le_rfl (by unfold p0R; omega : 2^96 ≤ p0R)
      le_rfl (Nat.zero_le _) le_rfl)
    unfold overhead oracleCost simSoundBound
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  let t := work (2^20) (2^96) (2^20) (3840*2^96)
  have h₂ : poseidonBound t (2^20) < (1 : ℚ) / 2^88 := by
    refine lt_of_le_of_lt (poseidonBound_le_simple t _ ?_) ?_ <;> norm_num [t, work]
  have h₃ : (poseidonBound t (2^20) : ℝ) < dy 88 := by
    unfold dy
    simpa only [Rat.cast_inv, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div] using (Rat.cast_lt (K := ℝ)).mpr h₂
  apply lt_trans (add_lt_add h₁ h₃)
  norm_num [dy]

theorem joint (more : Exchange.Bytes → Client Unit Bool (2^20-2) (2^96-4))
    (submit : View Unit → Fin (2^20) → Offer) :
    let t : Client Unit Bool (2^20) (2^96) := adaptive (2^96-4) more
    charged (2^96) (2^96 - 1369 * 2^20) (fun _ : Fin (2^20) => 1369) ∧
    (mass (realView wFamily t data) (fun v => ¬ explained wFamily t submit data v) < dy 37) ∧
    mass (realView wFamily t data) (lossEvent wFamily t submit redirects data) ≤
      min 1 (V2.Campaign.budget (2^20) (2^96) (2^20) (3840*2^96) (2^20) +
        remainder wFamily t submit redirects (fun _ => False)) := by
  intro t
  refine ⟨charge_prefixes _ (fun _ => le_rfl) (by decide), ?_⟩
  have hs := V2.Campaign.sound wFamily t submit redirects data wActOf honest (fun _ => rfl)
    (3840*2^96) (2^20) (fun _ => False) (noViolation _ _ _ _)
  refine ⟨lt_of_le_of_lt (hs.2.1.trans (min_le_right _ _)) ?_, hs.1⟩
  apply lt_of_le_of_lt _ numeric
  exact le_add_of_nonneg_right (Rat.cast_nonneg.mpr (poseidonBound_nonneg _ _))

#print axioms joint
#print axioms redirectWithWitness
#print axioms numeric
end V2.Campaign.Checks
