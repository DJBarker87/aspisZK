import Couple.Running

noncomputable section
namespace V2Model.B3.Retry
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Sound.RO V2.ZK5.Campaign.Seeded V2.ZK5.Campaign.Seeded.Online
open Wire Joint Attempted V2.ZK3
open scoped Classical V2.Sound.Concrete NNReal
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {h n r k : ℕ}
local notation "OldClient" => V2.ZK3.Campaign.Seeded.Online.Wire.Client

theorem records (f : I → PublicPayment) (w : ∀ i, Online.Witness (statement (f i)))
    (H : Exchange.Bytes → Digest) (t : OldClient I V n r) (tr : Exchange.Trace) (qs : List I)
    (seeds : Fin n → Digest) :
    ∀ z ∈ (play f w H (Sample.logClient t tr qs) seeds).support,
      z.1.length = tr.length + r ∧ z.2.1.length = qs.length + n := by
  induction t generalizing tr qs with
  | done v =>
    simp only [Sample.logClient,play,PMF.support_map]
    rintro _ ⟨_,_,rfl⟩
    exact ⟨rfl,rfl⟩
  | ask b t ih =>
    simp only [Sample.logClient,play]
    intro z hz
    obtain ⟨a,c⟩ := ih (H b) ((b,H b)::tr) qs seeds z hz
    rw [List.length_cons] at a
    exact ⟨by omega,c⟩
  | pay i t ih =>
    simp only [Sample.logClient,play]
    intro z hz
    obtain ⟨a,c⟩ := ih _ tr (i::qs) (Fin.tail seeds) z hz
    rw [List.length_cons] at c
    exact ⟨a,by omega⟩

/-- Compatibility with the two radii in B3.Experiment. This intermediate
law is a convex combination of endpoints, used only after perKey. -/
theorem interpolate {p q : PMF V} {a d : ℝ} (ha : 0 ≤ a) (hd : a ≤ d)
    (close : Close p q d) : ∃ u, Close p u a ∧ Close u q (d-a) := by
  by_cases z : d = 0
  · have : a = 0 := by linarith
    rw [this,sub_zero]
    exact ⟨p,Close.same _,close⟩
  have pos : 0 < d := lt_of_le_of_ne (ha.trans hd) (Ne.symm z)
  let t : ℝ≥0 := ⟨a/d,div_nonneg ha pos.le⟩
  have le : t ≤ 1 := (div_le_one pos).mpr hd
  have e : (t : ℝ)*d = a := div_mul_cancel₀ _ z
  let u := (PMF.bernoulli t le).bind fun b => if b then q else p
  have law (f : V → PMF Bool) :
      yes (u.bind f) = (t:ℝ)*yes (q.bind f) + (1-(t:ℝ))*yes (p.bind f) := by
    unfold u
    rw [PMF.bind_bind,yes_bind]
    simp only [V2.ZK3.avg,Fintype.sum_bool,PMF.bernoulli_apply,Bool.cond_true,Bool.cond_false,
      ite_true,Bool.false_eq_true,ite_false,ENNReal.coe_toReal,NNReal.coe_sub le,NNReal.coe_one]
  refine ⟨u,fun f => ?_,fun f => ?_⟩
  · rw [law,show ∀ x y : ℝ, x - (t*y + (1-(t:ℝ))*x) = t*(x-y) by intros; ring,
      abs_mul,abs_of_nonneg (show 0 ≤ (t : ℝ) from t.property)]
    exact (mul_le_mul_of_nonneg_left (close f) t.property).trans e.le
  · have l : (t:ℝ) ≤ 1 := le
    rw [law,show ∀ x y : ℝ, t*y + (1-(t:ℝ))*x - y = (1-(t:ℝ))*(x-y) by intros; ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr l)]
    exact (mul_le_mul_of_nonneg_left (close f) (sub_nonneg.mpr l)).trans (by rw [sub_mul,one_mul,e])

variable (g : Game d1 I V h n r k) (m : Menu g V2.Sound.Geom.v2Geometry)
    (balanced : ∀ x i, normal (coeffWitness (m.rows x i)))

def experiment (balanced : ∀ x i, normal (coeffWitness (m.rows x i))) : Experiment g := by
  have step := fun x => interpolate (sampling_nn n) (sampling_le n r) (perKey g m x (balanced x))
  refine ⟨real g m,fun x => (step x).choose,Sample.simulatePublic,?_,
    fun x => (step x).choose_spec.1,fun x => (step x).choose_spec.2⟩
  intro x z hz
  obtain ⟨s,_,hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  simpa only [List.length_nil,zero_add] using records (Sample.family g x) (Sample.witness g m x)
    (V2.ZK5.Campaign.Deferred.oracle _ start s.1) (plan g x).client [] [] s.2 z hs

def withdrawal : Experiment Build.game :=
  experiment Build.game Build.menu (fun y _ => Build.wTraceCoeff_normal (y 0))

theorem allKeys (law : PMF (Keys 1)) (hsupp : ∀ x ∈ law.support, GoodKey x) :
    let actual := Live.jointCampaign law (real Build.game Build.menu)
    let ideal := Live.jointCampaign law (Sample.sim Build.game)
    D1Route.sentinelAbortMass law GoodKey = 0 ∧
    Close actual ideal (D 1 1) ∧
    Close (actual.map (history Build.game (openings Build.game (walletOfAir Build.game Build.menu))))
      (ideal.map (history Build.game (derived Build.game))) (D 1 1) ∧
    D 1 1 ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1/(2:ℝ)^130 :=
  B3.campaign Build.game (walletOfAir Build.game Build.menu) withdrawal law hsupp (by decide)

#print axioms records
#print axioms interpolate
#print axioms experiment
#print axioms allKeys
end V2Model.B3.Retry
