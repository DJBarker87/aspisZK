import Live7
import Context7
import RankOrder
import Branch7
import Settlement7
import Priv3.Pin3.Campaign

-- Privacy projection of coupling/ComposeCoupled.lean for the sequential R3 ledger.
noncomputable section
namespace V2.ComposeCoupled.R3
open Coupling Coupling.R3 Cost2 Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open AspisV2Prover f5w24_prover
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000

abbrev Npriv : ℕ := 2^20
abbrev Qpriv : ℕ := 2^96
def privacyLimit := ZK3.Pin3.privacyBoundOfFree 8246 Npriv Qpriv Npriv Npriv
def radius := privacyLimit + 1 / (2:ℝ)^211

theorem bits : (radius * 2^130)^25 * 64 < 1 := by
  have upper : radius ≤ 620901/10^45 + 1/(2:ℝ)^211 :=
    add_le_add_left ZK3.Pin3.campaign.2.1.le _
  have hi : radius * 2^130 ≤ 846/1000 :=
    le_trans (mul_le_mul_of_nonneg_right upper (by positivity)) (by norm_num)
  have pos : 0 ≤ privacyLimit := le_trans (by norm_num) ZK3.Pin3.campaign.1.le
  have lo : 0 ≤ radius := add_nonneg pos (by positivity)
  have step := pow_le_pow_left₀ (mul_nonneg lo (by positivity)) hi 25
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right step (by norm_num)) (by norm_num)

private theorem account : privacyLimit + birthday (reserved []).card (8*Npriv) ≤ radius := by
  have empty : (reserved []).card = 0 := by simp [Coupling.R3.reserved]
  rw [empty]
  exact add_le_add_right ((unionBound 0 _).trans emptyCampaign.le) _

abbrev Out (I V : Type) := Trace × List I × V
variable {K I V E Q : Type} [Fintype K] (keys : PMF K)
  (D : Sound.IOP.Geometry Sound.M Sound.F Sound.G)
  (family : K → I → PublicPayment) (input : K → I → InputPair)
  (valid : ∀ x j, Coupling.R3.Witness.admissible D (family x j) (input x j))
  (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
  (user : K → Client I V Npriv Qpriv)
  (body : K → Body I) (exec : Out I V → List E) (queries : E → List Q) (invoke : Q → Settlement.Call)

local notation "π₀" => FieldOrder.layout
local notation "e₀" => v2EquivF_comp
def clientAt (x : K) := SimSound3.record (user x) [] []
def witnesses (x : K) (j : I) := Coupling.R3.Witness.construct D e₀ _ _ (valid x j)
local notation "w" => witnesses D family input valid
def domainAt (x : K) := universeFor π₀ e₀ (family x) (w x) (clientAt user x)
variable (S : K → Finset Bytes)
def issued := keys.bind fun x =>
  ((coins (S x) Npriv).bind
    (runWallet (family x) (input x) lo hi other (clientAt user x) [] (S x))).map fun out => (x,out)
def simulated := keys.bind fun x =>
  (Wire.interact e₀ (family x) (clientAt user x) start).map fun out => (x,out)
def reveal (p : K × Out I V) := (p,exec p.2)

def loggedLaw := keys.bind fun x =>
  (coins (S x) Npriv).bind fun u =>
    (settled (family x) (input x) lo hi other (body x) (Deferred.oracle (S x) start u.1)
      (user x) u.2 [] exec queries invoke).map fun y => (x,y)

omit [Fintype K] in
theorem marginal :
    (loggedLaw keys family input lo hi other user body exec queries invoke S).map
      (fun y => (y.1,y.2.1.out)) = issued keys family input lo hi other user S := by
  unfold loggedLaw issued
  rw [PMF.map_bind]
  apply congrArg (PMF.bind keys)
  funext x
  rw [PMF.map_bind,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext u
  unfold runWallet clientAt
  rw [← Coupling.R3.marginal _ _ _ _ _ (body x) _ _ _ _ exec queries invoke,
    PMF.map_comp,PMF.map_comp]
  rfl

def gap (x : K) := chance (coins (S x) Npriv)
  (residual π₀ e₀ (family x) (w x) (input x) lo hi other (clientAt user x) [] (S x))

variable (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
  (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
  (cover : ∀ x, Covers (S x))
  (sub : ∀ x, domainAt D family input valid user x ⊆ S x)

private theorem meanPlus (d : ℝ) (f : K → ℝ) :
    avg keys (fun x => d + f x) = d + avg keys f := by
  have h := constantMean keys d
  unfold avg at *
  simp only [mul_add,Finset.sum_add_distrib,h]

include hl hh cover sub in
theorem comparison :
    Close (issued keys family input lo hi other user S) (simulated keys family user)
      (radius + avg keys (gap D family input valid lo hi other user S)) := by
  rw [← meanPlus]
  apply mixture
  intro x
  have point := separate π₀ e₀ (family x) (w x) (input x) lo hi other (clientAt user x) hl hh [] (S x)
    (by simp) (cover x) (sub x) Qpriv Npriv Npriv (by omega)
    (Coupling.R3.Witness.masked D e₀ (family x) (input x) (valid x))
  exact SimSound3.Close.map (point.mono (add_le_add_left account _)) (fun y => (x,y))

local notation "experiment" => loggedLaw keys family input lo hi other user body exec queries invoke S
set_option quotPrecheck false in
local notation "projection" => PMF.map (fun y => reveal exec (y.1,y.2.1.out)) (experiment)
local notation "ideal" => PMF.map (reveal exec) (simulated keys family user)

include hl hh cover sub in
theorem loggedPrivacy :
    (∀ y : K × Recorded I V × Ledger, y.2.1.out.1.Sublist y.2.1.full) ∧
    Close projection ideal (radius + avg keys (gap D family input valid lo hi other user S)) ∧
    (radius * 2^130)^25 * 64 < 1 := by
  have h := comparison keys D family input valid lo hi other user S hl hh cover sub
  rw [← marginal keys family input lo hi other user body exec queries invoke S] at h
  have step := SimSound3.Close.map h (reveal exec)
  rw [PMF.map_comp] at step
  exact ⟨fun y => y.2.1.asks,step,bits⟩

include hl hh cover sub in
theorem underLocal (live : ∀ x, Local π₀ e₀ (family x) (w x) (input x) lo hi) :
    Close projection ideal radius := by
  have h := (loggedPrivacy keys D family input valid lo hi other user body exec queries invoke S
    hl hh cover sub).2.1
  have zero (x) : gap D family input valid lo hi other user S x = 0 :=
    zeroResidual _ _ _ _ _ _ _ _ _ _ _ (live x)
  rw [funext zero,constantMean,add_zero] at h
  exact h

omit [Fintype K] in
include cover sub in
theorem jointFailure (x : K) :
    let m := markedRun π₀ e₀ (family x) (w x) (input x) lo hi other (clientAt user x) [] (S x)
    let bad := failure π₀ e₀ (family x) (w x) (input x) lo hi other (clientAt user x) [] (S x)
    Close ((coins (S x) Npriv).bind m)
      ((Wire.interact e₀ (family x) (clientAt user x) start).map some) radius ∧
    chance (coins (S x) Npriv) bad ≤ radius := by
  have mask := Coupling.R3.Witness.masked D e₀ (family x) (input x) (valid x)
  exact ⟨(monitoredDistance π₀ e₀ (family x) (w x) (input x) lo hi other (clientAt user x)
      [] (S x) (cover x) (sub x) Qpriv Npriv Npriv (by omega) mask).mono account,
    (failureMass π₀ e₀ (family x) (w x) (input x) lo hi other (clientAt user x)
      [] (S x) (cover x) (sub x) Qpriv Npriv Npriv (by omega) mask).trans account⟩

-- Use the translated fingerprints and first five body calls. Include any
-- further finite set of external keys in the shared table.
def canonical (x : K) (j : I) := Context7.pinned (family x j)
def withPrefix (x : K) : Body I := fun H j s i =>
  Context7.initial (family x j) H s i ++ body x H j s i

include hl hh in
theorem instantiated (extra : K → Finset Bytes) :
    ∃ U : K → Finset Bytes, (∀ x, extra x ⊆ U x ∧ Covers (U x) ∧
      domainAt D (canonical family) input valid user x ⊆ U x) ∧
    Close ((loggedLaw keys (canonical family) input lo hi other user
        (withPrefix family body) exec queries invoke U).map fun y => reveal exec (y.1,y.2.1.out))
      ((simulated keys (canonical family) user).map (reveal exec))
      (radius + avg keys (gap D (canonical family) input valid lo hi other user U)) ∧
    (∀ x, chance (coins (U x) Npriv)
      (failure π₀ e₀ (canonical family x) (witnesses D (canonical family) input valid x)
        (input x) lo hi other (clientAt user x) [] (U x)) ≤ radius) ∧
    (radius * 2^130)^25 * 64 < 1 := by
  choose U h inc using fun x => Coupling.R3.available
    (domainAt D (canonical family) input valid user x ∪ extra x)
  have dom (x) := Finset.subset_union_left.trans (h x)
  obtain ⟨_,d,num⟩ := loggedPrivacy keys D (canonical family) input valid lo hi other user
    (withPrefix family body) exec queries invoke U hl hh inc dom
  exact ⟨U,fun x => ⟨Finset.subset_union_right.trans (h x),inc x,dom x⟩,d,
    fun x => (jointFailure D (canonical family) input valid lo hi other user U inc dom x).2,num⟩

#print axioms jointFailure
#print axioms instantiated
#print axioms bits
#print axioms marginal
#print axioms comparison
#print axioms loggedPrivacy
#print axioms underLocal
end V2.ComposeCoupled.R3
