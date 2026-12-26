import Attempts8
import Events8
import Guard8
noncomputable section
namespace V2.ComposeCoupled.R3.Lift
open Coupling Coupling.R3 Cost2 Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open Aeneas.Std AspisV2Prover f5w24_prover ProverRefine4
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 400000

theorem margin : radius + 3/(2:ℝ)^130 < 1/(2:ℝ)^128 := by
  have upper : radius ≤ 620901/10^45 + 1/(2:ℝ)^211 :=
    add_le_add_left ZK3.Pin3.campaign.2.1.le _
  exact lt_of_le_of_lt (add_le_add_left upper _) (by norm_num)

variable {K I V E Q : Type} [Fintype K] (keys : PMF K)
  (D : Sound.IOP.Geometry Sound.M Sound.F Sound.G)
  (family : K → I → PublicPayment)
  (v : ∀ x j, Builder.Valid (family x j) D)
  (other : Retry5.Output → Wire.Result)
  (user : K → Client I V Npriv Qpriv)
  (body : K → Body I) (exec : Out I V → List E) (queries : E → List Q) (invoke : Q → Settlement.Call)

local notation "P" => (inputs D family v)
local notation "hP" => (valid D family v)
local notation "A" => (canonical family)
def epsilon (lo hi : SharedLoPoints) (U : K → Finset Bytes) :=
  avg keys (errorMass D family v lo hi other user U)

local notation "w" => (witnesses D A P hP)
local notation "e₀" => v2EquivF_comp
def scheduleLaw (x : K) (j : I) (H : MultiRho3.Hash) (c : Coins) (l : Log) :=
  ∀ b, l b = (Online.next e₀ (Online.request (w x j)) c l b).map (fun k => (k,H k))

attribute [local irreducible] Online.next MultiRho3.logOf Wire.Joint.realArith
omit [Fintype K] in
theorem determined (x : K) (j : I) (H : MultiRho3.Hash) (c : Coins) :
    ∃! l, scheduleLaw D family v x j H c l := by
  let a := statement (A x j)
  let t := Attempted.coeffWitness (w x j).2.1.1
  let act := Helper3.rustActOf a.statement t
  have ok := Helper3.validPayment_of_valid_rustSkipOnPole a D (w x j).2.1
  exact ⟨MultiRho3.logOf e₀ H (Cert.req a t act) c,Schedule8.complete a t act c ok H,fun l eq => Schedule8.unique a t act c l ok H eq⟩

-- The projected law is independent of the lists supplied for internal logging.
-- Equality of the full internal histories would be a separate claim.
omit [Fintype K] in
theorem projectAll (lo hi : SharedLoPoints) (U : K → Finset Bytes) :
    ((loggedLaw keys A P lo hi other user (withPrefix family body)
      exec queries invoke U).map fun y => reveal exec (y.1,y.2.1.out)) =
    (issued keys A P lo hi other user U).map (reveal exec) := by
  rw [← marginal keys A P lo hi other user (withPrefix family body) exec queries invoke U,PMF.map_comp]
  rfl

theorem composed (rev : U32ReverseBitsExactSpec) (err : ResultIsErrSpec)
    (extra : K → Finset Bytes) :
    ∃ lo hi U, SharedLoPoints.new 1024#usize = .ok (.Ok lo) ∧
      SharedLoPoints.new 256#usize = .ok (.Ok hi) ∧
      (∀ x, extra x ⊆ U x ∧ Covers (U x) ∧ domainAt D A P hP user x ⊆ U x) ∧
      (∀ x j, ∃ out, (P x j).pub.encode_public_bytes = .ok (.Ok out) ∧
        ProverRefine2.bytes (alloc.vec.Vec.deref out).val =
          List.ofFn (statement (A x j)).bytes.bytes ∧ out.val.length = 2037) ∧
      (∀ x j H c, ∃! l, scheduleLaw D family v x j H c l) ∧
      Close (issued keys A P lo hi other user U) (simulated keys A user)
        (radius + epsilon keys D family v other user lo hi U) ∧
      (∀ x, chance (coins (U x) Npriv) (marked D family v lo hi other user U x) ≤ radius) ∧
      (radius * 2^130)^25 * 64 < 1 ∧
      radius + 3/(2:ℝ)^130 < 1/(2:ℝ)^128 := by
  obtain ⟨lo,hl,_⟩ := shared_lo_points_exact rev 1024#usize (by decide)
  obtain ⟨hi,hh,_⟩ := shared_lo_points_exact rev 256#usize (by decide)
  choose U h inc using fun x => Coupling.R3.available
    (domainAt D A P hP user x ∪ extra x)
  have dom (x) := Finset.subset_union_left.trans (h x)
  have distance := comparison keys D A P hP lo hi other user U hl hh inc dom
  rw [exactGap D family v lo hi other user U err] at distance
  exact ⟨lo,hi,U,hl,hh,fun x => ⟨Finset.subset_union_right.trans (h x),inc x,dom x⟩,
    fun x j => Builder.encoding (family x j),determined D family v,distance,
    fun x => (jointFailure D A P hP lo hi other user U inc dom x).2,bits,margin⟩

#print axioms determined
#print axioms projectAll
#print axioms margin
#print axioms composed
end V2.ComposeCoupled.R3.Lift
