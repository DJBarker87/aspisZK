import Mass9
import Interleave9
import Wallet9

noncomputable section
namespace V2.ComposeCoupled.R3.Nine
open Coupling Coupling.R3 Cost2 Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open Aeneas.Std AspisV2Prover f5w24_prover ProverRefine4
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 460000

theorem margin : radius + 3/(2:ℝ)^130 < 1/(2:ℝ)^128 := by
  have upper : radius ≤ 620901/10^45 + 1/(2:ℝ)^211 :=
    add_le_add_left ZK3.Pin3.campaign.2.1.le _
  exact lt_of_le_of_lt (add_le_add_left upper _) (by norm_num)

variable {K I V S : Type} [Fintype K] (keys : PMF K)
  (D : Sound.IOP.Geometry Sound.M Sound.F Sound.G)
  (family : K → I → PublicPayment)
  (v : ∀ x j, Builder.Valid (family x j) D)
  (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
  (user : K → Client I V Npriv Qpriv) (body : K → Body I)
  (plan : K → Atomic.Plan I S) (init : K → S) (U : K → Finset Bytes)
local notation "P" => (inputs D family v)
local notation "hP" => (valid D family v)
local notation "A" => (canonical family)

-- Keep the key and the public client view. Neither the internal query history
-- nor the pool state is disclosed by this projection.
def view (pair : K → I → InputPair) := keys.bind fun x =>
  (coins (U x) Npriv).bind fun r =>
    (Atomic.interleaved (Deferred.oracle (U x) start r.1) (plan x) (A x) (pair x)
      lo hi other (withPrefix family body x) (user x) r.2 [] (init x) [] [] [] .slnil).map
      fun y => (x,y.1.out)

def projected := view keys family lo hi other user body plan init U P

omit [Fintype K] in
theorem marginal :
    projected keys D family v lo hi other user body plan init U =
      issued keys A P lo hi other user U := by
  unfold projected view issued
  apply congrArg (PMF.bind keys)
  funext x
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext r
  unfold runWallet clientAt
  rw [← Atomic.erase _ (plan x) (A x) _ _ _ _ (withPrefix family body x) _ _ _ (init x)
    _ _ [] .slnil,PMF.map_comp]
  rfl

theorem composed (rev : U32ReverseBitsExactSpec) (extra : K → Finset Bytes) :
    ∃ lo hi U, SharedLoPoints.new 1024#usize = .ok (.Ok lo) ∧
      SharedLoPoints.new 256#usize = .ok (.Ok hi) ∧
      (∀ x, extra x ⊆ U x ∧ Covers (U x) ∧ domainAt D A P hP user x ⊆ U x) ∧
      (∀ x, chance (coins (U x) Npriv) (marked D family v lo hi other user U x) ≤ radius) ∧
      Close (projected keys D family v lo hi other user body plan init U)
        (simulated keys A user) (radius + epsilon keys D family v lo hi other user U) ∧
      (radius * 2^130)^25 * 64 < 1 ∧ radius + 3/(2:ℝ)^130 < 1/(2:ℝ)^128 := by
  obtain ⟨low,hl,_⟩ := shared_lo_points_exact rev 1024#usize (by decide)
  obtain ⟨high,hh,_⟩ := shared_lo_points_exact rev 256#usize (by decide)
  choose table h inc using fun x => Coupling.R3.available (domainAt D A P hP user x ∪ extra x)
  have dom (x) := Finset.subset_union_left.trans (h x)
  have cmp := comparison keys D A P hP low high other user table hl hh inc dom
  rw [exactMass keys D family v low high other user table,
    ← marginal keys D family v low high other user body plan init table] at cmp
  exact ⟨low,high,table,hl,hh,fun x => ⟨Finset.subset_union_right.trans (h x),inc x,dom x⟩,
    fun x => (jointFailure D A P hP low high other user table inc dom x).2,cmp,bits,margin⟩

-- At the wallet boundary the arrays can be supplied in their Rust order.
-- A successful builder still owes the public fields and validity obligations.
variable (pair : K → I → InputPair)
  (pub : ∀ x j, (pair x j).pub = Builder.pub (family x j))
  (ok : ∀ x j, Coupling.R3.Witness.admissible D (family x j) (pair x j))

def fromPair (x : K) (j : I) : Builder.Valid (family x j) D :=
  ⟨Coupling.R3.Witness.logical (Coupling.R3.Witness.raw (pair x j).trace),(ok x j).2⟩

include pub in
omit [Fintype K] in
theorem recoverPair : inputs D family (fromPair D family pair ok) = pair := by
  funext x j
  have eq := Coupling.R3.Witness.reconstruct (family x j) D (pair x j).trace (ok x j).1 (ok x j).2
  rw [← pub x j] at eq
  exact eq

include pub in
theorem supplied (rev : U32ReverseBitsExactSpec) (extra : K → Finset Bytes) :
    ∃ lo hi U, SharedLoPoints.new 1024#usize = .ok (.Ok lo) ∧
      SharedLoPoints.new 256#usize = .ok (.Ok hi) ∧
      (∀ x, extra x ⊆ U x ∧ Covers (U x)) ∧
      Close (view keys family lo hi other user body plan init U pair)
        (simulated keys A user)
        (radius + epsilon keys D family (fromPair D family pair ok) lo hi other user U) := by
  obtain ⟨low,high,table,hl,hh,cov,_,cmp,_⟩ :=
    composed keys D family (fromPair D family pair ok) other user body plan init rev extra
  unfold projected at cmp
  rw [recoverPair D family pair pub ok] at cmp
  exact ⟨low,high,table,hl,hh,fun x => ⟨(cov x).1,(cov x).2.1⟩,cmp⟩

#print axioms recoverPair
#print axioms supplied
#print axioms margin
#print axioms marginal
#print axioms composed
end V2.ComposeCoupled.R3.Nine
