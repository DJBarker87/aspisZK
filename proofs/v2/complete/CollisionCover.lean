import HonestInj
import SeedBound

/-!
# Key coverage of the collision-flag call tree (`CollisionCover`)

`freshTable` contains the scope of the call tree of the marked fresh client; the collision-flag tree
`flagCalls (honestReq pay valid)` has the same payment requests, so its scope lies in `freshTable`.
-/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy
open V2.ZK3.Campaign V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Coupling V2.Coupling.Twelve V2.Coupling.Fourteen V2.Coupling.Fourteen.Adaptive
open V2.Coupling.Fifteen V2.Coupling.R3 V2.MultiRho3
open V2.Sound.Geom V2.Sound.GeomDec V2.Refine V2.Refine.OnlineProof
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "D₀" => v2Geometry

theorem rest_skel {fam : Unit → Wire.PublicPayment}
    (w : ∀ i, Online.Witness (Wire.statement (fam i))) (c : Online.Request) (hc : c = request (w ()))
    (b : Bool) :
    ∀ (m : ℕ) (r : Wire.Result) (ok : Prop),
      Skel (restCalls c b m)
        (instantiate (Wire.statement ∘ fam) w (client (Fourteen.Adaptive.mark (ignoreRest m r) ok)))
  | 0, r, ok => by exact Skel.done
  | m + 1, r, ok => by
    subst hc
    exact Skel.pay (fun y => rest_skel w _ rfl b m r _)

theorem flag_scope_sub (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀)) :
    scope (compileWith R3.FieldOrder.layout e₀ (flagCalls (honestReq pay valid))) ⊆
      freshTable D₀ pay valid := by
  let payK : Unit → Unit → Wire.PublicPayment := fun _ _ => pay
  let validK : ∀ (_ : Unit) (_ : Unit),
      ValidTrace (Payment.Pin3.relation (Wire.statement (payK () ())).statement D₀) :=
    fun _ _ => valid
  let W := Twelve.payment e₀ D₀ payK validK ()
  have hsk : Skel (flagCalls (honestReq pay valid))
      (MultiRho3.calls (payK ()) W (Fourteen.Adaptive.mark (freshFirstClient) True)) := by
    unfold MultiRho3.calls freshFirstClient flagCalls
    exact Skel.pay (fun y => rest_skel W _ rfl _ _ _ _)
  have h1 := scope_compileWith_skel R3.FieldOrder.layout e₀ hsk
  have h2 : scope (compileWith R3.FieldOrder.layout e₀
      (MultiRho3.calls (payK ()) W (Fourteen.Adaptive.mark (freshFirstClient) True))) ⊆
      universeFor R3.FieldOrder.layout e₀ (payK ()) W (Fourteen.Adaptive.mark freshFirstClient True) :=
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have h3 := (R3.available (universeFor R3.FieldOrder.layout e₀ (payK ()) W
      (Fourteen.Adaptive.mark freshFirstClient True) ∪ (∅ : Finset Bytes))).choose_spec.1
  exact h1.trans (h2.trans (Finset.subset_union_left.trans h3))

/-- The collision loss of one honest attempt path, in closed form: `2^-179` bounds the sum of the
seed-reordering cost over `nMax = 2^20` payments and the birthday term for the `8 * widthAttempt` events of one
payment (about 2^-203). -/
theorem collision_numeric :
    seedCost nMax 0 0 0 + (((8 * widthAttempt : ℕ) : ℝ) * (((8 * widthAttempt : ℕ) : ℝ) - 1) / 2) / (radix : ℝ)
      ≤ 1 / (2 : ℝ) ^ 179 := by
  unfold MultiRho3.seedCost
  norm_num [Secret.cost, V2.ZK.Hybrid.internal, Seeded.Strict.limit, radix, nMax, widthAttempt, widthTree, V2.Sound.N, Hybrid.internal]

#print axioms flag_scope_sub
#print axioms collision_numeric
#print axioms path_collision_bound
#print axioms honest_inj_of_release
#print axioms fill_birthday

end V2.Complete
