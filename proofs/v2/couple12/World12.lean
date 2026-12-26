import couple12.SimOracle12

/-!
# COUPLE12: simulator world of the balanced simulator

`V2Model.Live.missingMass12` is `V2Model.Live.missingMass` for `simWorldLaw12`.  The proof of the
original uses the tape law only through the bound for each fixed simulator-step tape `ω`
(`yes_bind_le (simTapeLaw ..) _ _ pos fun ω _ => ..`), so the same proof applies verbatim to
`simTapeLaw12`.  Every other `V2Model.Live` statement used downstream (`sim`, `seen`, `missing`,
`batchOK`, `allBatches`, `algorithm`, `allSlots`) is quantified over arbitrary tapes `sw` and does
not mention the core law.
-/
noncomputable section
namespace V2Model.Live
open V2.Campaign (View mass splitMass Offer oracleCost separated clean_separated)
open V2.Campaign.Pin3 (accepts recovered covered recoverBatch missing_le)
open V2.SimSound3 V2.Cost2 V2.Sound.Geom V2.Sound.GeomDec
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero N := ⟨by decide⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

variable {I V : Type} {n Q : ℕ} (family : I → PublicPayment)
  (client : Client I V n Q)
local notation "e₀" => v2EquivF_comp
local notation "T" => Q + 1124 * n

theorem missingMass12 :
    mass (simWorldLaw12 e₀ n Q) (missing family client) ≤ oracleCost T := by
  unfold V2.Campaign.mass simWorldLaw12
  rw [PMF.map_bind]
  have pos : 0 ≤ oracleCost T := by
    have hf : (0 : ℚ) ≤ factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
    have hr : (0 : ℚ) ≤ readLimit := by unfold readLimit unit133; positivity
    have hj : (0 : ℚ) ≤ J T := by unfold J; positivity
    unfold oracleCost
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (mul_nonneg hf hr)))
      (Rat.cast_nonneg.mpr hj)
  refine yes_bind_le (simTapeLaw12 e₀ n) _ _ pos fun ω _ => ?_
  rw [PMF.map_comp]
  change mass (uniformOfFintype (Words T)) (fun w =>
    ¬ covered (simUser e₀ family client ω) T (byteRun (simUser e₀ family client ω) T [] w)) ≤ _
  unfold V2.Campaign.mass
  rw [show V2.ZK.yes = V2.ZK3.yes by rfl, yes_map_bool_eq_chance, ← prob_eq_chance]
  unfold oracleCost
  exact_mod_cast missing_le (simUser e₀ family client ω) T

#print axioms missingMass12
end V2Model.Live
