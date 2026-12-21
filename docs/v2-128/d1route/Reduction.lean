import d1route.Transfer
import d1route.Owner

noncomputable section
namespace V2Model.D1Route
open Redirect3
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Sound.IOP V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.BoundedCollision V2Model.FG
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open V2.MultiRho3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy
open Joint Attempted
open V2.Helper3 V2.Sound.RO V2.ZK3.Campaign.Seeded
open V2.Cost V2.Cost.CostM V2.Cost3
open V2.Funds.UtxoConservation24
open Pin (Pool Slot serialOf)
variable {I V : Type} {h n r k Q : ℕ} (g : Game d1 I V h n r k)
variable (W : Wallet g) (p : Pool g) (reg : Registry g W p)
  (law : PMF (Keys h)) {u m : ℕ} {curve : ℕ → ℚ}

local notation "μ" => Live.simTapeJoint law n r
local notation "R" => recovery g W
local notation "H" => history g W p reg
local notation "E" => spends g W

def active (_g : Game d1 I V h n r k) (_W : Wallet _g) {A : Type} (f : Sample h n r → Option A) (z : Sample h n r) := f z

def candidates (g : Game d1 I V h n r k) (W : Wallet g) (z : Sample h n r) : Answers k := answers g (recovery g W) z

/-- Under Option B3 (V2-PIN-5), `good g W z.1 = True`, so the three collision
searches run unconditionally on every sample. -/
structure Checks (Q u : ℕ) (curve : ℕ → ℚ) where
  salt : Runs (Sample h n r) (Tag × Tag) k
  null : Runs (Sample h n r) NullifierPair k
  binding : Runs (Sample h n r) (Opening × Opening) k
  salts : CR salt (SaltFamilyCR_24 d1) 6 (inRange saltCRBound)
  serials : CR null NullifierHashCR_24 4 (inRange crBound)
  secure : CR binding Opening.collide 6 (inRange curve)
  saltCalls : Costed salt μ (active g W (reduceSalt ∘ (history g W p reg).ledger)) Q u
  nullCalls : Costed null μ (active g W (collision ∘ inputs g R)) Q u
  bindingCalls : Costed binding μ (active g W (findOpening g R H E)) Q u
  range : Q+u+6 < 2^128

def guardedGames (z : Sample h n r) := games g R H z
def guardedFull (z : Sample h n r) := extended g R H E z

private theorem found {A : Type} {f : Sample h n r → Option A} {test : A → Prop}
    {z : Sample h n r} (e : success f test z) :
    success (active g W f) test z := e

theorem costs (w : D1Route.Checks g W p reg law Q u curve)
    (B : ℝ) (keys : mass μ (fun z => guessed z.1 (candidates g W z)) ≤ B) :
    mass μ (guardedGames g W p reg) ≤
      B + ((crBound (Q+u+4) : ℝ) + (saltCRBound (Q+u+6) : ℝ)) := by
  let key := fun z : Sample h n r => guessed z.1 (candidates g W z)
  let nfBad := success (active g W (collision ∘ inputs g R)) NullifierHashCR_24
  let saltBad := success (active g W (reduceSalt ∘ (history g W p reg).ledger)) (SaltFamilyCR_24 d1)
  have sub : ∀ z, guardedGames g W p reg z → key z ∨ (nfBad z ∨ saltBad z) := by
    rintro z (b|b|b)
    · exact .inl b
    · exact .inr (.inl (found g W b))
    · exact .inr (.inr (found g W b))
  have extra := add_le_add (budget w.serials w.nullCalls) (budget w.salts w.saltCalls)
  have rng : Q+u+4 < 2^128 := lt_trans (by omega) w.range
  simp only [inRange,rng,w.range,↓reduceIte] at extra
  exact (splitMass μ _ key _ sub).trans (add_le_add keys
    ((splitMass μ _ nfBad saltBad (fun _ m => m)).trans extra))

theorem redirectBound (a : Meter g W law Q) (w : D1Route.Checks g W p reg law Q u curve)
    (B : ℝ) (keys : mass μ (fun z => guessed z.1 (candidates g W z)) ≤ B) :
    mass (run g W law) (event (win g)) ≤ bound n Q u 6 B := by
  refine le_min (yes_le_one _) ((transfer g W law a _ (guardedGames g W p reg)
    (fun z ok red => classify g R H z ok red)).trans ?_)
  refine (add_le_add le_rfl (costs g W p reg law w B keys)).trans_eq ?_
  ring

theorem combined (a : Meter g W law Q) (w : D1Route.Checks g W p reg law Q u curve)
    (B : ℝ) (keys : mass μ (fun z => guessed z.1 (candidates g W z)) ≤ B) :
    mass (run g W law) (event (fullLoss g R H E)) ≤ fullBound n Q u 6 B curve := by
  have sub : ∀ z, (recovery g W).ok z.1 z.2 → fullLoss g R H E z.1 (view g R z) → guardedFull g W p reg z := by
    rintro ⟨x,sw⟩ ok bad
    rcases bad with red | fail
    · exact .inl (classify g R H _ ok red)
    · by_cases dup : repeated ((history g W p reg).ledger (x,sw))
      · exact .inl (.inr (.inr (extract ((history g W p reg).valid _ ok) dup)))
      have stolen : theft g R H E (x,sw) :=
        Classical.byContradiction fun no => fail ⟨sw,ok.1,rfl,ok,dup,no⟩
      exact (consumption g R H E _ ok stolen).imp_left (classify g R H _ ok)
  refine le_min (yes_le_one _) ((transfer g W law a _ _ sub).trans ?_)
  have extra := budget w.secure w.bindingCalls
  simp only [inRange,w.range,↓reduceIte] at extra
  have more := splitMass μ (guardedFull g W p reg) (guardedGames g W p reg)
    (success (active g W (findOpening g R H E)) Opening.collide) (by
      rintro z (e|e)
      · exact .inl e
      · exact .inr (found g W e))
  refine (add_le_add le_rfl (more.trans (add_le_add
    (costs g W p reg law w B keys) extra))).trans_eq ?_
  ring

#print axioms costs
#print axioms redirectBound
#print axioms combined
end V2Model.D1Route
