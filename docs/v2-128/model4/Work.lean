import model4.ReductionWork

noncomputable section
namespace V2Model.Work
open V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security V2.SimSound3
open V2.MultiRho3 V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def rate (t : ℕ) : ℝ := min 1 ((t : ℝ) / 2^128)
def joint (n Q k u : ℕ) : ℝ := min 1 (error n Q + 3 * rate (work n Q k (Q+u)))

variable {I V : Type} {h m n r k Q u : ℕ} (E : Executions h m n r k)

/-- A separate linear hypothesis for each fixed Poseidon2 game. The
multi-target statement includes the entire schedule and all k answers. -/
structure Poseidon128 : Prop where
  owner : ∀ d μ a t, within (ownerMeter E) d μ a t →
    avg (fun x => mass μ (fun sw => guessed x (a (publish d x) sw))) ≤ rate t
  nullifier : ∀ μ (a : Keys h × Live.Tape n r → Option NullifierPair) t,
    withinWork (pairMeter E) μ a t →
    mass μ (fun z => ∃ pr, a z = some pr ∧ pr.valid) ≤ rate t
  salt : ∀ μ (a : Keys h × Live.Tape n r → Option SaltCollisionPair) t,
    withinWork (pairMeter E) μ a t →
    mass μ (fun z => ∃ pr, a z = some pr ∧ pr.valid v2FaerieSaltSpec) ≤ rate t

private theorem restrict {α : Type} (μ : PMF α) (P B : α → Prop)
    (sub : ∀ z ∈ μ.support, P z → B z) : mass μ P ≤ mass μ B := by
  unfold mass V2.ZK.yes
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_le_tsum
  intro z
  by_cases hz : μ z = 0
  · simp [hz]
  by_cases hp : P z
  · simp [hp, sub z hz hp]
  · simp [hp]

variable {d : Schedule h m} {build : Public h m → Live.Plan I V n r k}
    (S : Live.Setting d build)

private def fail (x : Keys h) (v : View I) :=
  let b := build (publish d x)
  ¬ Live.explained b.family b.client b.submit (S.honestData x) v ∨
    Live.redirect (Q := r) b.family b.submit (S.redirectTarget x) v ∨
    ¬ Live.derivedPin3Safe S x v

private def ownerHit (x : Keys h) (sw : Live.Tape n r) :=
  guessed x (Live.algorithm build (publish d x) sw)

private def nfHit (x : Keys h) (sw : Live.Tape n r) :=
  ∃ p, Live.nfReduction d build S.dupClaim (x,sw) = some p ∧ p.valid

private def saltHit (x : Keys h) (sw : Live.Tape n r) :=
  ∃ p, Live.saltReduction d build (Live.derivedLedgerOfTape S) S.dupClaim (x,sw) = some p ∧
    p.valid v2FaerieSaltSpec

local notation "μ₀" => simWorldLaw v2EquivF_comp n r

private theorem toGames (x : Keys h) (sw : Live.Tape n r) (hs : sw ∈ (μ₀).support) :
    let b := build (publish d x)
    fail S x (Live.seen b.family b.client sw) → Live.batchOK b.family b.client k sw →
    (ownerHit (d := d) (build := build) x sw ∨ nfHit S x sw) ∨ saltHit S x sw := by
  intro b bad ok
  rcases bad with no | redir | failure
  · exact (no ⟨Live.replayValid _ _ (S.honestData x) (S.honestGeom x) (S.honestExtra x) _,
      sw,hs,rfl,ok⟩).elim
  · have hit := Live.general_diverted_hit b.family b.client b.submit (S.redirectTarget x)
      (S.redirectTarget_same_nullifier x) sw ⟨ok,redir⟩
    have links := Live.covers_of_openings d build S.honestData S.honestLink
    rcases Live.hit_game d build links x sw hit with guess | clash
    · exact .inl (.inl guess)
    · exact .inl (.inr (Live.nfReduction_of_clash d build S.dupClaim x sw clash))
  · have valid := Live.derivedLedgerOfTape_pin3_valid S x sw ok
    have dup : dupNoteHit modelPoseidon24Ops (Live.derivedLedgerOfTape S x sw)
        (S.dupClaim (Live.seen b.family b.client sw)) := by
      by_contra no
      exact failure ⟨sw,hs,rfl,ok,valid,pin3_no_empty_commitment _ _ _ valid,no⟩
    rcases Live.dupHit_gives_reduction v2FaerieSaltSpec d build (Live.derivedLedgerOfTape S)
        S.dupClaim x sw valid dup with nf | salt
    · exact .inl (.inr nf)
    · exact .inr salt

variable (law : PMF (Keys h)) (M : Live.RunningModellingPremises d build S.honestData law)
    {runs : PMF ((Keys h × Live.CampaignOut I V) × List (Call k))}
    (A : WorkAccounting S law M Q runs) (R : RecordedReductions E S Q u)

include A in
/-- Each reduction may have a different primitive count. No conversion from
arithmetic operations is necessary when the three direct counts are available. -/
theorem secureAt (P : Poseidon128 E) {a b c : ℕ}
    (h₁ : within (ownerMeter E) d μ₀ (Live.algorithm build) a)
    (h₂ : withinWork (pairMeter E) (Live.simTapeJoint law n r)
      (Live.nfReduction d build S.dupClaim) b)
    (h₃ : withinWork (pairMeter E) (Live.simTapeJoint law n r)
      (Live.saltReduction d build (Live.derivedLedgerOfTape S) S.dupClaim) c) :
    mass (run S law M) (loss S) ≤ min 1 (error n Q + rate a + rate b + rate c) := by
  let plan := fun x => build (publish d x)
  let dist := fun x => runWith traceOrder v2EquivF_comp (plan x).family (S.honestData x)
    (record (plan x).client [] []) (M.seedLaw x)
  let o := ownerHit (d := d) (build := build)
  have ho : avg (fun x => mass μ₀ (o x)) ≤ rate a :=
    P.owner d μ₀ _ _ h₁
  have hn : avg (fun x => mass μ₀ (nfHit S x)) ≤ rate b := by
    rw [← Live.mass_simTapeJoint_eq_avg M.keysUniform]
    exact P.nullifier _ _ _ h₂
  have hs : avg (fun x => mass μ₀ (saltHit S x)) ≤ rate c := by
    rw [← Live.mass_simTapeJoint_eq_avg M.keysUniform]
    exact P.salt _ _ _ h₃
  change mass (Live.jointCampaign law dist) _ ≤ _
  rw [Live.mass_jointCampaign_of_iff law dist (loss S) (fail S) (fun _ => Iff.rfl),
    jointMass_eq_avg M.keysUniform]
  refine le_min ((avg_mono (fun _ => yes_le_one _)).trans_eq (avg_const 1)) ?_
  have per (x : Keys h) : mass ((dist x).map projectView) (fail S x) ≤
      mass μ₀ (o x) + mass μ₀ (nfHit S x) + mass μ₀ (saltHit S x) + Live.overhead n r := by
    have priv := runningPrivacy v2EquivF_comp (plan x).family (S.honestData x)
      (record (plan x).client [] []) (M.seedLaw x) (M.seedEntropy x) r 0 0 (by omega) (M.rustMasked x)
    refine (Live.simulate_of_close (plan x).family (plan x).client k (dist x) priv _).trans ?_
    refine add_le_add ((restrict μ₀ _ _ (fun sw h z => toGames S x sw h z.1 z.2)).trans ?_) le_rfl
    refine (splitMass μ₀ _ (fun sw => o x sw ∨ nfHit S x sw) (saltHit S x)
      (fun _ z => z)).trans ?_
    exact add_le_add (splitMass μ₀ _ (o x) (nfHit S x) (fun _ z => z)) le_rfl
  refine (avg_mono per).trans ?_
  rw [avg_add, avg_add, avg_add, avg_const, exactError]
  have hr := A.reads S law M
  refine (add_le_add (add_le_add (add_le_add ho hn) hs) (increase n hr)).trans_eq ?_
  ring

include A R in
theorem secureWork (P : Poseidon128 E) : mass (run S law M) (loss S) ≤ joint n Q k u := by
  have W := accounted E S R
  have bound := secureAt E S law M A P (Live.chargedAll d build _ _ W.ownerAccounted)
    (W.nfAccounted law) (W.saltAccounted law)
  rw [envelope (A.reads S law M)] at bound
  refine bound.trans_eq ?_
  unfold joint
  congr 1
  ring

include A R in
theorem normalised (P : Poseidon128 E) (positive : 0 < Q) :
    mass (run S law M) (loss S) / Q ≤ joint n Q k u / Q :=
  div_le_div_of_nonneg_right (secureWork E S law M A R P) (Nat.cast_pos.mpr positive).le

#print axioms toGames
#print axioms secureAt
#print axioms secureWork
#print axioms normalised
end V2Model.Work
