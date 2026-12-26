import Batch

/- The PMF calculation follows Priv.P16.SimSound, with a single failure event
   for the entire grouped log. The test may inspect the whole observed trace. -/
noncomputable section
namespace V2.Campaign
open V2.SimSound V2.Cost2 V2.Sound.Geom V2.Sound.GeomDec
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest
open V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK.Campaign.Deferred
open V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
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

abbrev View (I : Type) := Exchange.Trace × List I
abbrev Tape (n Q : ℕ) := (Fin n → SimStep) × Words (Q + 1124 * n)
abbrev mass {A : Type} (μ : PMF A) (P : A → Prop) := yes (μ.map fun a => decide (P a))

theorem splitMass {A : Type} (μ : PMF A) (P B C : A → Prop)
    (h : ∀ a, P a → B a ∨ C a) : mass μ P ≤ mass μ B + mass μ C :=
  by
    refine (yes_pure_decide_le μ P _ h).trans ?_
    convert yes_map_or_le μ B C using 1
    congr 2
    funext a
    exact congrArg (@decide (B a ∨ C a)) (Subsingleton.elim _ _)

variable {I V : Type} {n Q : ℕ} (family : I → PublicPayment)
  (client : Client I V n Q)
local notation "e₀" => v2EquivF_comp
local notation "T" => Q + 1124 * n

def sim (sw : Tape n Q) := execSim e₀ family client sw.1 T le_rfl sw.2 [] start [] [] []
def seen (sw : Tape n Q) : View I :=
  ((sim family client sw).tr_ask, (sim family client sw).qs)

def fresh (v : View I) (a : Offer) :=
  ∀ i ∈ v.2, publicBytes a.pay a.env ≠ publicBytes (family i).data (family i).envelope

def batchOK (k : ℕ) (sw : Tape n Q) :=
  ∀ j ≤ k, ∀ b : Fin j → Offer,
    (∀ i, fresh family (seen family client sw) (b i) ∧
      accepts Q (seen family client sw).1 (b i)) →
    recovered T (sim family client sw).tr_pure_final b

def missing (sw : Tape n Q) :=
  ¬ covered (simUser e₀ family client sw.1) T (byteRun (simUser e₀ family client sw.1) T [] sw.2)

theorem allBatches (k : ℕ) (sw : Tape n Q)
    (htx : ¬ TxDigestHit (sim family client sw).toSimState)
    (hc : ¬ missing family client sw) : batchOK family client k sw := by
  have eq : (sim family client sw).tr_pure_final =
      byteRun (simUser e₀ family client sw.1) T [] sw.2 :=
    execSim_tr_pure_eq_byteRun e₀ family client sw.1 sw.2
  have clean : covered (simUser e₀ family client sw.1) T (sim family client sw).tr_pure_final := by
    rw [eq]; exact Classical.byContradiction hc
  have sep : separated (sim family client sw).tr_pure_final := by
    obtain ⟨g, ⟨v⟩, hg⟩ := clean
    exact clean_separated v (RO.unmarked hg)
  have cons : ∀ k d d', (k,d) ∈ (sim family client sw).tr_pure_final →
      (k,d') ∈ (sim family client sw).tr_pure_final → d = d' := by
    rw [eq]; exact byteRun_consistent _ _ _
  intro j _ b hb
  refine recoverBatch clean b fun i => ?_
  exact acceptedAt_transfer family e₀ v2Geometry v2Packing_comp v2ScaledLayout
    (execSim_invariants e₀ family client sw.1 sw.2) cons htx sep (hb i).1 (hb i).2

def oracleCost (s : ℕ) : ℝ :=
  (s : ℝ) * ((factor * readLimit : ℚ) : ℝ) + ((J s : ℚ) : ℝ)

theorem missingMass :
    mass (simWorldLaw e₀ n Q) (missing family client) ≤ oracleCost T := by
  unfold mass simWorldLaw
  rw [PMF.map_bind]
  have pos : 0 ≤ oracleCost T := by
    have hf : (0 : ℚ) ≤ factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
    have hr : (0 : ℚ) ≤ readLimit := by unfold readLimit unit133; positivity
    have hj : (0 : ℚ) ≤ J T := by unfold J; positivity
    unfold oracleCost
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (mul_nonneg hf hr)))
      (Rat.cast_nonneg.mpr hj)
  refine yes_bind_le (simTapeLaw e₀ n) _ _ pos fun ω _ => ?_
  rw [PMF.map_comp]
  change mass (uniformOfFintype (Words T)) (fun w =>
    ¬ covered (simUser e₀ family client ω) T (byteRun (simUser e₀ family client ω) T [] w)) ≤ _
  unfold mass
  rw [yes_map_bool_eq_chance, ← prob_eq_chance]
  unfold oracleCost
  exact_mod_cast missing_le (simUser e₀ family client ω) T

def overhead (n Q : ℕ) : ℝ :=
  Joint.campaignBound n Q 0 0 + 1369 * (n : ℝ) * ((Q : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ) +
  oracleCost (Q + 1124 * n)

abbrev realView (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i))) :=
  (Wire.real e₀ family w (record client [] [])).map projectView

private theorem combineStore_empty_start :
    combineStore (traceStore []) start = start := by
  funext k
  unfold combineStore traceStore start
  simp [List.lookup]

theorem simulate (k : ℕ) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (active : I → ActiveFn) (honest : RealWitnesses e₀ family w active) (P : View I → Prop) :
    mass (realView family client w) P ≤
      mass (simWorldLaw e₀ n Q) (fun sw => P (seen family client sw) ∧ batchOK family client k sw) +
      overhead n Q := by
  have priv := Close.map (campaignPrivacy e₀ family w active (record client [] []) Q 0 0
    (by omega) honest) projectView
  have disj : DisjointDom (traceStore []) start := fun _ h => by
    unfold traceStore at h; simp [List.lookup] at h
  have tx0 : TxOnly family start [] [] := fun _ h => by unfold start at h; simp at h
  have cp := Close_interact_coupled e₀ family client [] start [] [] [] disj tx0
  rw [combineStore_empty_start] at cp
  let μ := simWorldLaw e₀ n Q
  have eq : coupledInteract e₀ family client [] start [] [] [] =
      μ.map (fun sw => (sim family client sw).toSimState) := by
    rw [coupledInteract_eq_simTape_exec]
    unfold μ simWorldLaw
    rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext ω
    rw [PMF.map_comp]; rfl
  have h1 : mass (realView family client w) P ≤ mass μ (fun sw => P (seen family client sw)) +
      (Joint.campaignBound n Q 0 0 + 1124 * (n : ℝ) * ((Q : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ)) := by
    have h := priv.trans cp (PMF.pure ∘ fun v => decide (P v))
    rw [eq, PMF.map_comp] at h
    rw [add_comm]
    apply sub_le_iff_le_add.mp
    change |mass (realView family client w) P -
      mass (μ.map ((fun st => (st.tr_ask, st.qs)) ∘ fun sw => (sim family client sw).toSimState)) P| ≤ _ at h
    unfold mass at h
    rw [PMF.map_comp, PMF.map_comp] at h
    unfold mass realView
    rw [PMF.map_comp]
    simpa only [List.length_nil, Nat.cast_zero, zero_add, Function.comp_def, seen] using! (abs_sub_le_iff.mp h).1
  have tx := prob_txDigestHit_le e₀ family client
  rw [eq, PMF.map_comp] at tx
  have h2 := splitMass μ (fun sw => P (seen family client sw))
    (fun sw => P (seen family client sw) ∧ batchOK family client k sw)
    (fun sw => TxDigestHit (sim family client sw).toSimState ∨ missing family client sw)
    (fun sw hp => or_iff_not_imp_right.mpr fun hn =>
      ⟨hp, allBatches family client k sw (fun h => hn (.inl h)) (fun h => hn (.inr h))⟩)
  have h3 := (splitMass μ _ (fun sw => TxDigestHit (sim family client sw).toSimState)
      (missing family client) (fun _ h => h)).trans (add_le_add tx (missingMass family client))
  unfold overhead
  refine h1.trans ((add_le_add_left (h2.trans (add_le_add_right h3 _)) _).trans_eq ?_)
  unfold μ mass
  ring

#print axioms allBatches
#print axioms simulate
end V2.Campaign
