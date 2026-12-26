import b3model.Union

noncomputable section
namespace V2Model.B3
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Sound.IOP V2.Sound.RO.Exchange V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {h n r k Q : ℕ} (g : Game d1 I V h n r k)

/-- Non-trivial Option B3 key-domain predicate: rejects any key vector containing
the all-zero digest `zeroDigest24` in any slot. -/
def GoodKey (x : Keys h) : Prop := ∀ j : Fin h, x j ≠ zeroDigest24

theorem goodKey_nontrivial {h : ℕ} (hh : 0 < h) : ∃ x : Keys h, ¬ GoodKey x :=
  ⟨fun _ => zeroDigest24, fun hg => hg ⟨0, hh⟩ rfl⟩

theorem delta_of_supported (law : PMF (Keys h)) (hsupp : ∀ x ∈ law.support, GoodKey x) :
    D1Route.sentinelAbortMass law GoodKey = 0 := by
  unfold D1Route.sentinelAbortMass V2.Campaign.mass V2.ZK.yes
  have hzero : (law.map fun a => @decide ((fun x => ¬ GoodKey x) a) (Classical.propDecidable _)) true = 0 := by
    rw [PMF.map_apply]
    refine (tsum_eq_zero_iff).mpr fun x => ?_
    by_cases hx : x ∈ law.support
    · simp [hsupp x hx]
    · have hl : law x = 0 := (PMF.mem_support_iff law x).not.mp hx |> not_not.mp
      simp [hl]
  rw [hzero]; simp

private theorem card_keys (h : ℕ) :
    Fintype.card (Keys h) = (V2.Sound.p ^ 10) ^ h := by
  have hp : Fintype.card V2.Sound.M = V2.Sound.p := ZMod.card V2.Sound.p
  change Fintype.card (Fin h → Fin 10 → V2.Sound.M) = (V2.Sound.p ^ 10) ^ h
  simp [Fintype.card_pi, hp]

theorem delta_uniform (h : ℕ) :
    D1Route.sentinelAbortMass (V2.ZK.uniformOfFintype (Keys h)) GoodKey ≤
      (h : ℝ) / (V2.Sound.p : ℝ) ^ 10 := by
  let μ := V2.ZK.uniformOfFintype (Keys h)
  have hslot (j : Fin h) :
      V2.Campaign.mass μ (fun x => x j = zeroDigest24) ≤ 1 / (V2.Sound.p : ℝ) ^ 10 := by
    have hcard : (Finset.univ.filter (fun x : Keys h => x j = zeroDigest24)).card *
        (V2.Sound.p ^ 10) = Fintype.card (Keys h) := by
      let e : Keys h ≃ { x : Keys h // x j = zeroDigest24 } × (Fin 10 → V2.Sound.M) :=
        { toFun := fun x => (⟨Function.update x j zeroDigest24, Function.update_self ..⟩, x j)
          invFun := fun y => Function.update y.1.val j y.2
          left_inv := fun x => by
            funext i
            by_cases hi : i = j
            · subst hi; simp
            · exact Function.update_of_ne hi _ _ |> fun h1 => h1.trans (Function.update_of_ne hi _ _)
          right_inv := fun ⟨⟨x, hx⟩, v⟩ => by
            apply Prod.ext
            · apply Subtype.ext; funext i
              by_cases hi : i = j
              · subst hi; exact (Function.update_self i zeroDigest24 (Function.update x i v)).trans hx.symm
              · exact (Function.update_of_ne hi _ _).trans (Function.update_of_ne hi _ _)
            · simp }
      have hce := Fintype.card_congr e
      have hkm : Fintype.card (Fin 10 → V2.Sound.M) = V2.Sound.p ^ 10 := by
        simp [Fintype.card_pi, ZMod.card V2.Sound.p]
      rw [Fintype.card_prod, hkm, Fintype.card_subtype] at hce
      exact hce.symm
    have hpos : (0 : ℝ) < (V2.Sound.p : ℝ) ^ 10 := by
      have : 0 < V2.Sound.p := by decide
      positivity
    have hkpos : (0 : ℝ) < (Fintype.card (Keys h) : ℝ) := by
      rw [card_keys]
      have : 0 < V2.Sound.p := by decide
      positivity
    have hmass : V2.Campaign.mass μ (fun x => x j = zeroDigest24) =
        ((Finset.univ.filter (fun x : Keys h => x j = zeroDigest24)).card : ℝ) /
          (Fintype.card (Keys h) : ℝ) := by
      unfold V2.Campaign.mass V2.ZK.yes
      rw [PMF.map_apply, tsum_fintype]
      have hval : (∑ x : Keys h, if true = decide (x j = zeroDigest24) then μ x else 0) =
          ((Finset.univ.filter (fun x : Keys h => x j = zeroDigest24)).card : ENNReal) *
            (Fintype.card (Keys h) : ENNReal)⁻¹ := by
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun x : Keys h => true = decide (x j = zeroDigest24)) =
            Finset.univ.filter (fun x : Keys h => x j = zeroDigest24) := by
          ext x; simp
        rw [hf]
        have hmu : ∀ x : Keys h, μ x = (Fintype.card (Keys h) : ENNReal)⁻¹ := fun _ => rfl
        simp_rw [hmu]
        simp [Finset.sum_const, nsmul_eq_mul]
      dsimp only
      refine (congrArg ENNReal.toReal (a₂ := ((Finset.univ.filter (fun x : Keys h => x j = zeroDigest24)).card : ENNReal) *
          (Fintype.card (Keys h) : ENNReal)⁻¹) ?_).trans ?_
      · exact (Finset.sum_congr rfl fun b _ => by congr 1).trans hval
      · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, div_eq_mul_inv]
    rw [hmass]
    have hcast : ((Finset.univ.filter (fun x : Keys h => x j = zeroDigest24)).card : ℝ) *
        (V2.Sound.p : ℝ) ^ 10 = (Fintype.card (Keys h) : ℝ) := by
      exact_mod_cast hcard
    refine le_of_eq ?_
    rw [div_eq_div_iff hkpos.ne' hpos.ne', one_mul]
    exact hcast
  have hunion : D1Route.sentinelAbortMass μ GoodKey ≤
      ∑ j : Fin h, V2.Campaign.mass μ (fun x => x j = zeroDigest24) := by
    unfold D1Route.sentinelAbortMass V2.Campaign.mass V2.ZK.yes
    have hsum_le :
        (μ.map fun x => decide (¬ GoodKey x)) true ≤
        ∑ j : Fin h, (μ.map fun x => decide (x j = zeroDigest24)) true := by
      simp_rw [PMF.map_apply, tsum_fintype]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : GoodKey x
      · simp [hx]
      · simp only [hx, not_false_eq_true, decide_true, ↓reduceIte]
        have ⟨j, hj⟩ : ∃ j : Fin h, x j = zeroDigest24 := by
          unfold GoodKey at hx; push Not at hx; exact hx
        have hle := Finset.single_le_sum
          (f := fun i : Fin h => if true = @decide (x i = zeroDigest24) (Fintype.decidablePiFintype (x i) zeroDigest24) then μ x else 0)
          (fun _ _ => bot_le) (Finset.mem_univ j)
        have heq : (if true = @decide (x j = zeroDigest24) (Fintype.decidablePiFintype (x j) zeroDigest24) then μ x else 0) = μ x :=
          ite_eq_left ((@decide_eq_true _ (Fintype.decidablePiFintype (x j) zeroDigest24) hj).symm)
        rw [heq] at hle
        exact hle.trans_eq (Finset.sum_congr rfl fun _ _ => by congr 1)
    have hfin : ∀ j ∈ (Finset.univ : Finset (Fin h)),
        (μ.map fun x => decide (x j = zeroDigest24)) true ≠ ⊤ := fun _ _ =>
      PMF.apply_ne_top _ _
    have hres := (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hsum_le).trans_eq
      (ENNReal.toReal_sum hfin)
    have heqL : ((μ.map fun a => @decide ((fun x => ¬ GoodKey x) a) (Classical.propDecidable _)) true).toReal =
        ((μ.map fun x => decide (¬ GoodKey x)) true).toReal := by
      congr 3; funext x; by_cases hx : GoodKey x <;> simp [hx]
    have heqR : ∀ j : Fin h,
        ((μ.map fun a => @decide ((fun x => x j = zeroDigest24) a) (Classical.propDecidable _)) true).toReal =
        ((μ.map fun x => decide (x j = zeroDigest24)) true).toReal := fun j => by
      congr 3; funext x; by_cases hx : x j = zeroDigest24 <;> simp [hx]
    rw [heqL]
    refine hres.trans_eq (Finset.sum_congr rfl fun j _ => (heqR j).symm)
  calc D1Route.sentinelAbortMass μ GoodKey
      ≤ ∑ j : Fin h, V2.Campaign.mass μ (fun x => x j = zeroDigest24) := hunion
    _ ≤ ∑ _j : Fin h, (1 / (V2.Sound.p : ℝ) ^ 10) := Finset.sum_le_sum fun j _ => hslot j
    _ = (h : ℝ) / (V2.Sound.p : ℝ) ^ 10 := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

def pubOf (p : PublicPayment) : PublicPayment24 :=
  publicPaymentOfValidated p.data p.data.toStatement ((Payment.validated _ _).mpr ⟨p.valid,rfl⟩)

structure Wallet where
  wit : Keys h → I → SpendWitnessB3
  valid : ∀ x i, Spend (pubOf (g.wallet x i)) (wit x i)
  key : ∀ x i, (wit x i).sk = x (g.spend x i).key
  salt : ∀ x i, (wit x i).salt = (g.spend x i).path.salt d1 x

variable (W : Wallet g)

def openings (x : Keys h) (i : I) :=
  let w := W.wit x i
  (w.salt,w.changeSalt,if (g.wallet x i).data.transfer then some w.recipientSalt else none)

def derived (x : Keys h) (i : I) :=
  let j := (g.spend x i).key
  let s := (g.spend x i).path.salt d1 x
  (s,d1 false (x j) s,if (g.wallet x i).data.transfer then some (d1 true (x j) s) else none)

theorem delivery (x : Keys h) (i : I) : openings g W x i = derived g x i := by
  obtain ⟨_,chg,recip⟩ := W.valid x i
  simp only [openings,derived,chg,W.key,W.salt]
  split
  · next t =>
    rw [recip (by simp [pubOf,publicPaymentOfValidated,t]),W.key,W.salt]; rfl
  · rfl

/-- A simulator can read only the public family and the compiled client.
The client may store every result and disclosure in V. -/
abbrev Simulator (I V : Type) (n r : ℕ) :=
  (I → PublicPayment) → Client I V n r → PMF (Live.CampaignOut I V)

structure Experiment where
  real : Keys h → PMF (Live.CampaignOut I V)
  idealDraws : Keys h → PMF (Live.CampaignOut I V)
  simulator : Simulator I V n r
  shape : ∀ x, ∀ o ∈ (real x).support, o.1.length = r ∧ o.2.1.length = n
  sampler : ∀ x, Close (real x) (idealDraws x) (sampling n)
  masking : ∀ x, Close (idealDraws x) (simulator (g.wallet x) (plan g x).client)
    (D n r - sampling n)

variable (A : Experiment g) (law : PMF (Keys h))

def simulated (x : Keys h) := A.simulator (g.wallet x) (plan g x).client

theorem perKey (x : Keys h) : Close (A.real x) (simulated g A x) (D n r) :=
  ((A.sampler x).trans (A.masking x)).mono (by linarith)

def history (read : Keys h → I → Key × Key × Option Key)
    (z : Keys h × Live.CampaignOut I V) :=
  (z,z.2.2.1.reverse.map fun i => (i,answer g z.1 i,read z.1 i))

theorem campaign (hsupp : ∀ x ∈ law.support, GoodKey x) (hr : r ≤ 2^96) :
    let real := Live.jointCampaign law A.real
    let sim := Live.jointCampaign law (simulated g A)
    D1Route.sentinelAbortMass law GoodKey = 0 ∧
    Close real sim (D n r) ∧
    Close (real.map (history g (openings g W))) (sim.map (history g (derived g))) (D n r) ∧
    D n r ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1/(2:ℝ)^130 := by
  intro real sim
  have close : Close real sim (D n r) := by
    refine Close.bind_right law _ _ _ ((sampling_nn n).trans (sampling_le n r)) fun x _ => ?_
    exact Close.map (perKey g A x) (fun o => (x,o))
  refine ⟨delta_of_supported law hsupp,close,?_,monotone g.limit hr,enclosure.2.2⟩
  rw [show openings g W = derived g by funext x i; exact delivery g W x i]
  exact Close.map close _

structure Meter (Q : ℕ) where
  keys : WalletKeysIndependentUniform law
  runs : PMF ((Keys h × Live.CampaignOut I V) × List (Work.Call k))
  projection : runs.map Prod.fst = Live.jointCampaign law A.real
  log : ∀ z ∈ runs.support, z.2.filterMap Work.requestOf = z.1.2.1
  budget : ∀ z ∈ runs.support, Work.charge z.2 ≤ Q

theorem reads (a : Meter g A law Q) : r ≤ Q := by
  obtain ⟨⟨⟨x,o⟩,l⟩,hz⟩ := a.runs.support_nonempty
  have mem : (x,o) ∈ (Live.jointCampaign law A.real).support := by
    rw [← a.projection,PMF.support_map]
    exact ⟨_,hz,rfl⟩
  obtain ⟨y,_,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
  rw [PMF.support_map] at hy
  obtain ⟨v,hv,eq⟩ := hy
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have hl : l.filterMap Work.requestOf = v.1 := a.log _ hz
  rw [← (A.shape y v hv).1,← hl]
  exact (Work.count_le _).trans (a.budget _ hz)

variable (R : Recovery g)
local notation "τ" => simWorldLaw v2EquivF_comp n r

/-- The observable simulated log and the requests must have the joint
law of the recovery tape. Any exceptional tapes cost their full mass. -/
structure Replay (Q : ℕ) : Prop where
  projection : ∀ x, (simulated g A x).map projectView = (τ).map fun sw => view g R (x,sw)
  failure : ∀ x, mass τ (fun sw => ¬ R.ok x sw) ≤ overhead n Q

theorem simulation (a : Meter g A law Q) (b : Replay g A R Q) :
    SimulationB3 g R law A.real Q where
  keys := a.keys
  reads := reads g A law a
  transferB3 x P := by
    have le : mass ((A.real x).map projectView) P ≤
        mass ((simulated g A x).map projectView) P + D n r := by
      have test := Close.map (perKey g A x) projectView (fun v => PMF.pure (decide (P v)))
      unfold V2.Campaign.mass
      exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp test).1
    rw [b.projection] at le
    have eq : mass ((τ).map fun sw => view g R (x,sw)) P =
        mass τ (fun sw => P (view g R (x,sw))) := by
      unfold V2.Campaign.mass
      rw [PMF.map_comp]
      rfl
    rw [eq] at le
    have split := splitMass τ (fun sw => P (view g R (x,sw)))
      (fun sw => P (view g R (x,sw)) ∧ R.ok x sw) (fun sw => ¬ R.ok x sw)
      (by intro sw hp; by_cases ok : R.ok x sw; exact .inl ⟨hp,ok⟩; exact .inr ok)
    unfold error
    linarith only [le,split,b.failure x,monotone (le_refl n) (reads g A law a)]

#print axioms goodKey_nontrivial
#print axioms delta_of_supported
#print axioms delta_uniform
#print axioms delivery
#print axioms campaign
#print axioms simulation
end V2Model.B3
