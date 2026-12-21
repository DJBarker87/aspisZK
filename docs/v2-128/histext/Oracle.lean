import histext.Online

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Refine.Fwd8 V2.Cost2
local notation "E" => v2EquivF_comp
local notation "D" => v2Geometry
variable {I V : Type} {h n r k Q : ℕ} (g : Redirect3.Game d1 I V h n r k)
    (P : ReplayLog I V n r k)

local notation "T" => r + 1124*n
local notation "τ" => simWorldLaw E n r

def absent (aux : (Fin n → SimStep) → Aux) (u : (Fin n → SimStep) → User) (t : Live.Tape n r) :=
  uncovered E (u t.1) D packing (registry (aux t.1)) T (byteRun (u t.1) T [] t.2)

theorem probability (aux : (Fin n → SimStep) → Aux) (u : (Fin n → SimStep) → User) :
    mass τ (absent aux u) ≤ Work.algebra T + (Work.birthday T + Work.marked T) := by
  rw [← Work.splitJ]
  unfold V2.Campaign.mass simWorldLaw
  rw [PMF.map_bind]
  have hf : (0 : ℚ) ≤ factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
  have hr : (0 : ℚ) ≤ readLimit := by unfold readLimit unit133; positivity
  have hj : (0 : ℚ) ≤ J T := by unfold J; positivity
  refine yes_bind_le (simTapeLaw E n) _ _ (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (mul_nonneg hf hr)))
    (Rat.cast_nonneg.mpr hj)) fun ω _ => ?_
  rw [PMF.map_comp]
  change mass (uniformOfFintype (Words T)) (fun w =>
    uncovered E (u ω) D packing (registry (aux ω)) T (byteRun (u ω) T [] w)) ≤ _
  let missing := fun w : Words T => uncovered E (u ω) D packing (registry (aux ω)) T (byteRun (u ω) T [] w)
  refine le_trans (le_of_eq ((yes_map_bool_eq_chance missing).trans (prob_eq_chance missing).symm)) ?_
  unfold Work.algebra
  exact_mod_cast Exchange.reduction E (u ω) D packing (registry (aux ω)) v2_proximity T

open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
def clash (b : Live.Plan I V n r k) (t : Live.Tape n r) :=
  TxDigestHit (execSim E b.family b.client t.1 T le_rfl t.2 [] start [] [] []).toSimState

def policy (b : Live.Plan I V n r k) := simUser E b.family b.client

def transcriptLoss (n r : ℕ) : ℝ := 245 * (n : ℝ) * (r + 1124*n : ℕ) / radix
def replayLoss (n r : ℕ) : ℝ := 1124 * (n : ℝ) * (r + 1124*n : ℕ) / radix

theorem clashBound (b : Live.Plan I V n r k) :
    mass τ (clash b) ≤ transcriptLoss n r := by
  have eq : coupledInteract E b.family b.client [] start [] [] [] =
      (τ).map (fun sw => (execSim E b.family b.client sw.1 T le_rfl sw.2 [] start [] [] []).toSimState) := by
    rw [coupledInteract_eq_simTape_exec]
    unfold simWorldLaw
    rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext ω
    rw [PMF.map_comp]; rfl
  have hit := prob_txDigestHit_le E b.family b.client
  rw [eq, PMF.map_comp] at hit
  unfold transcriptLoss
  push_cast
  exact hit

/-- Only the simulation coins are fixed before the byte run. All indices
can depend on all the replies of that run. -/
structure ReplayInputs where
  aux : Keys h → (Fin n → SimStep) → Aux
  log : ∀ x t, let b := plan g x
    P.trace b t = (execSim E b.family b.client t.1 T le_rfl t.2 [] start [] [] []).tr_pure_final
  transfer : ∀ x t, let b := plan g x
    let v := P.observe b t
    ¬ clash b t → separated (P.trace b t) →
      ∀ i, g.accept v.1 (b.submit v i) → Live.fresh b.family v (b.submit v i) →
        online (aux x t.1) (policy b t.1) T (P.trace b t) (b.submit v i)

theorem enough {q : ℕ} (x : Keys h) (t : Live.Tape n r) (u : User) (aux : Aux)
    (len : (P.trace (plan g x) t).length = q)
    (covered : ¬ uncovered E u D packing (registry aux) q (P.trace (plan g x) t))
    (accepted : separated (P.trace (plan g x) t) → let b := plan g x
      let v := P.observe b t
      ∀ i, g.accept v.1 (b.submit v i) → Live.fresh b.family v (b.submit v i) →
        online aux u q (P.trace b t) (b.submit v i)) : ready g P x t := by
  subst q
  obtain ⟨l,⟨lift⟩,clean⟩ := Classical.byContradiction covered
  exact ⟨u,l,lift,_,clean,fun i acc fresh => decodeOnline lift clean _ (accepted (clean_separated lift (RO.unmarked clean)) i acc fresh)⟩

theorem increasing (n : ℕ) (le : r ≤ Q) : overhead n r ≤ overhead n Q := by
  have hs : r + 1124*n ≤ Q + 1124*n := by omega
  have hr := Nat.cast_le (α := ℝ) |>.mpr hs
  have hf : (0 : ℚ) ≤ factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
  have ha : (0 : ℚ) ≤ readLimit := by unfold readLimit unit133; positivity
  have hc : (0 : ℝ) ≤ ((factor * readLimit : ℚ) : ℝ) :=
    Rat.cast_nonneg.mpr (mul_nonneg hf ha)
  unfold overhead
  refine add_le_add ?_ (add_le_add ?_ (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right hr hc
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hs)) (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul hr (add_le_add hr le_rfl)
      (by positivity) (by positivity)) (by positivity)

variable (data : ReplayInputs g P)
include data in
theorem shared (x : Keys h) (t : Live.Tape n r) :
    P.trace (plan g x) t = byteRun (policy (plan g x) t.1) T [] t.2 :=
  (data.log x t).trans (execSim_tr_pure_eq_byteRun E _ _ t.1 t.2)

include data in
theorem traceLength (x : Keys h) (t : Live.Tape n r) :
    (P.trace (plan g x) t).length = T := by rw [shared g P data,byteRun_length]

include data in
theorem exceptionBound (le : r ≤ Q) (x : Keys h) :
    mass τ (fun t => ¬ ready g P x t) + replayLoss n r ≤ overhead n Q := by
  have eq : overhead n r = transcriptLoss n r +
      (Work.algebra T + (Work.birthday T + Work.marked T)) + replayLoss n r := by
    unfold overhead Work.coupling transcriptLoss replayLoss
    ring
  refine le_trans ?_ (increasing n le)
  rw [eq]
  refine add_le_add ((splitMass τ _ (clash (plan g x))
    (absent (data.aux x) (policy (plan g x))) ?_).trans
      (add_le_add (clashBound _) (probability _ _))) le_rfl
  intro t bad
  by_cases ex : clash (plan g x) t
  · exact .inl ex
  right
  by_contra clear
  apply bad
  apply enough g P x t (policy (plan g x) t.1) (data.aux x t.1) (traceLength g P data x t)
  · rw [shared g P data]
    exact clear
  · exact data.transfer x t ex

#print axioms clashBound
#print axioms shared
#print axioms probability
#print axioms enough
#print axioms traceLength
#print axioms exceptionBound
end V2Model.B3.Hist
