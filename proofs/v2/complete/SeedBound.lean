import FreshComplete

/-!
# Failed-seed bound (`SeedBound`)

`fresh_failedSeed_bound`: over the fresh table and uniform master seed, the probability that the
model answer of the first payment is `Wire.Result.failedSeed` is at most `620901/10^45`.

Route: `Fifteen.balancedBound` for the marked client `mark freshFirstClient True` (the output is
`none` exactly when some payment answers `failedSeed`), and `Fourteen.Adaptive.supported` (the
simulator never answers `failedSeed`), so the simulated side of the test `isNone` has probability 0.
-/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy
open V2.ZK3.Campaign V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling V2.Coupling.Twelve V2.Coupling.Fourteen V2.Coupling.Fourteen.Adaptive
open V2.Coupling.Fifteen V2.Coupling.R3 V2.MultiRho3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp

theorem yes_bind_eq_zero {A : Type} (p : PMF A) (f : A → PMF Bool)
    (h : ∀ a ∈ p.support, yes (f a) = 0) : yes (p.bind f) = 0 := by
  unfold yes
  rw [PMF.bind_apply]
  have : ∀ a, p a * f a true = 0 := by
    intro a
    by_cases ha : p a = 0
    · simp [ha]
    · have := h a ((PMF.mem_support_iff _ _).mpr ha)
      unfold yes at this
      have h0 : f a true = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).mp this with h | h
        · exact h
        · exact absurd h (PMF.apply_ne_top _ _)
      simp [h0]
  simp [this]

/-- The simulator never answers `failedSeed`, so the marked ideal client never outputs `none`. -/
theorem ideal_mark_ignoreRest (e : Fin orderF ≃ Sound.F) (family : Unit → Wire.PublicPayment) :
    ∀ (m : ℕ) (r : Wire.Result) (h : Campaign.Deferred.Store) (ok : Prop), ok →
      yes ((Fourteen.Adaptive.ideal e family (Fourteen.Adaptive.mark (ignoreRest m r) ok) h).bind
        fun v => PMF.pure (decide (v = none))) = 0
  | 0, r, h, ok, hok => by
    simp only [ignoreRest, Fourteen.Adaptive.mark, Fourteen.Adaptive.ideal, if_pos hok,
      PMF.pure_map, PMF.pure_bind]
    simp [yes]
  | m + 1, r, h, ok, hok => by
    simp only [ignoreRest, Fourteen.Adaptive.mark, Fourteen.Adaptive.ideal, PMF.bind_bind]
    apply yes_bind_eq_zero
    intro o ho
    have hne := Fourteen.Adaptive.supported e (Wire.statement (family ())) o ho
    exact ideal_mark_ignoreRest e family m r _ _ ⟨hok, hne⟩

theorem fresh_notSampled_bound
    (D : Geometry M F G) (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D)) :
    let U := freshTable D pay valid
    let H := Fourteen.Adaptive.oracle (fun _ : Unit => U) (n := nMax) ()
    Honest.chance (coins U nMax) (fun z =>
      ¬ Fourteen.Adaptive.sampled e₀ R3.FieldOrder.layout (H z)
        (requests (fun _ : Unit => pay) (Twelve.payment e₀ D (fun _ _ => pay) (fun _ _ => valid) ()))
        freshFirstClient z.2) ≤ 620901 / 10 ^ 45 := by
  intro U H
  let payK : Unit → Unit → Wire.PublicPayment := fun _ _ => pay
  let validK : ∀ (_ : Unit) (_ : Unit),
      ValidTrace (Payment.Pin3.relation (Wire.statement (payK () ())).statement D) :=
    fun _ _ => valid
  let clientK : Unit → Wire.Client Unit Wire.Result nMax 0 := fun _ => freshFirstClient
  let extraK : Unit → Finset Bytes := fun _ => ∅
  let S := V2.Coupling.Fifteen.table e₀ R3.FieldOrder.layout D payK validK clientK extraK
  have hb := V2.Coupling.Fifteen.balancedBound e₀ R3.FieldOrder.layout (PMF.pure ()) D payK validK
    (fun x => Fourteen.Adaptive.mark (clientK x) True) S (Nat.zero_le _)
    (fun x => Finset.subset_union_left.trans
      (R3.available (universeFor R3.FieldOrder.layout e₀ (payK x) (Twelve.payment e₀ D payK validK x)
        (Fourteen.Adaptive.mark (clientK x) True) ∪ extraK x)).choose_spec.1)
  let test : Unit × Option Wire.Result → PMF Bool := fun p => PMF.pure (decide (p.2 = none))
  have hd := hb test
  simp only [Fourteen.Adaptive.balanced, PMF.pure_bind, PMF.bind_bind, PMF.bind_map] at hd
  have hsim : yes ((simulation e₀ (PMF.pure ()) payK fun x => Fourteen.Adaptive.mark (clientK x) True).bind test) = 0 := by
    unfold simulation
    simp only [PMF.pure_bind, PMF.bind_map, test]
    unfold clientK freshFirstClient Fourteen.Adaptive.mark
    rw [Fourteen.Adaptive.ideal, PMF.bind_bind]
    apply yes_bind_eq_zero
    intro o ho
    have hne := Fourteen.Adaptive.supported e₀ (Wire.statement (payK () ())) o ho
    have := ideal_mark_ignoreRest e₀ (payK ()) (nMax - 1) (Wire.serialise o) (publish start o)
      (True ∧ Wire.serialise o ≠ Wire.Result.failedSeed) ⟨trivial, hne⟩
    simpa [Function.comp_def, PMF.bind_map] using this
  have hmk : ∀ z : MultiRho3.Randomness U nMax,
      yes ((Fourteen.Adaptive.reference e₀ R3.FieldOrder.layout (Fourteen.Adaptive.oracle S () z)
          (requests (payK ()) (Twelve.payment e₀ D payK validK ())) (Fourteen.Adaptive.mark (clientK ()) True)
          z.2).bind (test ∘ fun y => ((), y))) =
        if ¬ Fourteen.Adaptive.sampled e₀ R3.FieldOrder.layout (Fourteen.Adaptive.oracle S () z)
          (requests (payK ()) (Twelve.payment e₀ D payK validK ())) (clientK ()) z.2 then 1 else 0 := by
    intro z
    rw [Fourteen.Adaptive.marked]
    by_cases hs : Fourteen.Adaptive.sampled e₀ R3.FieldOrder.layout (Fourteen.Adaptive.oracle S () z)
        (requests (payK ()) (Twelve.payment e₀ D payK validK ())) (clientK ()) z.2
    · simp [hs, test, PMF.bind_map, Function.comp_def, yes]
    · simp [hs, test, yes]
  have hl : yes ((coins (S ()) nMax).bind fun a =>
            (Fourteen.Adaptive.reference e₀ R3.FieldOrder.layout (Fourteen.Adaptive.oracle S () a)
                  (requests (payK ()) (Twelve.payment e₀ D payK validK ())) (Fourteen.Adaptive.mark (clientK ()) True) a.2).bind
              (test ∘ fun y => ((), y))) =
      Honest.chance (coins U nMax) (fun z => ¬ Fourteen.Adaptive.sampled e₀ R3.FieldOrder.layout (H z)
        (requests (fun _ : Unit => pay) (Twelve.payment e₀ D (fun _ _ => pay) (fun _ _ => valid) ()))
        freshFirstClient z.2) := by
    rw [yes_bind]
    unfold Honest.chance avg
    apply Finset.sum_congr rfl
    intro z _
    beta_reduce
    rw [hmk z]
    congr 1
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  rw [hl, hsim, sub_zero] at hd
  exact (le_abs_self _).trans hd

end V2.Complete
