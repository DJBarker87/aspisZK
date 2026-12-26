import Joint
import Priv.P16.Binding

noncomputable section
namespace V2.Redirect2.Referee

open V2.Redirect2 V2.Redirect2.Joint V2.Redirect V2.Campaign V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ZK.P15 V2.SimSound V2.SimSound.NonVacuity PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-! ### 1. Exact statement verification of `OwnerNfPre`, `NullifierCR`, `sound`, and `destination` -/

theorem probe_ownerNfPre_exact_statement {h m k : ℕ} {Ω : Type} (meter : Meter h m k Ω) :
    OwnerNfPre meter ↔
      ∀ (d : Schedule h m) (μ : PMF Ω) (a : Public h m → Ω → Answers k) (t : ℕ),
        within meter d μ a t →
        avg (fun x : Keys h => mass μ (fun ω => guessed x (a (publish d x) ω))) ≤
          (ownerBound t h m : ℝ) :=
  Iff.rfl

theorem probe_nullifierCR_exact_statement {h m k : ℕ} {Ω : Type} (meter : Meter h m k Ω) :
    NullifierCR meter ↔
      ∀ (d : Schedule h m) (μ : PMF Ω) (a : Public h m → Ω → Answers k) (t : ℕ),
        within meter d μ a t →
        avg (fun x : Keys h => mass μ (fun ω => clash d x (a (publish d x) ω))) ≤
          (crBound t : ℝ) :=
  Iff.rfl

/-- Exact signature of `V2.Redirect2.sound`: no BCH hypothesis, zero residual term,
and explicit `accounted`, `OwnerNfPre`, and `NullifierCR` premises. -/
theorem probe_sound_exact_type {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (meter : Meter h m k (V2.Campaign.Tape n Q)) (U : ℕ)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (active : Keys h → I → ActiveFn)
    (honest : ∀ x, RealWitnesses v2EquivF_comp (build (publish d x)).family (w x) (active x))
    (geom : ∀ x j, (w x j).1 = v2Geometry)
    (link : ∀ x j, ∃ l, Redirect.opening (w x j).2.1.val = input d x l)
    (paid : accounted d build meter U)
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    avg (fun x => realLoss (build (publish d x)) (w x)) ≤ min 1 (total n Q k U h m) :=
  (V2.Redirect2.sound d build meter U w active honest geom link paid pre cr).1

/-! ### 2. Domain separation of pinned owner and nullifier sponges -/

/-- Lane 14 (domain) and lane 15 (length) of `owner` (`0x41530001`, `10`) and
`nf` (`0x41530002`, `20`) are disjoint in `M = ZMod (2^31 - 1)`. -/
theorem probe_owner_nf_domain_separation :
    ((0x41530001 : ℕ) : M) ≠ ((0x41530002 : ℕ) : M) ∧
    ((10 : ℕ) : M) ≠ ((20 : ℕ) : M) ∧
    initial25 14 = ((0x41530002 : ℕ) : M) ∧
    initial25 15 = ((20 : ℕ) : M) := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> simp [initial25]

/-! ### 3. Non-vacuity of `OwnerNfPre`: an unrestricted meter refutes `OwnerNfPre` -/

private def fixedKey (c : Fin 4) : Key :=
  fun i => if i.val = 0 then (c.val : M) else 0

private def fixedKeys (c : Fin 4) : Keys 1 :=
  fun _ => fixedKey c

private theorem fixedKeys_inj : Function.Injective fixedKeys := by
  intro a b h
  have h0 : (a.val : M) = (b.val : M) := by
    have := congrFun (congrFun h 0) 0
    simpa [fixedKeys, fixedKey] using this
  have ha : a.val < V2.Sound.p := by unfold V2.Sound.p; omega
  have hb : b.val < V2.Sound.p := by unfold V2.Sound.p; omega
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact Fin.ext hv

/-- If `meter` imposes no work restriction (`fun _ _ _ _ => True`), outputting four
distinct fixed keys wins at `h = 1, m = 0, k = 4, t = 1` with exact probability `4 / p^10`,
strictly exceeding `ownerBound 1 1 0 < 3 / p^10`. Thus `OwnerNfPre` is non-vacuous and
genuinely depends on `meter`. -/
theorem probe_unbounded_meter_refutes_ownerNfPre :
    ¬ OwnerNfPre (h := 1) (m := 0) (k := 4) (Ω := Unit) (fun _ _ _ _ => True) := by
  intro hpre
  let d : Schedule 1 0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  let a : Public 1 0 → Unit → Answers 4 := fun _ _ i =>
    some (fun j : Fin 20 => if hj : j.val < 10 then fixedKey i ⟨j.val, hj⟩ else 0)
  have hwithin : within (fun _ _ _ _ => True) d (PMF.pure ()) a 1 :=
    ⟨fun _ _ => 0, trivial, fun _ _ => Nat.zero_le 1⟩
  have hbound := hpre d (PMF.pure ()) a 1 hwithin
  have hhit : ∀ c : Fin 4,
      mass (PMF.pure ()) (fun ω => guessed (fixedKeys c) (a (publish d (fixedKeys c)) ω)) = 1 := by
    intro c
    have hg : guessed (fixedKeys c) (a (publish d (fixedKeys c)) ()) := by
      refine ⟨c, _, rfl, 0, ?_⟩
      funext j
      simp [keyPart, fixedKeys, j.isLt]
    simp [V2.Campaign.mass, yes, PMF.map_apply, hg]
  have hge : (4 : ℝ) / (Fintype.card (Keys 1) : ℝ) ≤
      avg (fun x : Keys 1 => mass (PMF.pure ()) (fun ω => guessed x (a (publish d x) ω))) := by
    unfold avg
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    let S : Finset (Keys 1) := Finset.univ.image fixedKeys
    have hS : S.card = 4 := by
      rw [Finset.card_image_of_injective _ fixedKeys_inj, Finset.card_univ, Fintype.card_fin]
    have hsum1 : (4 : ℝ) = ∑ x ∈ S, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS]; norm_num
    rw [hsum1]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => ENNReal.toReal_nonneg))
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact le_of_eq (hhit c).symm
  have hcard : Fintype.card (Keys 1) = (2 ^ 31 - 1) ^ 10 := by
    simp [Keys, Key, Payment.Digest, ZMod.card, V2.Sound.p]
  have hlt : (ownerBound 1 1 0 : ℚ) < (4 : ℚ) / (pM : ℚ) ^ 10 := by
    have dom : (1 : ℚ) < (pM : ℚ) ^ 10 := by norm_num [pM]
    rw [ownerBound, ite_eq_left ⟨by omega, dom⟩]
    apply lt_of_le_of_lt (min_le_right _ _)
    norm_num [pM]
  have hltR : (ownerBound 1 1 0 : ℝ) < (4 : ℝ) / ((2 ^ 31 - 1 : ℕ) ^ 10 : ℝ) := by
    have h1 := (Rat.cast_lt (K := ℝ)).mpr hlt
    have hp : ((pM : ℚ) : ℝ) = ((2 ^ 31 - 1 : ℕ) : ℝ) := by norm_num [pM]
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, hp] using h1
  rw [hcard, Nat.cast_pow] at hge
  linarith

/-! ### 4. Averaging over `Keys h` equals the exact joint probability over uniform independent keys -/

/-- `avg (fun x => mass (law x) (ev x))` equals the exact joint probability of `(x, y)`
under sampling `x` uniformly and independently from `Keys h` and then running `law x`. -/
theorem probe_avg_eq_joint_prob {α β : Type} [Fintype α] [Nonempty α]
    (law : α → PMF β) (ev : α → β → Prop) :
    avg (fun x => mass (law x) (ev x)) =
      mass ((uniformOfFintype α).bind fun x => (law x).map fun y => (x, y))
        (fun p => ev p.1 p.2) := by
  unfold avg V2.Campaign.mass yes
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ x : α,
      (uniformOfFintype α) x * (((law x).map fun y => (x, y)).map (fun p => decide (ev p.1 p.2))) true =
      ((law x).map fun y => decide (ev x y)) true * (Fintype.card α : ENNReal)⁻¹ := by
    intro x
    rw [uniformOfFintype_apply, PMF.map_comp, mul_comm]
    rfl
  simp_rw [hterm]
  rw [← Finset.sum_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top _ _), div_eq_mul_inv]

/-! ### 5. Per-victim dominance and Markov tail bound over key tuples -/

/-- For any fixed victim `r₀ : Fin h`, redirecting victim `r₀` is a sub-event of
redirecting any victim, so its joint probability is bounded by `min 1 (total n Q k U h m)`. -/
theorem probe_per_victim_le_any_victim {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (meter : Meter h m k (V2.Campaign.Tape n Q)) (U : ℕ)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (active : Keys h → I → ActiveFn)
    (honest : ∀ x, RealWitnesses v2EquivF_comp (build (publish d x)).family (w x) (active x))
    (geom : ∀ x j, (w x j).1 = v2Geometry)
    (link : ∀ x j, ∃ l, Redirect.opening (w x j).2.1.val = input d x l)
    (paid : accounted d build meter U) (pre : OwnerNfPre meter) (cr : NullifierCR meter)
    (r₀ : Fin h) :
    let victimAttempt := fun (x : Keys h) (v : View I) =>
      ∃ i, accepts Q v.1 ((build (publish d x)).submit v i) ∧
        changed (build (publish d x)).family v.2 ((build (publish d x)).submit v i).pay ∧
        ∃ j ∈ v.2, ∃ l, d.idx l = r₀ ∧
          ((build (publish d x)).submit v i).pay.nullifier = nf (input d x l) ∧
          ((build (publish d x)).family j).data.nullifier = nf (input d x l)
    avg (fun x => mass (realView (build (publish d x)).family (build (publish d x)).client (w x))
        (victimAttempt x)) ≤
      min 1 (total n Q k U h m) := by
  intro victimAttempt
  refine le_trans (avg_mono fun x => ?_)
    (V2.Redirect2.destination d build meter U w active honest geom link paid pre cr)
  exact yes_pure_decide_le _ _ _ fun _ ⟨i, acc, ch, _⟩ => ⟨i, acc, ch⟩

/-- Markov bound over key tuples: the fraction of key vectors `x : Keys h` whose
conditional redirect-or-failure probability reaches a threshold `c > 0` is at most
`min 1 (total n Q k U h m) / c`. -/
theorem probe_markov_bad_keys {α : Type} [Fintype α] {f : α → ℝ} {ε c : ℝ}
    (hf : ∀ x, 0 ≤ f x) (havg : avg f ≤ ε) (hc : 0 < c) :
    ((Finset.univ.filter fun x => c ≤ f x).card : ℝ) / (Fintype.card α : ℝ) ≤ ε / c := by
  have hsum : c * ((Finset.univ.filter fun x => c ≤ f x).card : ℝ) ≤ ∑ x, f x := by
    have h1 : c * ((Finset.univ.filter fun x => c ≤ f x).card : ℝ) =
        ∑ _x ∈ Finset.univ.filter (fun x => c ≤ f x), c := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1]
    exact le_trans (Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hf x))
  have hdiv : c * (((Finset.univ.filter fun x => c ≤ f x).card : ℝ) / (Fintype.card α : ℝ)) ≤ avg f := by
    unfold avg
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
  have hle : c * (((Finset.univ.filter fun x => c ≤ f x).card : ℝ) / (Fintype.card α : ℝ)) ≤ ε :=
    hdiv.trans havg
  exact (le_div_iff₀ hc).mpr (by linarith)

/-! ### 6. Generalisation of `no_remainder` to ANY same-nullifier fresh redirect predicate -/

/-- `V2.Redirect2.no_remainder` is not limited to withdrawal-destination changes: for ANY
redirect predicate `target'` whose matched offers share the disclosed request's nullifier
(covering fee-payout, fee-amount, withdrawal-amount, transfer-to-withdrawal, recipient, and
delivery-digest changes), `diverted` implies `wins` and `remainder = 0`. -/
theorem probe_general_same_nullifier_no_remainder {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (links : covers d build)
    (target' : Keys h → I → Offer → Prop)
    (sameNf : ∀ x j a, target' x j a → a.pay.nullifier = ((build (publish d x)).family j).data.nullifier)
    (x : Keys h) :
    remainder (build (publish d x)).family (build (publish d x)).client
      (build (publish d x)).submit (target' x) (wins d build x) = 0 := by
  let b := build (publish d x)
  have hsub : ∀ sw, diverted b.family b.client b.submit (target' x) sw → wins d build x sw := by
    intro sw ⟨ok, i, acc, fr, j, hj, htar⟩
    let v := seen b.family b.client sw
    let z := (sim b.family b.client sw).tr_pure_final
    have batch := ok 1 (by have := i.isLt; omega) (fun _ => b.submit v i) (fun _ => ⟨fr, acc⟩)
    obtain ⟨_, y, got, valid, _⟩ := batch.1 0
    have eq : (runBatch z (b.submit v)).val i = some y := by
      rw [runBatch, V2.Cost.CostM.bind_val, V2.Cost.CostM.tabM_val] at got ⊢
      exact got
    have hhit : W d build x sw :=
      ⟨j, hj, i, Redirect.opening y, congrArg (Option.map Redirect.opening) eq,
        (opened valid).trans (sameNf x j _ htar)⟩
    exact hit_game d build links x sw hhit
  have eq : (fun sw => diverted b.family b.client b.submit (target' x) sw ∧ ¬ wins d build x sw) =
      (fun _ => False) :=
    funext fun sw => propext ⟨fun h => h.2 (hsub sw h.1), False.elim⟩
  unfold remainder
  rw [eq]
  simp [V2.Campaign.mass, yes, PMF.map_apply]

/-! ### 7. Key-parametric witness preservation for payout and delivery redirects -/

def redirectPayoutData (pk serial : Key) : Payment.Public :=
  { pubData pk serial with payout := wAddrTwo }

def redirectDeliveryEnv : Envelope :=
  ⟨⟨0, by decide⟩, wAddrTwo, ⟨0, by decide⟩⟩

/-- For every owner key `sk`, changing the fee payout address or delivery digest alters
`publicBytes` while keeping `keyTrace sk` a valid spend witness. -/
theorem probe_payout_and_delivery_redirects_preserve_witness (sk : Key) :
    (Payment.validPublic (redirectPayoutData (owner sk) (nf (keyInput sk))) ∧
      publicBytes (redirectPayoutData (owner sk) (nf (keyInput sk)))
          (pubPayment (owner sk) (nf (keyInput sk))).envelope ≠
        publicBytes (pubData (owner sk) (nf (keyInput sk)))
          (pubPayment (owner sk) (nf (keyInput sk))).envelope ∧
      Valid (Payment.relation (redirectPayoutData (owner sk) (nf (keyInput sk))).toStatement v2Geometry)
        (keyTrace sk)) ∧
    (publicBytes (pubData (owner sk) (nf (keyInput sk))) redirectDeliveryEnv ≠
        publicBytes (pubData (owner sk) (nf (keyInput sk)))
          (pubPayment (owner sk) (nf (keyInput sk))).envelope ∧
      Valid (Payment.relation (pubData (owner sk) (nf (keyInput sk))).toStatement v2Geometry)
        (keyTrace sk)) := by
  obtain ⟨⟨p, d, f, fp, wd⟩, tr, ct, ct'⟩ := pubData_valid (owner sk) (nf (keyInput sk))
  have nz : wAddrTwo ≠ 0 := by
    intro h; exact absurd (congrArg Fin.val (congrFun h 0)) (by decide)
  have hne : wAddrTwo ≠ wAddrOne := by
    intro h; exact absurd (congrArg Fin.val (congrFun h 0)) (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨⟨p, d, f, ?_, wd⟩, tr, ct, ct'⟩
    constructor
    · intro h; exact absurd h (by dsimp [redirectPayoutData, pubData]; decide)
    · intro h; exact absurd h nz
  · exact publicBytes_ne_of_payout_ne hne
  · exact keyTrace_valid sk
  · exact publicBytes_ne_of_delivery_ne hne
  · exact keyTrace_valid sk

/-! ### 8. Single-victim `h = 1` bound and Poseidon2 128-bit work-regime check -/

set_option exponentiation.threshold 512 in
/-- At `Q = 2^96, k = 2^20, U = 3840 Q`, work `t < 2^110` lies below Poseidon2-24's
`2^128` round-number design target and single-victim `ownerBound` (`h = 1, m = 2^20`) is
`< 2^-180`. At `Q = 2^128`, work `t > 2^141` exceeds Poseidon2-24's `2^128` design target. -/
theorem probe_work_regime_and_single_victim :
    work (2^20) (2^96) (2^20) (3840*2^96) < 2^110 ∧
    2^141 < work (2^20) (2^128) 1 (3840*2^128) ∧
    ownerBound (work (2^20) (2^96) (2^20) (3840*2^96)) 1 (2^20) < (1 : ℚ) / 2^180 := by
  refine ⟨by norm_num [work], by norm_num [work], ?_⟩
  have dom : (work (2^20) (2^96) (2^20) (3840*2^96) : ℚ) < pM^10 := by norm_num [work, pM]
  rw [ownerBound, ite_eq_left ⟨by norm_num [work], dom⟩]
  apply lt_of_le_of_lt (min_le_right _ _)
  norm_num [work, pM]

#print axioms probe_ownerNfPre_exact_statement
#print axioms probe_nullifierCR_exact_statement
#print axioms probe_sound_exact_type
#print axioms probe_owner_nf_domain_separation
#print axioms probe_unbounded_meter_refutes_ownerNfPre
#print axioms probe_avg_eq_joint_prob
#print axioms probe_per_victim_le_any_victim
#print axioms probe_markov_bad_keys
#print axioms probe_general_same_nullifier_no_remainder
#print axioms probe_payout_and_delivery_redirects_preserve_witness
#print axioms probe_work_regime_and_single_victim
end V2.Redirect2.Referee
