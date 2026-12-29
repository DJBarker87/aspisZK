import nkwallet.mask.B12P14MatchNK
import nkwallet.join.RealArithInstanceNK
import B12P14Inject

/-!
# NK Campaign Injection, Simulator View, and Tape-Sampling Bridge (`B12P14InjectNK`)

Ports `B12P14Inject.lean` to the `V2-PIN-8` / `NKSPLIT` layout (`fourNK`, `check12NK`,
`freeMapNK`, `BalancedNK`, `openingsNK`, `report8NK`, `simulatorNK`).

Provides:
1. `extendInjectionNK`: extends any injection on a good predicate `{x | P x}` to a
   bijection `π : Equiv.Perm A`.
2. `RealWitnessesNK` and `witness8OfNK`: lifts a family of valid NK masked payment witnesses
   (`IsRealMaskedNK` + `ValidPaymentRowsNK`) into `∀ i, Witness8NK (statement (family i))`.
3. `interact12NK`: witness-independent NK campaign simulator driven by `simulatorNK`
   (`check12NK3`, `freeMapNK`, `BalancedNK`, `openingsNK`).
4. `ideal8CampaignNK`: ideal `report8NK`-driven campaign execution over fresh per-payment
   `AllWords` and eager store `R`.
5. `view8_close_interact12NK`: proves `Close (ideal8CampaignNK ...) (interact12NK ...) (n * Strict.loss)`
   (`= samplingNK n`) directly from `masked8NK` by induction on any adaptive client `t : Client I V n r`.
-/

noncomputable section
namespace V2.NKWallet.Join.RenderInjectNK

open PMF Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK5 V2.ZK5.Concrete
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK
open V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.MatchNK
open V2.NKWallet.Join.RealArithInstanceNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

/-! ## 1. Finite-set injection extension (`extendInjectionNK`) -/

/-- Any function `f : A → A` that is injective on `{x | P x}` extends to a permutation
`π : Equiv.Perm A` agreeing with `f` on every `x` satisfying `P x`. -/
theorem extendInjectionNK {A : Type} [Fintype A] (P : A → Prop) (f : A → A)
    (inj : ∀ x y, P x → P y → f x = f y → x = y) :
    ∃ π : Equiv.Perm A, ∀ x, P x → π x = f x :=
  V2.ZK3.Campaign.Seeded.Online.Wire.Joint.extendInjection P f inj

/-! ## 2. Real NK witness family (`RealWitnessesNK`, `witness8OfNK`) -/

/-- Real masked NK witness family: for every payment index `i : I`, the prover arithmetic
satisfies `IsRealMaskedNK` and `ValidPaymentRowsNK` for the 139-link split-key AIR `baseNK`. -/
structure RealWitnessesNK {I : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (D : I → Geometry M F G)
    (vt : ∀ i, V2.ZK5.Honest.ValidTrace (baseNK (statement (family i)).statement (D i)))
    (actOf : ∀ _ : I, ActiveFnNK)
    (arith : ∀ _ : I, Online.Arithmetic) : Prop where
  masked : ∀ i,
    IsRealMaskedNK e (statement (family i)) (D i) (coeffWitness (vt i).1) (actOf i) (arith i)
  rowsValid : ∀ i,
    ValidPaymentRowsNK (statement (family i)).statement (coeffWitness (vt i).1) (actOf i)

/-- Build a bundled `Witness8NK` family from valid `baseNK` traces and `normalNK` witnesses. -/
def witness8OfNK {I : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (D : I → Geometry M F G)
    (vt : ∀ i, V2.ZK5.Honest.ValidTrace (baseNK (statement (family i)).statement (D i)))
    (actOf : ∀ _ : I, ActiveFnNK)
    (hnorm : ∀ i, normalNK (coeffWitness (vt i).1)) :
    ∀ i, Witness8NK (statement (family i)) := fun i =>
  ⟨D i, toCoeffTraceNK (vt i), realFamilyNK e (statement (family i)) (D i) (actOf i), hnorm i⟩

theorem witness8OfNK_of_real {I : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (D : I → Geometry M F G)
    (vt : ∀ i, V2.ZK5.Honest.ValidTrace (baseNK (statement (family i)).statement (D i)))
    (actOf : ∀ _ : I, ActiveFnNK)
    (arith : ∀ _ : I, Online.Arithmetic)
    (hreal : RealWitnessesNK e family D vt actOf arith) :
    ∀ i, normalNK (coeffWitness (vt i).1) :=
  fun i => (hreal.masked i).validPay.normal_trace

/-! ## 3. NK witness-independent simulator (`interact12NK`) and ideal campaign (`ideal8CampaignNK`) -/

section CampaignNK
variable {I V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F)

/-- Witness-independent NK campaign simulator using `simulatorNK` (`check12NK3`, `fourNK`,
`freeMapNK`, `BalancedNK`, `openingsNK`) at every payment step. -/
def interact12NK (a : I → Online.Input) :
    {n r : ℕ} → Client I V n r → Store → PMF V
  | _, _, .done v, _ => v
  | _, _, .ask b k, h =>
    (V2.ZK3.uniformOfFintype V2.Sound.RO.Digest).bind fun d =>
      interact12NK a (k (response R h b d)) (save R h b d)
  | _, _, .pay i k, h =>
    (simulatorNK e (renderPaymentNK e (a i))).bind fun o =>
      interact12NK a (k (serialise o)) (publish h o)

/-- Ideal NK campaign driven by `report8NK` on fresh uniform `AllWords` per payment and
uniform `RO.Digest` per external ask. -/
def ideal8CampaignNK (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i)) :
    {n r : ℕ} → Client I V n r → Store → PMF V
  | _, _, .done v, _ => v
  | _, _, .ask b k, h =>
    (V2.ZK3.uniformOfFintype V2.Sound.RO.Digest).bind fun d =>
      ideal8CampaignNK a w8 (k (response R h b d)) (save R h b d)
  | _, _, .pay i k, h =>
    ((V2.ZK3.uniformOfFintype AllWords).map
      (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f)).bind fun o =>
        ideal8CampaignNK a w8 (k (serialise o)) (publish h o)

/-- Deterministic evaluation of `ideal8CampaignNK` on a single tape `y : CoinsFor n r`. -/
def execIdeal8NK (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i)) :
    {n r : ℕ} → Client I V n r → Store → CoinsFor n r → PMF V
  | _, _, .done v, _, _ => v
  | _, _, .ask b k, h, y =>
    execIdeal8NK a w8 (k (response R h b (y.2 0))) (save R h b (y.2 0)) (y.1, Fin.tail y.2)
  | _, _, .pay i k, h, y =>
    let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
    execIdeal8NK a w8 (k (serialise o)) (publish h o) (Fin.tail y.1, y.2)

/-- Uniform expectation of `execIdeal8NK` over `CoinsFor n r` equals `ideal8CampaignNK`. -/
theorem ideal8CampaignNK_eq_bind (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i)) :
    ∀ {n r : ℕ} (t : Client I V n r) (h : Store),
      ((V2.ZK3.uniformOfFintype (CoinsFor n r)).bind (execIdeal8NK R e a w8 t h)) =
        ideal8CampaignNK R e a w8 t h
  | _, _, .done v, _ => by
    simp only [execIdeal8NK, ideal8CampaignNK, PMF.bind_const]
  | n, r + 1, .ask b k, h => by
    let eqv : CoinsFor n (r + 1) ≃ V2.Sound.RO.Digest × CoinsFor n r :=
      { toFun := fun y => (y.2 0, (y.1, Fin.tail y.2))
        invFun := fun p => (p.2.1, Fin.cons p.1 p.2.2)
        left_inv := fun y => Prod.ext rfl (Fin.cons_self_tail y.2)
        right_inv := fun p => by simp }
    rw [V2.ZK3.Hybrid.Lazy.split eqv]
    simp only [execIdeal8NK, ideal8CampaignNK]
    apply congrArg (PMF.bind _)
    funext d
    have hinv : ∀ z : CoinsFor n r,
        execIdeal8NK R e a w8 (k (response R h b ((eqv.symm (d, z)).2 0)))
          (save R h b ((eqv.symm (d, z)).2 0)) ((eqv.symm (d, z)).1, Fin.tail (eqv.symm (d, z)).2) =
        execIdeal8NK R e a w8 (k (response R h b d)) (save R h b d) z := by
      intro z
      simp only [eqv, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.tail_cons]
    simp_rw [hinv]
    exact ideal8CampaignNK_eq_bind a w8 (k (response R h b d)) (save R h b d)
  | n + 1, r, .pay i k, h => by
    let eqv : CoinsFor (n + 1) r ≃ AllWords × CoinsFor n r :=
      { toFun := fun y => (y.1 0, (Fin.tail y.1, y.2))
        invFun := fun p => (Fin.cons p.1 p.2.1, p.2.2)
        left_inv := fun y => Prod.ext (Fin.cons_self_tail y.1) rfl
        right_inv := fun p => by simp }
    rw [V2.ZK3.Hybrid.Lazy.split eqv]
    simp only [execIdeal8NK, ideal8CampaignNK, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext x
    have hinv : ∀ z : CoinsFor n r,
        let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f ((eqv.symm (x, z)).1 0)
        execIdeal8NK R e a w8 (k (serialise o)) (publish h o) (Fin.tail (eqv.symm (x, z)).1, (eqv.symm (x, z)).2) =
        let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f x
        execIdeal8NK R e a w8 (k (serialise o)) (publish h o) z := by
      intro z
      simp only [eqv, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.tail_cons]
    simp_rw [hinv]
    exact ideal8CampaignNK_eq_bind a w8
      (k (serialise (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f x)))
      (publish h (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f x))

/-- **Multi-payment NK sampler/masking simulation bound (`view8_close_interact12NK`)**:
for ANY adaptive client `t : Client I V n r` and ANY valid NK witness family `w8`,
`ideal8CampaignNK` is within `samplingNK n` (`= n * Strict.loss`) of the witness-independent
NK simulator `interact12NK`. -/
theorem view8_close_interact12NK (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i)) :
    ∀ {n r : ℕ} (t : Client I V n r) (h : Store),
      V2.ZK3.Close (ideal8CampaignNK R e a w8 t h) (interact12NK R e a t h) (samplingNK n)
  | 0, _, .done v, _ => by
    have h0 : samplingNK 0 = 0 := by unfold samplingNK; simp
    rw [h0]
    exact V2.ZK3.Close.same v
  | n, r + 1, .ask b k, h => by
    simp only [ideal8CampaignNK, interact12NK]
    apply PrivateDraws.constant
    intro d
    exact view8_close_interact12NK a w8 (k (response R h b d)) (save R h b d)
  | n + 1, r, .pay i k, h => by
    simp only [ideal8CampaignNK, interact12NK]
    have hhead : V2.ZK3.Close
        (((V2.ZK3.uniformOfFintype AllWords).map
          (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f)).bind fun o =>
            ideal8CampaignNK R e a w8 (k (serialise o)) (publish h o))
        ((simulatorNK e (renderPaymentNK e (a i))).bind fun o =>
          ideal8CampaignNK R e a w8 (k (serialise o)) (publish h o))
        V2.ZK3.Campaign.Seeded.Strict.loss := by
      intro test
      simpa only [PMF.bind_bind] using
        masked8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (w8 i).norm
          (fun o => (ideal8CampaignNK R e a w8 (k (serialise o)) (publish h o)).bind test)
    have htail : V2.ZK3.Close
        ((simulatorNK e (renderPaymentNK e (a i))).bind fun o =>
          ideal8CampaignNK R e a w8 (k (serialise o)) (publish h o))
        ((simulatorNK e (renderPaymentNK e (a i))).bind fun o =>
          interact12NK R e a (k (serialise o)) (publish h o))
        (samplingNK n) :=
      V2.SimSound3.Close.bind_right (simulatorNK e (renderPaymentNK e (a i))) _ _
        (samplingNK n) (samplingNK_nonneg n) fun o _ =>
        view8_close_interact12NK a w8 (k (serialise o)) (publish h o)
    have hsum : V2.ZK3.Campaign.Seeded.Strict.loss + samplingNK n = samplingNK (n + 1) := by
      unfold samplingNK V2.ZK3.Campaign.Seeded.Strict.loss V2.ZK3.Pin3.lossAt drawsNK
        V2.ZK3.Hybrid.Lazy.samplingCost V2.ZK3.tail
      push_cast
      ring
    rw [← hsum]
    exact hhead.trans htail

end CampaignNK

#print axioms extendInjectionNK
#print axioms witness8OfNK_of_real
#print axioms ideal8CampaignNK_eq_bind
#print axioms view8_close_interact12NK

end V2.NKWallet.Join.RenderInjectNK
