import nkwallet.mask.B12P14CausalNK
import nkwallet.arith.ArithNoiseNK
import B12P15FreeDisjoint
import Normal12

/-!
# Split-Key Base-Trace Cleaning, Free-Cell Disjointness, and `baseNK` Validity (`Normal12NK`)

Ports `Normal12.lean` and the NK constrained-cell lemmas of `B12P15FreeDisjoint.lean` to the
`V2-PIN-8` / `NKSPLIT` split-key layout (`baseNK`, `139` copy links `edgesNK`, `809` inactive
rows `inactiveBoolNK`, `215` active rows, `freeMapNK`).
-/

noncomputable section
namespace V2.NKWallet.Join.Normal12NK

open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.ZK3 V2.ZK3.Honest
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2.ZK3.P15
open V2.Coupling.R3.Witness
open V2Model.NK V2Model.NK.Rank
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK
open scoped Classical V2.Sound.Concrete

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-! ## 1. Free-cell disjointness for `RealArithNK.freeMapNK` -/

theorem dirNK_eq_zero_of_constrained (u : V2.ZK5.Concrete.Free) (c : Fin 27) (r : Fin 1024)
    (hr : r.val < 1023) (hc : c.val < 27 - V2.ZK3.Concrete.width (r.val / 16) (r.val % 16)) :
    dirNK u c (Payment.perm (Payment.number.symm r)) = 0 := by
  have h1023 : Payment.perm (Payment.number.symm r) ≠ Payment.number.symm ⟨1023, by decide⟩ := by
    rw [perm_number_symm]
    intro h
    have hsw : Payment.swapDigits r = ⟨1023, by decide⟩ := Payment.number.symm.injective h
    have hr' : r = ⟨1023, by decide⟩ := by
      have := congrArg Payment.swapDigits hsw
      rw [Payment.involution, swapDigits_1023] at this
      exact this
    exact (Nat.ne_of_lt hr) (congrArg Fin.val hr')
  have hu2 : V2.ZK5.Concrete.unit (V2.ZK5.Concrete.col u) 1023 c (Payment.perm (Payment.number.symm r)) = 0 := by
    unfold V2.ZK5.Concrete.unit
    by_cases hcu : c = V2.ZK5.Concrete.col u
    · subst hcu
      rw [Pi.single_eq_same]
      exact Pi.single_eq_of_ne h1023 1
    · rw [Pi.single_eq_of_ne hcu]; rfl
  have hu1 : V2.ZK5.Concrete.unit (V2.ZK5.Concrete.col u) (V2.ZK5.Concrete.coeff u) c
      (Payment.perm (Payment.number.symm r)) = 0 := by
    unfold V2.ZK5.Concrete.unit
    by_cases hcu : c = V2.ZK5.Concrete.col u
    · subst hcu
      rw [Pi.single_eq_same]
      apply Pi.single_eq_of_ne
      intro hrow
      rw [perm_number_symm] at hrow
      have hsw : Payment.swapDigits r = V2.ZK5.Concrete.coeff u := Payment.number.symm.injective hrow
      have hr_eq : r = finProdFinEquiv u.1 := by
        have := congrArg Payment.swapDigits hsw
        rw [Payment.involution, V2.ZK5.Concrete.coeff, Payment.involution] at this
        exact this
      have hrval : r.val = 16 * u.1.1.val + u.1.2.val := by
        rw [hr_eq]; simp [finProdFinEquiv]; omega
      have hdiv : r.val / 16 = u.1.1.val := by have := u.1.2.isLt; omega
      have hmod : r.val % 16 = u.1.2.val := by have := u.1.2.isLt; omega
      have hcval : (V2.ZK5.Concrete.col u).val = 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val + u.2.val := rfl
      rw [hdiv, hmod, hcval] at hc
      omega
    · rw [Pi.single_eq_of_ne hcu]; rfl
  simp only [dirNK, Pi.sub_apply, hu1]
  split_ifs
  · rw [hu2, sub_self]
  · simp

theorem freeMapNK_eq_zero_of_constrained (x : V M 8246) (c : Fin 27) (r : Fin 1024)
    (hr : r.val < 1023) (hc : c.val < 27 - V2.ZK3.Concrete.width (r.val / 16) (r.val % 16)) :
    V2.NKWallet.Mask.RealArithNK.freeMapNK x c (Payment.perm (Payment.number.symm r)) = 0 := by
  rw [V2.NKWallet.Mask.RealArithNK.freeMapNK, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro u _
  simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
    dirNK_eq_zero_of_constrained u c r hr hc, mul_zero]

attribute [local irreducible] V2.ZK3.Concrete.freeMap V2.NKWallet.Mask.RealArithNK.freeMapNK

theorem realTraceNK_cell_eq (t : IOP.Witness M) (x : V M 8246) (act₁ act₂ : V F 430)
    (r c : ℕ) (hr : r < 1023) (hc : c < 27)
    (hcon : c < 27 - V2.ZK3.Concrete.width (r / 16) (r % 16)) :
    Payment.cell (Payment.base (realTraceNK t x act₁)) r c =
      Payment.cell (Payment.base (realTraceNK t 0 act₂)) r c := by
  have hr1024 : r % 1024 = r := Nat.mod_eq_of_lt (by omega)
  have hc27 : c % 27 = c := Nat.mod_eq_of_lt hc
  have hfm : V2.NKWallet.Mask.RealArithNK.freeMapNK x ⟨c % 27, by omega⟩
      (Payment.perm (Payment.number.symm ⟨r % 1024, by omega⟩)) = 0 := by
    apply freeMapNK_eq_zero_of_constrained
    · change r % 1024 < 1023; omega
    · change c % 27 < 27 - V2.ZK3.Concrete.width (r % 1024 / 16) (r % 1024 % 16)
      rw [hr1024, hc27]; exact hcon
  unfold Payment.cell Payment.base realTraceNK
  simp only [show (IOP.baseCol ⟨c % 27, by omega⟩).val < 27 from Nat.mod_lt c (by decide),
    dite_true, map_zero, zero_add]
  apply congrArg (algebraMap M F)
  have hcol : (⟨(IOP.baseCol ⟨c % 27, by omega⟩).val, Nat.mod_lt c (by decide)⟩ : Fin 27) = ⟨c % 27, by omega⟩ := rfl
  simp only [Pi.add_apply, hcol, hfm, zero_add]

theorem base_realTraceNK_zero_eq_ordered (D : Geometry M F G) (tLog : IOP.Witness M) (act : V F 430) :
    Payment.base (realTraceNK (coeffWitness tLog) 0 act) = Payment.ordered D tLog := by
  have heq : Payment.base (realTraceNK (coeffWitness tLog) 0 act) =
      Payment.base (realTrace (coeffWitness tLog) 0 0) := by
    funext c r
    simp only [Payment.base, realTraceNK, realTrace, show (IOP.baseCol c).val < 27 from c.isLt,
      dite_true, map_zero, zero_add]
  rw [heq]
  exact base_realTrace_zero_eq_ordered D tLog 0

/-! ## 2. Constrained-cell congruence for `lanesNK` and all `139` copy links `edgesNK` -/

private theorem width_early_0 : ∀ b : Fin 57, 24 ≤ 27 - V2.ZK3.Concrete.width b.val 0 := by decide
private theorem width_early_12 : ∀ b : Fin 57, 24 ≤ 27 - V2.ZK3.Concrete.width b.val 12 := by decide

private theorem initialNK_zero_ge57 (s : Payment.Statement) (b : ℕ) (hb : 57 ≤ b)
    (z : Payment.State) (i : ℕ) : initialNK s b z i = 0 := by
  unfold initialNK Payment.node fixedNK Payment.note
  simp only [show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 3 by omega,
    show b ≠ 25 by omega, show b ≠ 27 by omega, show b ≠ 28 by omega,
    show b ≠ 30 by omega, show b ≠ 32 by omega,
    show ¬(4 ≤ b ∧ b < 25 ∨ 33 ≤ b ∧ b < 57) by omega,
    and_false, or_false, false_or, ite_false]

private theorem initialD1_zero_ge57 (s : Payment.Statement) (b : ℕ) (hb : 57 ≤ b)
    (z : Payment.State) (i : ℕ) : Payment.initialD1 s b z i = 0 := by
  unfold Payment.initialD1 Payment.node Payment.fixedD1 Payment.note
  simp only [show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 3 by omega,
    show b ≠ 25 by omega, show b ≠ 27 by omega, show b ≠ 28 by omega,
    show b ≠ 30 by omega, show b ≠ 32 by omega,
    show ¬(4 ≤ b ∧ b < 25 ∨ 33 ≤ b ∧ b < 57) by omega,
    and_false, or_false, false_or, ite_false]

private theorem paymentNK_eq_pin3_outside (s : Payment.Statement) (r : ℕ)
    (z y x : Payment.State) (i : ℕ)
    (hout : ¬ (r / 16 < 57 ∧ (r % 16 = 0 ∨ r % 16 = 12) ∧ i < 48)) :
    paymentNK s r z y x i = Payment.Pin3.payment s r z y x i := by
  unfold paymentNK Payment.Pin3.payment Payment.paymentD1
  by_cases h24 : i < 24
  · rw [ite_eq_left h24, ite_eq_left h24]
    by_cases h1017 : r = 1017
    · rw [ite_eq_left h1017, ite_eq_left h1017]; rfl
    · rw [ite_eq_right h1017, ite_eq_right h1017]
      by_cases hm0 : r % 16 = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0]
        have hge : 57 ≤ r / 16 := by omega
        rw [initialNK_zero_ge57 s _ hge, initialD1_zero_ge57 s _ hge]
      · rw [ite_eq_right hm0, ite_eq_right hm0]
  · rw [ite_eq_right h24, ite_eq_right h24]
    by_cases h48 : i < 48
    · rw [ite_eq_left h48, ite_eq_left h48]
      have h12a : ¬ (r / 16 < 57 ∧ r % 16 = 12 ∧ chunkNK s (r / 16) ≤ i - 24) :=
        fun h => hout ⟨h.1, Or.inr h.2.1, h48⟩
      have h12b : ¬ (r / 16 < 57 ∧ r % 16 = 12 ∧ Payment.chunk s (r / 16) ≤ i - 24) :=
        fun h => hout ⟨h.1, Or.inr h.2.1, h48⟩
      simp only [h12a, h12b, ite_false]
    · rw [ite_eq_right h48, ite_eq_right h48]

theorem lanesNK_congr (s : Payment.Statement) (a₁ a₂ : Payment.BaseTrace)
    (hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - V2.ZK3.Concrete.width (r / 16) (r % 16) →
      Payment.cell a₁ r c = Payment.cell a₂ r c)
    (i : IOP.Row) (j : Fin 31) :
    lanesNK s a₁ i j = lanesNK s a₂ i j := by
  set r := (Payment.number i).val
  by_cases hspec : r / 16 < 57 ∧ (r % 16 = 0 ∨ r % 16 = 12) ∧ 7 ≤ j.val ∧ j.val < 19
  · obtain ⟨hb57, hmod, hj7, hj19⟩ := hspec
    have hrlt : r < 1023 := by omega
    have hw : 24 ≤ 27 - V2.ZK3.Concrete.width (r / 16) (r % 16) := by
      rcases hmod with h0 | h12
      · rw [h0]; exact width_early_0 ⟨r / 16, hb57⟩
      · rw [h12]; exact width_early_12 ⟨r / 16, hb57⟩
    have hz : ∀ c < 24, Payment.cell a₁ r c = Payment.cell a₂ r c :=
      fun c hc => hcell r c hrlt (by omega) (lt_of_lt_of_le hc hw)
    unfold lanesNK Payment.pack
    simp only [show ¬ j.val < 7 by omega, ite_false]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    set idx := 4 * (j.val - 7) + k.val
    have hidx48 : idx < 48 := by omega
    unfold paymentNK
    by_cases h24 : idx < 24
    · simp only [h24, ite_true, show (Payment.number i).val ≠ 1017 by omega, ite_false]
      by_cases hm0 : (Payment.number i).val % 16 = 0
      · simp only [hm0, ite_true]
        unfold initialNK
        split_ifs <;> first | rfl | rw [hz idx h24]
      · simp only [hm0, ite_false]
    · simp only [h24, ite_false, hidx48, ite_true,
        show ¬ (57 ≤ (Payment.number i).val / 16) by omega, false_and, ite_false]
      split_ifs
      · rw [hz (idx - 24) (by omega)]
      · rfl
  · have heq : ∀ a : Payment.BaseTrace, lanesNK s a i j = Payment.Pin3.lanes s a i j := by
      intro a
      unfold lanesNK Payment.Pin3.lanes
      by_cases hj7 : j.val < 7
      · simp only [hj7, ite_true]
      · simp only [hj7, ite_false]
        unfold Payment.pack
        refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
        apply paymentNK_eq_pin3_outside
        intro h
        exact hspec ⟨h.1, h.2.1, by omega, by omega⟩
    rw [heq a₁, heq a₂]
    exact lanes_congr s a₁ a₂ hcell i j

theorem realTraceNK_lanes_indep (s : Payment.Statement) (t : IOP.Witness M)
    (x : V M 8246) (act₁ act₂ : V F 430) (i : IOP.Row) (j : Fin 31) :
    lanesNK s (Payment.base (realTraceNK t x act₁)) i j =
      lanesNK s (Payment.base (realTraceNK t 0 act₂)) i j :=
  lanesNK_congr s _ _ (fun r c hr hc hcon => realTraceNK_cell_eq t x act₁ act₂ r c hr hc hcon) i j

private def endpointConstrainedNK (e : Payment.Endpoint) : Bool :=
  decide (e.r < 1023) &&
  (List.range e.width).all fun k =>
    decide (e.start + k < 27 ∧ e.start + k < 27 - V2.ZK3.Concrete.width (e.r / 16) (e.r % 16))

private theorem all_edgesNK_constrained :
    edgesNK.all (fun e => endpointConstrainedNK e.src && endpointConstrainedNK e.dst) = true := by
  decide

theorem edgeNK_constrained (i : LinkNK) (side : Payment.Edge → Payment.Endpoint)
    (hside : side = Payment.Edge.src ∨ side = Payment.Edge.dst) :
    let e := side (edgeNK i)
    e.r < 1023 ∧ ∀ k < e.width,
      e.start + k < 27 ∧ e.start + k < 27 - V2.ZK3.Concrete.width (e.r / 16) (e.r % 16) := by
  have hall := List.all_eq_true.mp all_edgesNK_constrained (edgeNK i) (List.getElem_mem _)
  have he : endpointConstrainedNK (side (edgeNK i)) = true := by
    rcases hside with rfl | rfl
    · exact (Bool.and_eq_true_iff.mp hall).1
    · exact (Bool.and_eq_true_iff.mp hall).2
  unfold endpointConstrainedNK at he
  obtain ⟨hr, hk⟩ := Bool.and_eq_true_iff.mp he
  refine ⟨of_decide_eq_true hr, fun k hlt => ?_⟩
  have hmem := List.all_eq_true.mp hk k (List.mem_range.mpr hlt)
  exact of_decide_eq_true hmem

theorem patternNK_congr (a₁ a₂ : Payment.BaseTrace)
    (hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - V2.ZK3.Concrete.width (r / 16) (r % 16) →
      Payment.cell a₁ r c = Payment.cell a₂ r c)
    (i : LinkNK) (side : Payment.Edge → Payment.Endpoint)
    (hside : side = Payment.Edge.src ∨ side = Payment.Edge.dst) :
    patternNK a₁ i (side (edgeNK i)) = patternNK a₂ i (side (edgeNK i)) := by
  obtain ⟨hr, hk⟩ := edgeNK_constrained i side hside
  unfold patternNK
  apply congrArg (_ + Polynomial.X * ·)
  apply Finset.sum_congr rfl
  intro k hkm
  obtain ⟨h27, hcon⟩ := hk k (Finset.mem_range.mp hkm)
  rw [hcell _ _ hr h27 hcon]

theorem slotsNK_congr (s : Payment.Statement) (a₁ a₂ : Payment.BaseTrace)
    (hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - V2.ZK3.Concrete.width (r / 16) (r % 16) →
      Payment.cell a₁ r c = Payment.cell a₂ r c)
    (r : ℕ) (side : Payment.Edge → Payment.Endpoint)
    (hside : side = Payment.Edge.src ∨ side = Payment.Edge.dst) (j : ℕ) (z : F × F) :
    slotsNK s a₁ r side j z = slotsNK s a₂ r side j z := by
  unfold slotsNK
  dsimp only
  apply Prod.ext
  · dsimp only
    apply congrArg (z.2 - ·)
    exact Finset.sum_congr rfl fun i _ => by rw [patternNK_congr a₁ a₂ hcell i side hside]
  · rfl

theorem copyLaneNK_congr (s : Payment.Statement) (a₁ a₂ : Payment.BaseTrace)
    (hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - V2.ZK3.Concrete.width (r / 16) (r % 16) →
      Payment.cell a₁ r c = Payment.cell a₂ r c)
    (r : ℕ) (z : F × F) (h : F) :
    copyLaneNK s a₁ r z h = copyLaneNK s a₂ r z h := by
  unfold copyLaneNK
  rw [slotsNK_congr s a₁ a₂ hcell r Payment.Edge.src (.inl rfl) 0 z,
      slotsNK_congr s a₁ a₂ hcell r Payment.Edge.src (.inl rfl) 1 z,
      slotsNK_congr s a₁ a₂ hcell r Payment.Edge.dst (.inr rfl) 0 z,
      slotsNK_congr s a₁ a₂ hcell r Payment.Edge.dst (.inr rfl) 1 z]

theorem realTraceNK_copyLane_indep (s : Payment.Statement) (t : IOP.Witness M)
    (x : V M 8246) (act₁ act₂ : V F 430) (r : ℕ) (z : F × F) (h : F) :
    copyLaneNK s (Payment.base (realTraceNK t x act₁)) r z h =
      copyLaneNK s (Payment.base (realTraceNK t 0 act₂)) r z h :=
  copyLaneNK_congr s _ _ (fun rr cc hr hc hcon => realTraceNK_cell_eq t x act₁ act₂ rr cc hr hc hcon) r z h

/-! ## 3. NK base-trace cleaning (`cleanNK`), `validityNK`, `normalisedNK`, and cross-lane equality -/

def inactivePhysRowNK (i : Fin 1024) : Bool :=
  inactiveBoolNK (Payment.swapDigits i).val

def cleanNK (a : Rows) : Rows := fun c r =>
  let b := fun i : Fin 1024 => if isFreeCell i.val c.val then 0 else a c i
  if r.val < 1023 then b r else
    -(∑ i : Fin 1023, if inactivePhysRowNK i.castSucc then b i.castSucc else 0)

theorem constrainedNK (D : Geometry M F G) (a : Rows) (r c : ℕ) (hr : r < 1023) (hc : c < 27)
    (h : c < 27 - V2.ZK3.Concrete.width (r / 16) (r % 16)) :
    Payment.cell (Payment.ordered D (logical (cleanNK a))) r c =
    Payment.cell (Payment.ordered D (logical a)) r c := by
  rw [orderedCell _ _ _ _ (by omega) hc, orderedCell _ _ _ _ (by omega) hc]
  simp only [cleanNK, hr, ite_true, isFreeCell, not_le.mpr h, and_false, decide_false,
    Bool.false_eq_true, ite_false]

private theorem copiesNK (s : Payment.Statement) (b d : Payment.BaseTrace)
    (h : ∀ r c, r < 1023 → c < 27 → c < 27 - V2.ZK3.Concrete.width (r / 16) (r % 16) →
      Payment.cell b r c = Payment.cell d r c) :
    differenceNK s b = differenceNK s d := by
  funext j
  unfold differenceNK
  have eq : (∀ i : LinkNK, enabledNK s i = true →
      patternNK b i (edgeNK i).src = patternNK b i (edgeNK i).dst) ↔
      (∀ i : LinkNK, enabledNK s i = true →
      patternNK d i (edgeNK i).src = patternNK d i (edgeNK i).dst) := by
    refine forall_congr' fun i => imp_congr_right fun _ => iff_of_eq (congrArg₂ Eq
      (patternNK_congr b d h i Payment.Edge.src (.inl rfl))
      (patternNK_congr b d h i Payment.Edge.dst (.inr rfl)))
  exact if_congr eq rfl rfl

theorem validityNK (D : Geometry M F G) (a : Rows) (s : Payment.Statement) :
    IOP.Valid (baseNK s D) (logical (cleanNK a)) ↔ IOP.Valid (baseNK s D) (logical a) := by
  have l := funext fun i => funext (lanesNK_congr s _ _ (constrainedNK D a) i)
  have c := copiesNK s _ _ (constrainedNK D a)
  simp only [IOP.Valid, baseNK, l, c]

theorem normalisedNK (a : Rows) : normalNK (Attempted.coeffWitness (logical (cleanNK a))) := by
  unfold normalNK
  funext c
  simp only [V2.ZK5.Concrete.observe, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul,
    Pi.zero_apply, ite_mul, one_mul, zero_mul]
  let σ := Equiv.ofBijective Payment.swapDigits Payment.involution.bijective
  rw [← Equiv.sum_comp σ]
  have cell (j : Fin 1024) :
      Attempted.coeffWitness (logical (cleanNK a)) c (Payment.number.symm (σ j)) = cleanNK a c j := by
    simp only [Attempted.coeffWitness, IOP.unpermute, logical, perm_number_symm,
      Equiv.apply_symm_apply]
    exact congrArg _ (Payment.involution j)
  simp only [cell]
  change (∑ r : Fin 1024, if inactivePhysRowNK r then cleanNK a c r else 0) = 0
  rw [Fin.sum_univ_castSucc]
  have last : inactivePhysRowNK (Fin.last 1023) = true := by decide
  simp only [cleanNK, last, Fin.val_last, Fin.val_castSucc, Fin.isLt, lt_self_iff_false,
    ite_true, ite_false, add_neg_cancel]

theorem inactivePhysRowNK_eq_arith : ∀ i : Fin 1024,
    inactivePhysRowNK i = V2.NKWallet.Arith.inactivePhysNK i := by
  decide

theorem cleanRowsNK_eq_cleanNK (a : Rows) :
    V2.NKWallet.Arith.cleanRowsNK a = cleanNK a := by
  funext c r
  unfold V2.NKWallet.Arith.cleanRowsNK cleanNK
  simp only [inactivePhysRowNK_eq_arith]
  rfl

private theorem freeMap_eq_mask_lt1023 (x : V M 8246) (c : Fin 27) (r' : Fin 1023) :
    V2.ZK3.Concrete.freeMap x c (Payment.rowOrder r'.castSucc) =
      V2.NKWallet.Mask.RealArithNK.freeMapNK x c (Payment.rowOrder r'.castSucc) := by
  have hne : Payment.rowOrder r'.castSucc ≠ Payment.number.symm ⟨1023, by decide⟩ := by
    intro h
    have h1 : r'.castSucc = Fin.last 1023 := by
      have : Payment.rowOrder r'.castSucc = Payment.rowOrder (Fin.last 1023) := by
        rw [h]; rfl
      exact Payment.rowOrder.injective this
    exact Nat.ne_of_lt r'.isLt (congrArg Fin.val h1)
  have hdir : ∀ u : V2.ZK5.Concrete.Free,
      V2.ZK3.Concrete.dir u c (Payment.rowOrder r'.castSucc) =
        dirNK u c (Payment.rowOrder r'.castSucc) := by
    intro u
    have hu2 : V2.ZK5.Concrete.unit (V2.ZK5.Concrete.col u) 1023 c (Payment.rowOrder r'.castSucc) = 0 := by
      unfold V2.ZK5.Concrete.unit
      by_cases hcu : c = V2.ZK5.Concrete.col u
      · subst hcu; rw [Pi.single_eq_same]; exact Pi.single_eq_of_ne hne 1
      · rw [Pi.single_eq_of_ne hcu]; rfl
    change (V2.ZK5.Concrete.unit (V2.ZK5.Concrete.col u) (V2.ZK5.Concrete.coeff u) -
        if V2.ZK3.Concrete.inactive (V2.ZK5.Concrete.coeff u).val then
          V2.ZK5.Concrete.unit (V2.ZK5.Concrete.col u) 1023 else 0) c (Payment.rowOrder r'.castSucc) =
      (V2.ZK5.Concrete.unit (V2.ZK5.Concrete.col u) (V2.ZK5.Concrete.coeff u) -
        if inactiveBoolNK (V2.ZK5.Concrete.coeff u).val then
          V2.ZK5.Concrete.unit (V2.ZK5.Concrete.col u) 1023 else 0) c (Payment.rowOrder r'.castSucc)
    simp only [Pi.sub_apply]
    split_ifs <;> simp [hu2]
  rw [V2.ZK3.Concrete.freeMap, V2.NKWallet.Mask.RealArithNK.freeMapNK,
    LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun u _ => by
    simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, hdir u]
    rfl

theorem arith_freeMapNK_eq_mask_freeMapNK (x : V M 8246) :
    V2.NKWallet.Arith.freeMapNK x = V2.NKWallet.Mask.RealArithNK.freeMapNK x := by
  funext c j
  let r := Payment.rowOrder.symm j
  have hj : j = Payment.rowOrder r := (Equiv.apply_symm_apply _ _).symm
  rw [hj]
  by_cases hr : r.val < 1023
  · let r' : Fin 1023 := ⟨r.val, hr⟩
    have hr_eq : r = r'.castSucc := Fin.ext rfl
    rw [hr_eq, V2.NKWallet.Arith.freeMapNK_lt1023]
    exact freeMap_eq_mask_lt1023 x c r'
  · have hlast : r = Fin.last 1023 := Fin.ext (by have := r.isLt; simp only [Fin.val_last]; omega)
    rw [hlast, V2.NKWallet.Arith.freeMapNK_last]
    have hbal := balancedFreeNK x
    unfold normalNK at hbal
    have hbal_c := congrFun hbal c
    simp only [V2.ZK5.Concrete.observe, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul,
      Pi.zero_apply, ite_mul, one_mul, zero_mul] at hbal_c
    let σ := Equiv.ofBijective Payment.swapDigits Payment.involution.bijective
    rw [← Equiv.sum_comp σ] at hbal_c
    have hrow : ∀ k : Fin 1024, Payment.number.symm (σ k) = Payment.rowOrder k := by
      intro k
      simp only [σ, Equiv.ofBijective_apply, Payment.rowOrder, Equiv.trans_apply,
        Payment.perm, Equiv.apply_symm_apply, Function.Involutive.coe_toPerm]
    simp only [hrow] at hbal_c
    change (∑ k : Fin 1024, if inactivePhysRowNK k then
      V2.NKWallet.Mask.RealArithNK.freeMapNK x c (Payment.rowOrder k) else 0) = 0 at hbal_c
    rw [Fin.sum_univ_castSucc] at hbal_c
    have hlast_in : inactivePhysRowNK (Fin.last 1023) = true := by decide
    simp only [hlast_in, ite_true] at hbal_c
    have hval := eq_neg_of_add_eq_zero_right hbal_c
    refine (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)).trans hval.symm
    have hi : V2.NKWallet.Arith.inactivePhysNK i.castSucc = inactivePhysRowNK i.castSucc :=
      (inactivePhysRowNK_eq_arith i.castSucc).symm
    rw [hi]
    split_ifs
    · exact freeMap_eq_mask_lt1023 x c i
    · rfl

#print axioms dirNK_eq_zero_of_constrained
#print axioms freeMapNK_eq_zero_of_constrained
#print axioms lanesNK_congr
#print axioms copyLaneNK_congr
#print axioms validityNK
#print axioms normalisedNK
#print axioms cleanRowsNK_eq_cleanNK
#print axioms arith_freeMapNK_eq_mask_freeMapNK
end V2.NKWallet.Join.Normal12NK
