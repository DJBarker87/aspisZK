import AspisRefusalTransportGeneric
import AspisRefusalTransportCircle
import QueryScanModelFailure
import AspisV8R19.OracleFiniteSupport
import ComposeInterface21P

/-! # Concrete Model Sampler Laws, Exhaustion Bounds, and `lazyMean` Transport Infrastructure

Connects the generic density/symmetry/exhaustion bounds in `AspisRefusalTransportGeneric`
to the LITERAL `pin3` model definitions in `replay-pin3-20261202`:
1. `semanticRankEquiv : State ≃ Fin (2^256)` matching `PVSim.Semantic.rank`.
2. Exact one-block density & expectation transport for:
   - `PVSim.Semantic.sample` → `QM31` (`≤ cQ_pin3 / P^4`),
   - `PVSim.Causal.ordinarySample5` → `WideE` (`≤ 257 / 2^256 = cE_pin3 / P^8`),
   - `PVSim.Causal.gammaSample5` → `WideE` (`≤ 257 / 2^256 = cE_pin3 / P^8`).
3. Exact 8-word extraction `stateWords32Equiv : State ≃ (Fin 8 → Fin (2^32))` matching both
   `PVSim.Causal.queryWords5` (18-bit words) and `PVSim.Prelude.candidate` (31-bit words).
4. Real 8-block query scan (`PVSim.Causal.scanPairs5`) bridged to:
   - `QueryScanModelFailure.exhaustion_bound` (`≤ 1 / 2^454`),
   - exact uniformity conditioned on non-exhaustion (`c = 1`, via `scanEmbed_transport_le`).
5. Real prelude rejection streams (`PVSim.Causal.streamCode`) bridged to `tapeStreamExhaust`:
   - `.maskExhausted` (`n = 21345`): `≤ 21345 / 2^496` (`≤ 34816 / 2^496`),
   - `.dExhausted` (`n = 4096`): `≤ 4096 / 2^496 = 1 / 2^484`.
6. General `lazyMean` transport, `TableBounded t S`, collision probability `≤ |S| / 2^256`,
   and outcome-equivalence invariance `lazyMean_outcome_eq_of_eval_eq`.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000

noncomputable section
open scoped BigOperators
open Finset

namespace AspisCPT.Samplers

local infix:25 " ≃ₑ " => _root_.Equiv

open FieldInstance54
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps AspisV8R19.OracleFiniteSupport
open AspisV8PairedCommitment
open PVSim.Prelude PVSim.Semantic PVSim.Causal
open ManySpend.Quick
open AspisCPT.Generic AspisCPT.Circle

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-! ## 1. `uMean` = `OracleResampling.mean` and `State ≃ Fin (2^256)` via `Semantic.rank` -/

theorem uMean_eq_oracleMean {α : Type*} [Fintype α] (f : α → ℚ) :
    uMean f = AspisV8R19.OracleResampling.mean f := rfl

private theorem filter_card_le_irrel {α : Type*} (s : Finset α) (p : α → Prop)
    {d₁ d₂ : DecidablePred p} {K : ℕ}
    (h : (@Finset.filter α p d₁ s).card ≤ K) :
    (@Finset.filter α p d₂ s).card ≤ K := by
  have heq : @Finset.filter α p d₂ s = @Finset.filter α p d₁ s :=
    @Finset.filter_congr_decidable α s p d₂ d₁
  rwa [heq]

private theorem filter_card_eq_irrel {α : Type*} (s : Finset α) (p : α → Prop)
    {d₁ d₂ : DecidablePred p} {K : ℕ}
    (h : (@Finset.filter α p d₁ s).card = K) :
    (@Finset.filter α p d₂ s).card = K := by
  have heq : @Finset.filter α p d₂ s = @Finset.filter α p d₁ s :=
    @Finset.filter_congr_decidable α s p d₂ d₁
  rwa [heq]

private theorem filter_univ_card_eq_card_subtype {α : Type*} [Fintype α] (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ Finset.univ).card =
      @Fintype.card {x : α // p x} (@Subtype.fintype α p d₂ _) := by
  rw [Fintype.card_subtype]
  exact congrArg Finset.card (@Finset.filter_congr_decidable α Finset.univ p d₁ d₂)

private theorem foldr_radix_lt {base : ℕ} (hb : 0 < base) :
    ∀ (k : ℕ) (d : ℕ → ℕ), (∀ i < k, d i < base) →
      (List.range k).foldr (fun i n => d i + base * n) 0 < base ^ k
  | 0, _, _ => by simp
  | k + 1, d, hd => by
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have h0 : d 0 < base := hd 0 (by omega)
    have htail : (List.range k).foldr (fun i n => d (i + 1) + base * n) 0 < base ^ k :=
      foldr_radix_lt hb k (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    have hpow : base ^ (k + 1) = base * base ^ k := pow_succ' base k
    rw [hpow]
    have h1 : base * ((List.range k).foldr (fun i n => d (i + 1) + base * n) 0 + 1) ≤ base * base ^ k :=
      Nat.mul_le_mul_left base htail
    linarith

private theorem foldr_radix_digit {base : ℕ} (hb : 0 < base) :
    ∀ (k : ℕ) (d : ℕ → ℕ), (∀ i < k, d i < base) →
      ∀ j < k, ((List.range k).foldr (fun i n => d i + base * n) 0 / base ^ j) % base = d j
  | 0, _, _, _, hj => by omega
  | k + 1, d, hd, j, hj => by
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have h0 : d 0 < base := hd 0 (by omega)
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ j' =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt h0, zero_add]
      exact foldr_radix_digit hb k (fun i => d (i + 1))
        (fun i hi => hd (i + 1) (by omega)) j' (by omega)

private theorem foldr_radix_reconstruct {base : ℕ} (hb : 0 < base) :
    ∀ (k r : ℕ), r < base ^ k →
      (List.range k).foldr (fun i n => (r / base ^ i) % base + base * n) 0 = r
  | 0, r, hr => by simp at hr ⊢; omega
  | k + 1, r, hr => by
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have hdiv_lt : r / base < base ^ k := by
      rw [Nat.div_lt_iff_lt_mul hb]
      simpa [pow_succ] using hr
    have hshift : ∀ i : ℕ, (r / base ^ (i + 1)) % base = ((r / base) / base ^ i) % base := by
      intro i; rw [pow_succ', Nat.div_div_eq_div_mul]
    have htail : (List.range k).foldr (fun i n => (r / base ^ (i + 1)) % base + base * n) 0 = r / base := by
      have := foldr_radix_reconstruct hb k (r / base) hdiv_lt
      simpa only [hshift] using this
    rw [htail, pow_zero, Nat.div_one, Nat.mod_add_div]

theorem semanticRank_lt (s : State) : PVSim.Semantic.rank s < 2 ^ 256 := by
  have hpow : (256 : ℕ) ^ 32 = 2 ^ 256 := by norm_num
  rw [← hpow]
  unfold PVSim.Semantic.rank
  exact foldr_radix_lt (by omega : 0 < 256) 32
    (fun i => (s ⟨i % 32, Nat.mod_lt _ (by omega)⟩).val)
    (fun i _ => (s ⟨i % 32, Nat.mod_lt _ (by omega)⟩).isLt)

/-- Canonical little-endian bijection `State ≃ₑ Fin (2^256)` whose forward map is `Semantic.rank`. -/
def semanticRankEquiv : State ≃ₑ Fin (2 ^ 256) where
  toFun s := ⟨PVSim.Semantic.rank s, semanticRank_lt s⟩
  invFun r := fun i => ⟨(r.val / 256 ^ i.val) % 256, Nat.mod_lt _ (by omega)⟩
  left_inv s := by
    funext i
    apply Fin.ext
    have h := foldr_radix_digit (by omega : 0 < 256) 32
      (fun j => (s ⟨j % 32, Nat.mod_lt _ (by omega)⟩).val)
      (fun j _ => (s ⟨j % 32, Nat.mod_lt _ (by omega)⟩).isLt) i.val i.isLt
    change (PVSim.Semantic.rank s / 256 ^ i.val) % 256 = (s i).val
    unfold PVSim.Semantic.rank
    rw [h]
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  right_inv r := by
    apply Fin.ext
    have hpow : (256 : ℕ) ^ 32 = 2 ^ 256 := by norm_num
    change (List.range 32).foldr (fun i n =>
      (r.val / 256 ^ (i % 32)) % 256 + 256 * n) 0 = r.val
    have hfold : ∀ l : List ℕ, (∀ x ∈ l, x < 32) →
        l.foldr (fun i n => (r.val / 256 ^ (i % 32)) % 256 + 256 * n) 0 =
        l.foldr (fun i n => (r.val / 256 ^ i) % 256 + 256 * n) 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.foldr_cons]
        have ha : a < 32 := hl a (List.mem_cons_self ..)
        rw [Nat.mod_eq_of_lt ha, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    rw [hfold (List.range 32) (fun x hx => List.mem_range.mp hx)]
    exact foldr_radix_reconstruct (by omega : 0 < 256) 32 r.val (by rw [hpow]; exact r.isLt)

theorem state_card : Fintype.card State = 2 ^ 256 := by
  rw [Fintype.card_congr semanticRankEquiv, Fintype.card_fin]

/-! ## 2. Exact One-Block Density & Transport for `Semantic.sample`, `ordinarySample5`, `gammaSample5` -/

private def radixFinEquiv (base : ℕ) (hb : 0 < base) : ∀ (k : ℕ), (Fin k → Fin base) ≃ₑ Fin (base ^ k)
  | 0 =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun d => funext (fun i => Fin.elim0 i)
      right_inv := fun r => Fin.ext (by have := r.isLt; simp at this ⊢; omega) }
  | m + 1 =>
    { toFun := fun d => ⟨(List.range (m + 1)).foldr
          (fun i n => (d ⟨i % (m + 1), Nat.mod_lt _ (by omega)⟩).val + base * n) 0,
        foldr_radix_lt hb (m + 1)
          (fun i => (d ⟨i % (m + 1), Nat.mod_lt _ (by omega)⟩).val)
          (fun i _ => (d ⟨i % (m + 1), Nat.mod_lt _ (by omega)⟩).isLt)⟩
      invFun := fun r i => ⟨(r.val / base ^ i.val) % base, Nat.mod_lt _ hb⟩
      left_inv := fun d => by
        funext i
        apply Fin.ext
        have h := foldr_radix_digit hb (m + 1)
          (fun j => (d ⟨j % (m + 1), Nat.mod_lt _ (by omega)⟩).val)
          (fun j _ => (d ⟨j % (m + 1), Nat.mod_lt _ (by omega)⟩).isLt) i.val i.isLt
        change ((List.range (m + 1)).foldr _ 0 / base ^ i.val) % base = (d i).val
        rw [h]
        congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
      right_inv := fun r => by
        apply Fin.ext
        change (List.range (m + 1)).foldr (fun i n =>
          (r.val / base ^ (i % (m + 1))) % base + base * n) 0 = r.val
        have hfold : ∀ l : List ℕ, (∀ x ∈ l, x < m + 1) →
            l.foldr (fun i n => (r.val / base ^ (i % (m + 1))) % base + base * n) 0 =
            l.foldr (fun i n => (r.val / base ^ i) % base + base * n) 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a l ih =>
            simp only [List.foldr_cons]
            have ha : a < m + 1 := hl a (List.mem_cons_self ..)
            rw [Nat.mod_eq_of_lt ha, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        rw [hfold (List.range (m + 1)) (fun x hx => List.mem_range.mp hx)]
        exact foldr_radix_reconstruct hb (m + 1) r.val r.isLt }

private theorem radix_digits_mod (base k : ℕ) (r : ℕ) (i : Fin k) :
    ((r % base ^ k) / base ^ i.val) % base = (r / base ^ i.val) % base := by
  have hpow : base ^ k = base ^ i.val * (base * base ^ (k - 1 - i.val)) := by
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  have h1 : (r % (base ^ i.val * (base * base ^ (k - 1 - i.val)))) / base ^ i.val =
      (r / base ^ i.val) % (base * base ^ (k - 1 - i.val)) := by
    rw [Nat.mod_mul_right_div_self]
  rw [hpow, h1, Nat.mod_mul_right_mod]

/-- `Semantic.sample s` equals reducing `semanticRankEquiv s` modulo `P^4` and reading base-`P` digits. -/
theorem semanticSample_eq_radix (s : State) :
    PVSim.Semantic.sample s =
      (radixFinEquiv P (by unfold P; omega) 4).symm
        ⟨(semanticRankEquiv s).val % P ^ 4, Nat.mod_lt _ (by unfold P; positivity)⟩ := by
  funext i
  apply Fin.ext
  change (PVSim.Semantic.rank s / P ^ i.val) % P = ((PVSim.Semantic.rank s % P ^ 4) / P ^ i.val) % P
  exact (radix_digits_mod P 4 (PVSim.Semantic.rank s) i).symm

/-- `ordinarySample5 s` equals reducing `semanticRankEquiv s` modulo `P^8` and reading base-`P` digits. -/
theorem ordinarySample5_eq_radix (s : State) :
    ordinarySample5 s =
      (radixFinEquiv P (by unfold P; omega) 8).symm
        ⟨(semanticRankEquiv s).val % P ^ 8, Nat.mod_lt _ (by unfold P; positivity)⟩ := by
  funext i
  apply Fin.ext
  change (PVSim.Semantic.rank s / P ^ i.val) % P = ((PVSim.Semantic.rank s % P ^ 8) / P ^ i.val) % P
  exact (radix_digits_mod P 8 (PVSim.Semantic.rank s) i).symm

/-- `gammaSample5 s` equals `(semanticRankEquiv s % (P^8 - 1)) + 1` in base-`P` digits. -/
theorem gammaSample5_eq_radix (s : State) :
    gammaSample5 s =
      (radixFinEquiv P (by unfold P; omega) 8).symm
        ⟨(semanticRankEquiv s).val % (P ^ 8 - 1) + 1, by
          have h := Nat.mod_lt (semanticRankEquiv s).val (show 0 < P ^ 8 - 1 by unfold P; norm_num)
          omega⟩ := by
  funext i; apply Fin.ext; rfl

theorem qm31_sample_fiber_le (q : QM31) :
    (Finset.univ.filter (fun s : State => realRep (PVSim.Semantic.sample s) = q)).card ≤
      2 ^ 256 / P ^ 4 + 1 := by
  let eQ : Fin (P ^ 4) ≃ₑ QM31 := (radixFinEquiv P (by unfold P; omega) 4).symm.trans realRep
  have hiff : ∀ s : State, realRep (PVSim.Semantic.sample s) = q ↔
      (semanticRankEquiv s).val % P ^ 4 = (eQ.symm q).val := by
    intro s
    rw [semanticSample_eq_radix]
    change eQ ⟨(semanticRankEquiv s).val % P ^ 4, _⟩ = q ↔ _
    rw [← Equiv.eq_symm_apply, Fin.ext_iff]
  have hbij : (Finset.univ.filter (fun s : State => realRep (PVSim.Semantic.sample s) = q)).card =
      (Finset.univ.filter (fun x : Fin (2 ^ 256) => x.val % P ^ 4 = (eQ.symm q).val)).card := by
    refine Finset.card_bij (fun s _ => semanticRankEquiv s) ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact (hiff s).mp hs
    · intro a _ b _ h; exact semanticRankEquiv.injective h
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨semanticRankEquiv.symm x, ?_, semanticRankEquiv.apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hiff, semanticRankEquiv.apply_symm_apply]
      exact hx
  rw [hbij]
  exact mod_fiber_card_le (2 ^ 256) (P ^ 4) (by unfold P; positivity) (eQ.symm q)

/-- One-block expectation transport for `PVSim.Semantic.sample` → `QM31`. -/
theorem qm31_sample_transport (g : QM31 → ℚ) (hg : ∀ q, 0 ≤ g q) :
    uMean (fun s : State => g (realRep (PVSim.Semantic.sample s))) ≤ cQ_pin3 * uMean g := by
  have h := uMean_comp_le_of_fiber_card (fun s : State => realRep (PVSim.Semantic.sample s))
    (2 ^ 256 / P ^ 4 + 1) (fun q => filter_card_le_irrel Finset.univ _ (qm31_sample_fiber_le q)) g hg
  have hc : (((Fintype.card QM31 : ℚ) * ((2 ^ 256 / P ^ 4 + 1 : ℕ) : ℚ)) /
      (Fintype.card State : ℚ)) = cQ_pin3 := by
    rw [qm31_card, state_card]
    unfold cQ_pin3 P_pin3 P
    rfl
  rwa [hc] at h

theorem ordinary_sample_fiber_le (e : WideE) :
    (Finset.univ.filter (fun s : State => PTOP.Satisfier.ext (ordinarySample5 s) = e)).card ≤ 257 := by
  let eE : Fin (P ^ 8) ≃ₑ WideE := (radixFinEquiv P (by unfold P; omega) 8).symm.trans PTOP.Satisfier.ext
  have hiff : ∀ s : State, PTOP.Satisfier.ext (ordinarySample5 s) = e ↔
      (semanticRankEquiv s).val % P ^ 8 = (eE.symm e).val := by
    intro s
    rw [ordinarySample5_eq_radix]
    change eE ⟨(semanticRankEquiv s).val % P ^ 8, _⟩ = e ↔ _
    rw [← Equiv.eq_symm_apply, Fin.ext_iff]
  have hbij : (Finset.univ.filter (fun s : State => PTOP.Satisfier.ext (ordinarySample5 s) = e)).card =
      (Finset.univ.filter (fun x : Fin (2 ^ 256) => x.val % P ^ 8 = (eE.symm e).val)).card := by
    refine Finset.card_bij (fun s _ => semanticRankEquiv s) ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact (hiff s).mp hs
    · intro a _ b _ h; exact semanticRankEquiv.injective h
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨semanticRankEquiv.symm x, ?_, semanticRankEquiv.apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hiff, semanticRankEquiv.apply_symm_apply]
      exact hx
  rw [hbij]
  have hmod := mod_fiber_card_le (2 ^ 256) (P ^ 8) (by unfold P; positivity) (eE.symm e)
  have hdiv : 2 ^ 256 / P ^ 8 = 256 := div_256_P8
  omega

/-- One-block expectation transport for `ordinarySample5` → `WideE` (`≤ (257 * P^8 / 2^256) * uMean g`). -/
theorem ordinary_sample_transport (g : WideE → ℚ) (hg : ∀ e, 0 ≤ g e) :
    uMean (fun s : State => g (PTOP.Satisfier.ext (ordinarySample5 s))) ≤ cE_pin3 * uMean g := by
  have h := uMean_comp_le_of_fiber_card (fun s : State => PTOP.Satisfier.ext (ordinarySample5 s))
    257 (fun e => filter_card_le_irrel Finset.univ _ (ordinary_sample_fiber_le e)) g hg
  have hc : (((Fintype.card WideE : ℚ) * (257 : ℚ)) / (Fintype.card State : ℚ)) = cE_pin3 := by
    rw [wide_card, state_card]
    unfold cE_pin3 P_pin3 P
    ring
  simpa only [Nat.cast_ofNat, hc] using h

theorem gamma_sample_fiber_le (e : WideE) :
    (Finset.univ.filter (fun s : State => PTOP.Satisfier.ext (gammaSample5 s) = e)).card ≤ 257 := by
  let eE : Fin (P ^ 8) ≃ₑ WideE := (radixFinEquiv P (by unfold P; omega) 8).symm.trans PTOP.Satisfier.ext
  by_cases h0 : (eE.symm e).val = 0
  · have hemp : Finset.univ.filter (fun s : State => PTOP.Satisfier.ext (gammaSample5 s) = e) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hs
      rw [gammaSample5_eq_radix] at hs
      change eE ⟨(semanticRankEquiv s).val % (P ^ 8 - 1) + 1, _⟩ = e at hs
      have hv := congrArg Fin.val ((Equiv.eq_symm_apply eE).mpr hs)
      dsimp only at hv
      omega
    rw [hemp, Finset.card_empty]; omega
  · let y : Fin (P ^ 8 - 1) := ⟨(eE.symm e).val - 1, by have := (eE.symm e).isLt; omega⟩
    have hiff : ∀ s : State, PTOP.Satisfier.ext (gammaSample5 s) = e ↔
        (semanticRankEquiv s).val % (P ^ 8 - 1) = y.val := by
      intro s
      rw [gammaSample5_eq_radix]
      change eE ⟨(semanticRankEquiv s).val % (P ^ 8 - 1) + 1, _⟩ = e ↔ _
      rw [← Equiv.eq_symm_apply, Fin.ext_iff]
      dsimp only [y]; omega
    have hbij : (Finset.univ.filter (fun s : State => PTOP.Satisfier.ext (gammaSample5 s) = e)).card =
        (Finset.univ.filter (fun x : Fin (2 ^ 256) => x.val % (P ^ 8 - 1) = y.val)).card := by
      refine Finset.card_bij (fun s _ => semanticRankEquiv s) ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact (hiff s).mp hs
      · intro a _ b _ h; exact semanticRankEquiv.injective h
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨semanticRankEquiv.symm x, ?_, semanticRankEquiv.apply_symm_apply x⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hiff, semanticRankEquiv.apply_symm_apply]
        exact hx
    rw [hbij]
    have hmod := mod_fiber_card_le (2 ^ 256) (P ^ 8 - 1) (by unfold P; norm_num) y
    have hdiv : 2 ^ 256 / (P ^ 8 - 1) = 256 := div_256_P8_sub_one
    omega

/-- One-block expectation transport for `gammaSample5` → `WideE` (`≤ (257 * P^8 / 2^256) * uMean g`). -/
theorem gamma_sample_transport (g : WideE → ℚ) (hg : ∀ e, 0 ≤ g e) :
    uMean (fun s : State => g (PTOP.Satisfier.ext (gammaSample5 s))) ≤ cE_pin3 * uMean g := by
  have h := uMean_comp_le_of_fiber_card (fun s : State => PTOP.Satisfier.ext (gammaSample5 s))
    257 (fun e => filter_card_le_irrel Finset.univ _ (gamma_sample_fiber_le e)) g hg
  have hc : (((Fintype.card WideE : ℚ) * (257 : ℚ)) / (Fintype.card State : ℚ)) = cE_pin3 := by
    rw [wide_card, state_card]
    unfold cE_pin3 P_pin3 P
    ring
  simpa only [Nat.cast_ofNat, hc] using h

/-! ## 3. Exact 8-Word Extraction from `State` (18-bit Query Words and 31-bit Prelude Words) -/

/-- Exact bijection splitting a 32-byte `State` into eight 32-bit little-endian words. -/
def stateWords32Equiv : State ≃ₑ (Fin 8 → Fin (2 ^ 32)) :=
  semanticRankEquiv.trans
    ((finCongr (by norm_num : 2 ^ 256 = (2 ^ 32) ^ 8)).trans
      (radixFinEquiv (2 ^ 32) (by positivity) 8).symm)

theorem stateWords32Equiv_val (s : State) (i : Fin 8) :
    (stateWords32Equiv s i).val = (PVSim.Semantic.rank s / 2 ^ (32 * i.val)) % 2 ^ 32 := by
  change (PVSim.Semantic.rank s / (2 ^ 32) ^ i.val) % 2 ^ 32 = _
  rw [← pow_mul]

/-- The 8 18-bit words extracted from one `State` block (`queryWords5`). -/
def stateWords18 (s : State) : Fin 8 → Fin (4 * 65536) :=
  fun i => ⟨(stateWords32Equiv s i).val % (4 * 65536), Nat.mod_lt _ (by omega)⟩

theorem queryWords5_eq_ofFn (s : State) :
    queryWords5 s = List.ofFn (fun i : Fin 8 => (stateWords18 s i).val) := by
  apply List.ext_getElem
  · simp [queryWords5]
  · intro i h1 h2
    simp only [queryWords5, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      stateWords18, stateWords32Equiv_val]
    have hdiv : (4 * 65536 : ℕ) = 2 ^ 18 := by norm_num
    have hdvd : (2 ^ 18 : ℕ) ∣ 2 ^ 32 := ⟨2 ^ 14, by norm_num⟩
    rw [hdiv, Nat.mod_mod_of_dvd _ hdvd]

/-- Exact uniform pushforward of 8 independent 18-bit words from a uniform 256-bit `State`. -/
theorem uMean_stateWords18 (f : (Fin 8 → Fin (4 * 65536)) → ℚ) :
    uMean (fun s : State => f (stateWords18 s)) = uMean f := by
  let proj : (Fin 8 → Fin (2 ^ 32)) → (Fin 8 → Fin (4 * 65536)) :=
    fun w i => ⟨(w i).val % (4 * 65536), Nat.mod_lt _ (by omega)⟩
  have hcomp : (fun s : State => f (stateWords18 s)) =
      fun s => f (proj (stateWords32Equiv s)) := rfl
  rw [hcomp, uMean_equiv stateWords32Equiv (fun w => f (proj w))]
  refine uMean_comp_eq_of_regular proj ((2 ^ 14) ^ 8) (fun y => ?_) ?_ f
  · refine filter_card_eq_irrel Finset.univ (fun w : Fin 8 → Fin (2 ^ 32) => proj w = y)
      (d₁ := fun w => inferInstance) ?_
    have hpi : Finset.univ.filter (fun w : Fin 8 → Fin (2 ^ 32) => proj w = y) =
        Fintype.piFinset (fun i : Fin 8 =>
          Finset.univ.filter (fun x : Fin (2 ^ 32) => x.val % (4 * 65536) = (y i).val)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        funext_iff, Fin.ext_iff, proj]
    rw [hpi, Fintype.card_piFinset]
    have hfactor : ∀ i : Fin 8,
        (Finset.univ.filter (fun x : Fin (2 ^ 32) => x.val % (4 * 65536) = (y i).val)).card = 2 ^ 14 := by
      intro i
      have hmul : 2 ^ 32 = 2 ^ 14 * (4 * 65536) := by norm_num
      let e := finCongr hmul
      have hbij : (Finset.univ.filter (fun x : Fin (2 ^ 32) => x.val % (4 * 65536) = (y i).val)).card =
          (Finset.univ.filter (fun x : Fin (2 ^ 14 * (4 * 65536)) => x.val % (4 * 65536) = (y i).val)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx; simpa [e] using hx
        · intro a _ b _ h; exact e.injective h
        · intro x hx; refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩; simpa [e] using hx
      rw [hbij]
      exact mod_exact_uniform_card (2 ^ 14) (4 * 65536) (by omega) (y i)
    simp_rw [hfactor]
    simp
  · simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    norm_num

/-- The 8 31-bit words extracted from one `State` block (`PVSim.Prelude.candidate`). -/
def stateWords31 (s : State) : Fin 8 → Fin (2 ^ 31) :=
  fun i => ⟨(stateWords32Equiv s i).val % 2 ^ 31, Nat.mod_lt _ (by positivity)⟩

theorem stateWords32_eq_littleWord (s : State) (i : Fin 8) :
    (stateWords32Equiv s i).val = PVSim.Prelude.littleWord s i.val := by
  have hi := i.isLt
  have hbyte : ∀ k : Fin 4,
      ((PVSim.Semantic.rank s / 2 ^ (32 * i.val)) % 2 ^ 32 / 256 ^ k.val) % 256 =
      PVSim.Prelude.byteAt s (4 * i.val + k.val) := by
    intro k
    have hk := k.isLt
    have hpow2 : (2 ^ 32 : ℕ) = 256 ^ 4 := by norm_num
    rw [hpow2, radix_digits_mod 256 4]
    have hdiv : 2 ^ (32 * i.val) * 256 ^ k.val = 256 ^ (4 * i.val + k.val) := by
      have h1 : 2 ^ (32 * i.val) = (2 ^ 8) ^ (4 * i.val) := by rw [← pow_mul]; congr 1; omega
      have h2 : (2 ^ 8 : ℕ) = 256 := by norm_num
      rw [h1, h2, ← pow_add]
    rw [Nat.div_div_eq_div_mul, hdiv]
    have hidx : 4 * i.val + k.val < 32 := by omega
    have hdig := foldr_radix_digit (by omega : 0 < 256) 32
      (fun j => (s ⟨j % 32, Nat.mod_lt _ (by omega)⟩).val)
      (fun j _ => (s ⟨j % 32, Nat.mod_lt _ (by omega)⟩).isLt) (4 * i.val + k.val) hidx
    change (PVSim.Semantic.rank s / 256 ^ (4 * i.val + k.val)) % 256 = _
    unfold PVSim.Semantic.rank PVSim.Prelude.byteAt
    exact hdig
  have hrec := foldr_radix_reconstruct (by omega : 0 < 256) 4
    ((PVSim.Semantic.rank s / 2 ^ (32 * i.val)) % 2 ^ 32)
    (by have := Nat.mod_lt (PVSim.Semantic.rank s / 2 ^ (32 * i.val)) (show 0 < 2 ^ 32 by positivity); omega)
  rw [stateWords32Equiv_val, ← hrec]
  have h0 := hbyte ⟨0, by omega⟩
  have h1 := hbyte ⟨1, by omega⟩
  have h2 := hbyte ⟨2, by omega⟩
  have h3 := hbyte ⟨3, by omega⟩
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldr_cons, List.foldr_nil] at hrec ⊢
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]
  unfold PVSim.Prelude.littleWord
  ring

theorem candidate_eq_stateWords31 (s : State) (i : Fin 8) :
    PVSim.Prelude.candidate s i.val = (stateWords31 s i).val := by
  dsimp only [PVSim.Prelude.candidate, stateWords31]
  rw [stateWords32_eq_littleWord]

theorem uMean_stateWords31 (f : (Fin 8 → Fin (2 ^ 31)) → ℚ) :
    uMean (fun s : State => f (stateWords31 s)) = uMean f := by
  let proj : (Fin 8 → Fin (2 ^ 32)) → (Fin 8 → Fin (2 ^ 31)) :=
    fun w i => ⟨(w i).val % 2 ^ 31, Nat.mod_lt _ (by positivity)⟩
  have hcomp : (fun s : State => f (stateWords31 s)) =
      fun s => f (proj (stateWords32Equiv s)) := rfl
  rw [hcomp, uMean_equiv stateWords32Equiv (fun w => f (proj w))]
  refine uMean_comp_eq_of_regular proj (2 ^ 8) (fun y => ?_) ?_ f
  · refine filter_card_eq_irrel Finset.univ (fun w : Fin 8 → Fin (2 ^ 32) => proj w = y)
      (d₁ := fun w => inferInstance) ?_
    have hpi : Finset.univ.filter (fun w : Fin 8 → Fin (2 ^ 32) => proj w = y) =
        Fintype.piFinset (fun i : Fin 8 =>
          Finset.univ.filter (fun x : Fin (2 ^ 32) => x.val % 2 ^ 31 = (y i).val)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        funext_iff, Fin.ext_iff, proj]
    rw [hpi, Fintype.card_piFinset]
    have hfactor : ∀ i : Fin 8,
        (Finset.univ.filter (fun x : Fin (2 ^ 32) => x.val % 2 ^ 31 = (y i).val)).card = 2 := by
      intro i
      have hmul : 2 ^ 32 = 2 * 2 ^ 31 := by norm_num
      let e := finCongr hmul
      have hbij : (Finset.univ.filter (fun x : Fin (2 ^ 32) => x.val % 2 ^ 31 = (y i).val)).card =
          (Finset.univ.filter (fun x : Fin (2 * 2 ^ 31) => x.val % 2 ^ 31 = (y i).val)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx; simpa [e] using hx
        · intro a _ b _ h; exact e.injective h
        · intro x hx; refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩; simpa [e] using hx
      rw [hbij]
      exact mod_exact_uniform_card 2 (2 ^ 31) (by positivity) (y i)
    simp_rw [hfactor]
    simp
  · simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    norm_num

/-! ## 4. Real 8-Block Query Scan (`scanPairs5` vs `QueryScanModelFailure` and `scanEmbed`) -/

/-- Flatten 8 `State` squeeze blocks into 64 18-bit words in `Fin (4 * 65536)`. -/
def words64OfBlocks (bs : Fin 8 → State) : Fin 64 → Fin (4 * 65536) :=
  fun k => stateWords18 (bs ⟨k.val / 8, by omega⟩) ⟨k.val % 8, by omega⟩

theorem uMean_words64OfBlocks (f : (Fin 64 → Fin (4 * 65536)) → ℚ) :
    uMean (fun bs : Fin 8 → State => f (words64OfBlocks bs)) = uMean f := by
  let split64 : (Fin 8 → (Fin 8 → Fin (4 * 65536))) ≃ₑ (Fin 64 → Fin (4 * 65536)) :=
    { toFun := fun g k => g ⟨k.val / 8, by omega⟩ ⟨k.val % 8, by omega⟩
      invFun := fun w i j => w ⟨8 * i.val + j.val, by omega⟩
      left_inv := fun g => by
        funext i j
        have hd : (8 * i.val + j.val) / 8 = i.val := by omega
        have hm : (8 * i.val + j.val) % 8 = j.val := by omega
        simp [hd, hm]
      right_inv := fun w => by
        funext k; exact congrArg w (Fin.ext (by dsimp only; omega)) }
  have hpush : ∀ (m : ℕ) (g : (Fin m → Fin 8 → Fin (4 * 65536)) → ℚ),
      uMean (fun bs : Fin m → State => g (fun i => stateWords18 (bs i))) = uMean g := by
    intro m
    induction m with
    | zero =>
      intro g
      haveI : Unique (Fin 0 → State) := inferInstance
      haveI : Unique (Fin 0 → Fin 8 → Fin (4 * 65536)) := inferInstance
      have h0 : ∀ bs : Fin 0 → State, g (fun i => stateWords18 (bs i)) = g default :=
        fun _ => congrArg g (Subsingleton.elim _ _)
      have h1 : ∀ w : Fin 0 → Fin 8 → Fin (4 * 65536), g w = g default :=
        fun _ => congrArg g (Subsingleton.elim _ _)
      rw [uMean_congr h0, uMean_congr h1, uMean_const, uMean_const]
    | succ m ih =>
      intro g
      let eS : (State × (Fin m → State)) ≃ₑ (Fin (m + 1) → State) :=
        { toFun := fun p => Fin.cases p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨a, b⟩ => by apply Prod.ext; simp; funext i; simp
          right_inv := fun f => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      let eW : ((Fin 8 → Fin (4 * 65536)) × (Fin m → Fin 8 → Fin (4 * 65536))) ≃ₑ
          (Fin (m + 1) → Fin 8 → Fin (4 * 65536)) :=
        { toFun := fun p => Fin.cases p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨a, b⟩ => by apply Prod.ext; simp; funext i; simp
          right_inv := fun f => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← uMean_equiv eS]
      rw [uMean_prod (fun s rest => g (fun i => stateWords18 (eS (s, rest) i)))]
      have hstep : ∀ s : State,
          uMean (fun rest : Fin m → State => g (fun i => stateWords18 (eS (s, rest) i))) =
          uMean (fun restW : Fin m → Fin 8 → Fin (4 * 65536) =>
            g (eW (stateWords18 s, restW))) := by
        intro s
        have heq : ∀ rest : Fin m → State,
            (fun i => stateWords18 (eS (s, rest) i)) =
            eW (stateWords18 s, fun j => stateWords18 (rest j)) := by
          intro rest; funext i; refine Fin.cases ?_ ?_ i <;> simp [eS, eW]
        simp_rw [heq]
        exact ih (fun restW => g (eW (stateWords18 s, restW)))
      rw [uMean_congr hstep, uMean_stateWords18 (fun w0 => uMean (fun restW => g (eW (w0, restW)))),
          ← uMean_prod]
      exact uMean_equiv eW g
  have h0 := hpush 8 (fun g => f (split64 g))
  rw [uMean_equiv split64 f] at h0
  exact h0

theorem scanWords5_fst_eq_scanDistinct (ws acc : List ℕ) :
    (scanWords5 ws acc).1 = scanDistinct 22 ws acc := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    unfold scanWords5 scanDistinct
    split_ifs with hlen hmem
    · rfl
    · exact ih acc
    · exact ih (acc ++ [w])

theorem scanWords5_snd_imp_len22 (ws acc : List ℕ) (h : (scanWords5 ws acc).2 = true) :
    (scanWords5 ws acc).1.length = 22 := by
  induction ws generalizing acc with
  | nil => simp [scanWords5] at h
  | cons w ws ih =>
    unfold scanWords5 at h ⊢
    split_ifs at h ⊢ with hlen hmem
    · exact hlen
    · exact ih _ h
    · exact ih _ h

theorem scanDistinct_append (m : ℕ) (ws₁ ws₂ acc : List ℕ) :
    scanDistinct m (ws₁ ++ ws₂) acc = scanDistinct m ws₂ (scanDistinct m ws₁ acc) := by
  induction ws₁ generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.cons_append, scanDistinct]
    split_ifs with hlen hmem
    · clear ih
      induction ws₂ with
      | nil => rfl
      | cons u us ih2 => simp [scanDistinct, hlen]
    · exact ih _
    · exact ih _

theorem scanDistinct_of_len_eq (m : ℕ) (ws acc : List ℕ) (h : acc.length = m) :
    scanDistinct m ws acc = acc := by
  cases ws with
  | nil => rfl
  | cons w ws => simp [scanDistinct, h]

/-- `scanPairs5` produces the EXACT same position list as `scanDistinct 22` over the
concatenated `queryWords5` of all blocks (and exhausts iff length `< 22`). -/
theorem scanPairs5_positions_eq (ps : List Pair5) (acc : List ℕ) (last : State) :
    (match scanPairs5 ps acc last with
     | .accepted pos _ => pos
     | .exhausted pos => pos) =
      scanDistinct 22 (ps.flatMap (fun p => queryWords5 p.squeezed)) acc ∧
    ((match scanPairs5 ps acc last with | .accepted _ _ => true | .exhausted _ => false) = true ↔
      (scanDistinct 22 (ps.flatMap (fun p => queryWords5 p.squeezed)) acc).length = 22) := by
  induction ps generalizing acc last with
  | nil =>
    simp only [scanPairs5, List.flatMap_nil, scanDistinct]
    split_ifs with hlen <;> simp [hlen]
  | cons p ps ih =>
    simp only [scanPairs5, List.flatMap_cons, scanDistinct_append]
    have hfst := scanWords5_fst_eq_scanDistinct (queryWords5 p.squeezed) acc
    split_ifs with hstop
    · have h22 : (scanDistinct 22 (queryWords5 p.squeezed) acc).length = 22 := by
        rw [← hfst]; exact scanWords5_snd_imp_len22 _ _ hstop
      rw [scanDistinct_of_len_eq 22 _ _ h22]
      exact ⟨hfst, by simp [h22]⟩
    · rw [hfst]
      exact ih (scanDistinct 22 (queryWords5 p.squeezed) acc) p.advanced

theorem flatMap_queryWords5_eq (ps : List Pair5) (hps : ps.length = 8)
    (bs : Fin 8 → State) (hbs : ∀ j : Fin 8, (ps[j.val]'(by omega)).squeezed = bs j) :
    ps.flatMap (fun p => queryWords5 p.squeezed) =
      (List.ofFn (words64OfBlocks bs)).map Fin.val := by
  have hps_eq : ps.map (fun p => p.squeezed) = List.ofFn bs := by
    apply List.ext_getElem
    · simp [hps]
    · intro i h1 h2
      have hi : i < 8 := by simp [hps] at h1; exact h1
      simp only [List.getElem_map, List.getElem_ofFn]
      exact hbs ⟨i, hi⟩
  have hflat : ps.flatMap (fun p => queryWords5 p.squeezed) =
      (List.ofFn bs).flatMap queryWords5 := by
    rw [← hps_eq, List.flatMap_map]
  rw [hflat]
  apply List.ext_getElem
  · simp [List.length_flatMap, queryWords5]
  · intro k h1 h2
    have hk : k < 64 := by simp at h2; exact h2
    simp only [List.getElem_map, List.getElem_ofFn, words64OfBlocks]
    have hlen8 : ∀ s : State, (queryWords5 s).length = 8 := fun s => by simp [queryWords5]
    have hget : ∀ (L : List State) (k : ℕ) (hk : k < L.length * 8),
        (L.flatMap queryWords5)[k]'(by
          have : (L.flatMap queryWords5).length = L.length * 8 := by
            induction L with
            | nil => simp
            | cons a l ihl => simp [List.flatMap_cons, hlen8, ihl]; omega
          omega) =
        (queryWords5 (L[k / 8]'(by omega)))[k % 8]'(by rw [hlen8]; omega) := by
      intro L
      induction L with
      | nil => intro k hk; simp at hk
      | cons a l ihl =>
        intro k hk
        simp only [List.flatMap_cons]
        by_cases hlt : k < 8
        · rw [List.getElem_append_left (by rw [hlen8]; exact hlt)]
          have hd : k / 8 = 0 := Nat.div_eq_of_lt hlt
          have hm : k % 8 = k := Nat.mod_eq_of_lt hlt
          simp [hd, hm]
        · rw [List.getElem_append_right (by rw [hlen8]; omega)]
          have hsub : k - (queryWords5 a).length = k - 8 := by rw [hlen8]
          have hidx : k / 8 = (k - 8) / 8 + 1 := by omega
          have hmod : (k - 8) % 8 = k % 8 := by omega
          have hrec := ihl (k - 8) (by simp at hk; omega)
          simp only [hsub, hrec, hidx, List.getElem_cons_succ, hmod]
    have hres := hget (List.ofFn bs) k (by simpa using hk)
    rw [hres]
    simp only [List.getElem_ofFn, queryWords5_eq_ofFn]

/-- Connect `scanDistinct 22` on `Fin.val`-mapped words to `AspisV8R19.Q22WordScan.scan`. -/
theorem scanModel_eq_scanDistinct (ws : List ℕ) (acc : List ℕ) (draws : ℕ)
    (hbudget : draws + ws.length ≤ 64) :
    (AspisV8R19.Q22WordScan.scan ⟨acc, draws⟩ ws).1.accepted = scanDistinct 22 ws acc := by
  induction ws generalizing acc draws with
  | nil => rfl
  | cons w ws ih =>
    unfold AspisV8R19.Q22WordScan.scan scanDistinct
    simp only [List.length_cons] at hbudget
    have hdne : draws ≠ 64 := by omega
    by_cases h22 : acc.length = 22
    · simp [h22]
    · simp only [h22, hdne, or_self, ↓reduceIte]
      by_cases hmem : w ∈ acc
      · have hkeep : AspisV8R19.Q22WordScan.keep acc w = acc := by
          unfold AspisV8R19.Q22WordScan.keep; simp [hmem]
        simp only [hmem, ↓reduceIte, hkeep]
        exact ih acc (draws + 1) (by omega)
      · have hkeep : AspisV8R19.Q22WordScan.keep acc w = acc ++ [w] := by
          unfold AspisV8R19.Q22WordScan.keep; simp [hmem]
        simp only [hmem, ↓reduceIte, hkeep]
        exact ih (acc ++ [w]) (draws + 1) (by omega)

/-- Exact connection to `AspisR1.QueryScanModelFailure.exhaustion_bound`:
over 8 uniform 256-bit blocks, `scanPairs5` exhausts with probability `≤ 1 / 2^454`. -/
theorem queryScan_exhaustion_bound_blocks :
    uMean (fun bs : Fin 8 → State =>
      ind (scanEmbed (m := 22) (words64OfBlocks bs) = none)) ≤ 1 / (2 : ℚ) ^ 454 := by
  rw [uMean_words64OfBlocks (fun w => ind (scanEmbed (m := 22) w = none))]
  let e18 : (Fin 64 → Fin (4 * 65536)) ≃ₑ (Fin 64 → Fin (2 ^ 18)) :=
    Equiv.arrowCongr (Equiv.refl _) (finCongr (by norm_num))
  rw [← uMean_equiv e18.symm]
  have hiff : ∀ w : Fin 64 → Fin (2 ^ 18),
      scanEmbed (m := 22) (e18.symm w) = none ↔ AspisR1.QueryScanModelFailure.fails w := by
    intro w
    unfold scanEmbed AspisR1.QueryScanModelFailure.fails AspisR1.QueryScanModelFailure.words
      AspisR1.QueryScanModelFailure.initial
    dsimp only
    have hscan := scanModel_eq_scanDistinct (List.ofFn (fun i => (w i).val)) [] 0 (by simp)
    rw [hscan]
    have hmap : (scanDistinct 22 (List.ofFn (e18.symm w)) []).map Fin.val =
        scanDistinct 22 (List.ofFn (fun i => (w i).val)) [] := by
      have hof : List.ofFn (fun i => (w i).val) = (List.ofFn (e18.symm w)).map Fin.val := by
        rw [List.map_ofFn]; congr 1
      rw [hof]
      exact (scanDistinct_map_inj 22 Fin.val Fin.val_injective (List.ofFn (e18.symm w)) []).symm
    have hlen : (scanDistinct 22 (List.ofFn (e18.symm w)) []).length =
        (scanDistinct 22 (List.ofFn (fun i => (w i).val)) []).length := by
      rw [← hmap, List.length_map]
    split_ifs with h
    · rw [← hlen]
      simp only [reduceCtorEq, false_iff, not_not]
      exact h
    · rw [← hlen]
      simp only [true_iff]
      exact h
  rw [uMean_congr (fun w => by rw [hiff w])]
  have hfp : uMean (fun w : Fin 64 → Fin (2 ^ 18) => ind (AspisR1.QueryScanModelFailure.fails w)) =
      AspisR1.QueryScanModelFailure.failureProbability (2 ^ 18) := by
    rw [uMean_ind_eq_card_div]
    unfold AspisR1.QueryScanModelFailure.failureProbability
    have hcard_eq : (Finset.univ.filter (AspisR1.QueryScanModelFailure.fails (N := 2 ^ 18))).card =
        Fintype.card {w : Fin 64 → Fin (2 ^ 18) // AspisR1.QueryScanModelFailure.fails w} :=
      filter_univ_card_eq_card_subtype (AspisR1.QueryScanModelFailure.fails (N := 2 ^ 18)) _ _
    have hden : (Fintype.card (Fin 64 → Fin (2 ^ 18)) : ℚ) = ((2 ^ 18 : ℕ) : ℚ) ^ 64 := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
      push_cast; rfl
    rw [hcard_eq, hden]
  rw [hfp]
  exact AspisR1.QueryScanModelFailure.exhaustion_bound

/-- Exact uniformity of the accepted 22 query indices from 8 uniform `State` blocks (`c = 1`). -/
theorem queryScan_transport_blocks (g : (Fin 22 ↪ Fin (4 * 65536)) → ℚ) (hg : ∀ q, 0 ≤ g q) :
    uMean (fun bs : Fin 8 → State =>
      match scanEmbed (m := 22) (words64OfBlocks bs) with
      | none => 0
      | some q => g q) ≤ uMean g := by
  rw [uMean_words64OfBlocks (fun w => match scanEmbed (m := 22) w with | none => 0 | some q => g q)]
  have h := scanEmbed_transport_le (N := 4 * 65536) (n := 64) (m := 22) g hg
  refine le_trans (le_of_eq (uMean_congr (fun w => ?_))) h
  cases scanEmbed (m := 22) w <;> rfl

/-! ## 5. General `lazyMean` Lemmas & `TableBounded` Collision Bounds -/

def TableBounded (t : Table Bytes State) (S : Finset Bytes) : Prop :=
  ∀ a : Bytes, t a ≠ none → a ∈ S

theorem tableBounded_empty : TableBounded (fun _ => none) ∅ := by
  intro a h; exact absurd rfl h

theorem tableBounded_put {t : Table Bytes State} {S : Finset Bytes}
    (ht : TableBounded t S) (i : Bytes) (a : State) :
    TableBounded (put t i a) (insert i S) := by
  intro b hb
  by_cases hbi : b = i
  · subst hbi; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (ht b (by simpa [put, hbi] using hb))

theorem tableBounded_mono {t : Table Bytes State} {S₁ S₂ : Finset Bytes}
    (ht : TableBounded t S₁) (hsub : S₁ ⊆ S₂) : TableBounded t S₂ :=
  fun a ha => hsub (ht a ha)

theorem bytes_injective : Function.Injective bytes := by
  intro s₁ s₂ h
  funext i
  have hget := congrArg (fun l : Bytes => l[i.val]?) h
  simp only [bytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

/-- Collision probability for ANY injective address builder `mkAddr : State → Bytes` against
a table bounded by `S : Finset Bytes`: at most `|S| / 2^256`. -/
theorem collision_prob_le_of_inj {t : Table Bytes State} {S : Finset Bytes}
    (ht : TableBounded t S) (mkAddr : State → Bytes) (hinj : Function.Injective mkAddr) :
    uMean (fun a : State => ind (t (mkAddr a) ≠ none)) ≤ (S.card : ℚ) / (2 : ℚ) ^ 256 := by
  rw [uMean_ind_eq_card_div, state_card]
  have hpow : ((2 ^ 256 : ℕ) : ℚ) = (2 : ℚ) ^ 256 := by norm_num
  rw [hpow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Finset.univ.filter (fun a : State => t (mkAddr a) ≠ none)).image mkAddr ⊆ S := by
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ht (mkAddr a) ha
  have hc := (Finset.card_image_of_injective _ hinj).symm.le.trans (Finset.card_le_card hsub)
  exact_mod_cast hc

/-- Collision probability that ANY address in `S` starts with `bytes s` (for uniform `s : State`):
at most `|S| / 2^256`. -/
theorem prefix_collision_prob_le (S : Finset Bytes) :
    uMean (fun s : State => ind (∃ addr ∈ S, addr.take 32 = bytes s)) ≤
      (S.card : ℚ) / (2 : ℚ) ^ 256 := by
  rw [uMean_ind_eq_card_div, state_card]
  have hpow : ((2 ^ 256 : ℕ) : ℚ) = (2 : ℚ) ^ 256 := by norm_num
  rw [hpow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Finset.univ.filter (fun s : State => ∃ addr ∈ S, addr.take 32 = bytes s)).image bytes ⊆
      S.image (fun addr => addr.take 32) := by
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨addr, had, heq⟩ := hs
    exact Finset.mem_image.mpr ⟨addr, had, heq⟩
  have hc : (Finset.univ.filter (fun s : State => ∃ addr ∈ S, addr.take 32 = bytes s)).card ≤ S.card :=
    calc _ = ((Finset.univ.filter (fun s : State => ∃ addr ∈ S, addr.take 32 = bytes s)).image bytes).card :=
            (Finset.card_image_of_injective _ bytes_injective).symm
      _ ≤ (S.image (fun addr => addr.take 32)).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
  exact_mod_cast filter_card_le_irrel Finset.univ _ hc

theorem lazyMean_congr {O : Type} (p : Program Bytes State O) (t : Table Bytes State)
    {f g : View Bytes State O → ℚ} (h : ∀ r, f r = g r) :
    lazyMean p t f = lazyMean p t g := by
  induction p generalizing t f g with
  | done o => exact h ([], o)
  | ask i next ih =>
    simp only [lazyMean]
    cases t i with
    | some a => exact ih a t (fun r => h ((i, a) :: r.1, r.2))
    | none =>
      apply mean_congr
      intro a
      exact ih a (put t i a) (fun r => h ((i, a) :: r.1, r.2))

theorem lazyMean_const {O : Type} (p : Program Bytes State O) (t : Table Bytes State) (c : ℚ) :
    lazyMean p t (fun _ => c) = c := by
  induction p generalizing t with
  | done o => rfl
  | ask i next ih =>
    simp only [lazyMean]
    cases t i with
    | some a => exact ih a t
    | none =>
      rw [mean_congr (fun a => ih a (put t i a))]
      exact mean_const c

theorem lazyMean_mono {O : Type} (p : Program Bytes State O) (t : Table Bytes State)
    {f g : View Bytes State O → ℚ} (h : ∀ r, f r ≤ g r) :
    lazyMean p t f ≤ lazyMean p t g := by
  induction p generalizing t f g with
  | done o => exact h ([], o)
  | ask i next ih =>
    simp only [lazyMean]
    cases t i with
    | some a => exact ih a t (fun r => h ((i, a) :: r.1, r.2))
    | none =>
      change uMean _ ≤ uMean _
      exact uMean_mono (fun a => ih a (put t i a) (fun r => h ((i, a) :: r.1, r.2)))

theorem lazyMean_add {O : Type} (p : Program Bytes State O) (t : Table Bytes State)
    (f g : View Bytes State O → ℚ) :
    lazyMean p t (fun r => f r + g r) = lazyMean p t f + lazyMean p t g := by
  induction p generalizing t f g with
  | done o => rfl
  | ask i next ih =>
    simp only [lazyMean]
    cases t i with
    | some a => exact ih a t _ _
    | none =>
      change uMean _ = uMean _ + uMean _
      rw [← uMean_add]
      exact uMean_congr (fun a => ih a (put t i a) _ _)

theorem lazyMean_const_mul {O : Type} (p : Program Bytes State O) (t : Table Bytes State)
    (c : ℚ) (f : View Bytes State O → ℚ) :
    lazyMean p t (fun r => c * f r) = c * lazyMean p t f := by
  induction p generalizing t f with
  | done o => rfl
  | ask i next ih =>
    simp only [lazyMean]
    cases t i with
    | some a => exact ih a t _
    | none =>
      change uMean _ = c * uMean _
      rw [← uMean_const_mul]
      exact uMean_congr (fun a => ih a (put t i a) _)

/-- Put a recorded list of `(address, answer)` pairs into a memoization table. -/
def putReads (t : Table Bytes State) : List (Bytes × State) → Table Bytes State
  | [] => t
  | (i, a) :: rest =>
      match t i with
      | some _ => putReads t rest
      | none => putReads (put t i a) rest

theorem tableBounded_putReads {t : Table Bytes State} {S : Finset Bytes}
    (ht : TableBounded t S) (rs : List (Bytes × State)) :
    ∃ S' : Finset Bytes, TableBounded (putReads t rs) S' ∧ S ⊆ S' ∧ S'.card ≤ S.card + rs.length := by
  induction rs generalizing t S with
  | nil => exact ⟨S, ht, Finset.Subset.refl S, by simp⟩
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    unfold putReads
    cases hti : t i with
    | some _ =>
      obtain ⟨S', hS', hsub, hcard⟩ := ih ht
      exact ⟨S', hS', hsub, by simp; omega⟩
    | none =>
      obtain ⟨S', hS', hsub, hcard⟩ := ih (tableBounded_put ht i a)
      have hcardI : (insert i S).card ≤ S.card + 1 := Finset.card_insert_le i S
      exact ⟨S', hS', (Finset.subset_insert i S).trans hsub, by simp; omega⟩

/-- Exact chain rule for `lazyMean (bind p k) t`: evaluates `p` first, then `k` on the
updated table `putReads t r.1`. -/
theorem lazyMean_bind {O₁ O₂ : Type} (p : Program Bytes State O₁)
    (k : O₁ → Program Bytes State O₂) (t : Table Bytes State)
    (obs : View Bytes State O₂ → ℚ) :
    lazyMean (AspisV8R19.OracleProgramOps.bind p k) t obs =
      lazyMean p t (fun r₁ =>
        lazyMean (k r₁.2) (putReads t r₁.1) (fun r₂ => obs (r₁.1 ++ r₂.1, r₂.2))) := by
  induction p generalizing t obs with
  | done o => simp [AspisV8R19.OracleProgramOps.bind, lazyMean, putReads]
  | ask i next ih =>
    simp only [AspisV8R19.OracleProgramOps.bind, lazyMean]
    cases hti : t i with
    | some a =>
      simp only [lazyMean, hti]
      rw [ih a t (fun r => obs ((i, a) :: r.1, r.2))]
      apply lazyMean_congr
      intro r₁
      simp [putReads, hti]
    | none =>
      simp only [lazyMean, hti]
      apply mean_congr
      intro a
      rw [ih a (put t i a) (fun r => obs ((i, a) :: r.1, r.2))]
      apply lazyMean_congr
      intro r₁
      simp [putReads, hti]

/-- Outcome-only invariance of `lazyMean` at ANY initial table `t`:
if two causal programs compute the same outcome for every oracle `H : Bytes → State`,
their `lazyMean` expectations of any outcome function `f : O → ℚ` are IDENTICAL! -/
theorem lazyMean_outcome_eq_of_eval_eq {O : Type}
    (p₁ p₂ : Program Bytes State O) (t : Table Bytes State) (f : O → ℚ)
    (heq : ∀ H : Bytes → State, (eval H p₁).2 = (eval H p₂).2) :
    lazyMean p₁ t (fun v => f v.2) = lazyMean p₂ t (fun v => f v.2) := by
  let s : Finset Bytes := support p₁ ∪ support p₂
  have h1 : support p₁ ⊆ s := Finset.subset_union_left
  have h2 : support p₂ ⊆ s := Finset.subset_union_right
  let tS : Table {i // i ∈ s} State := fun i => t i.val
  have hlaw : ∀ (p : Program Bytes State O) (hp : support p ⊆ s),
      lazyMean p t (fun v => f v.2) =
        mean (fun H : {i // i ∈ s} → State =>
          f (eval (complete t (extend s H PVSim.Causal.zero)) p).2) := by
    intro p hp
    have hren : lazyMean p t (fun v => f v.2) =
        lazyMean (restrict p s hp) tS (fun v => f (mapView Subtype.val v).2) := by
      have hpre : ∀ (q : Program {i // i ∈ s} State O) (tq : Table {i // i ∈ s} State)
          (obs : View Bytes State O → ℚ),
          lazyMean q tq (fun v => obs (mapView Subtype.val v)) =
            lazyMean (rename Subtype.val q) (fun b => if hb : b ∈ s then tq ⟨b, hb⟩ else none) obs := by
        intro q
        induction q with
        | done o => intro tq obs; rfl
        | ask i next ih =>
          intro tq obs
          simp only [rename, lazyMean, i.property, ↓reduceDIte]
          cases htq : tq i with
          | some a =>
            exact ih a tq (fun r => obs ((i.val, a) :: r.1, r.2))
          | none =>
            apply mean_congr
            intro a
            have hput : (fun b => if hb : b ∈ s then put tq i a ⟨b, hb⟩ else none) =
                put (fun b => if hb : b ∈ s then tq ⟨b, hb⟩ else none) i.val a := by
              funext b
              by_cases hbi : b = i.val
              · subst hbi; simp [i.property, put]
              · by_cases hbs : b ∈ s
                · have hne : (⟨b, hbs⟩ : {x // x ∈ s}) ≠ i := fun h => hbi (congrArg Subtype.val h)
                  simp [hbs, hbi, hne, put]
                · simp [hbs, hbi, put]
            rw [← hput]
            exact ih a (put tq i a) (fun r => obs ((i.val, a) :: r.1, r.2))
      have hts : ∀ (q : Program Bytes State O) (hq : support q ⊆ s)
          (t₁ t₂ : Table Bytes State) (hagree : ∀ x ∈ s, t₁ x = t₂ x)
          (obs : View Bytes State O → ℚ),
          lazyMean q t₁ obs = lazyMean q t₂ obs := by
        intro q
        induction q with
        | done o => intro _ _ _ _ _; rfl
        | ask i next ih =>
          intro hq t₁ t₂ hagree obs
          have hi : i ∈ s := hq (by simp [support])
          simp only [lazyMean, hagree i hi]
          cases t₂ i with
          | some a =>
            exact ih a (fun j hj => hq (by simp [support]; exact Or.inr ⟨a, hj⟩)) t₁ t₂ hagree _
          | none =>
            apply mean_congr
            intro a
            apply ih a (fun j hj => hq (by simp [support]; exact Or.inr ⟨a, hj⟩)) (put t₁ i a) (put t₂ i a)
            intro x hx
            by_cases hxi : x = i
            · subst hxi; simp [put]
            · simp [put, hxi, hagree x hx]
      rw [hts p hp t (fun b => if hb : b ∈ s then tS ⟨b, hb⟩ else none)
          (fun x hx => by simp [hx, tS])]
      conv_lhs => rw [← rename_restrict p s hp]
      exact (hpre (restrict p s hp) tS (fun v => f v.2)).symm
    rw [hren, ← exact_oracle_law (restrict p s hp) tS (fun v => f (mapView Subtype.val v).2)]
    apply mean_congr
    intro H
    have hcomp : eval (complete t (extend s H PVSim.Causal.zero)) p =
        mapView Subtype.val (eval (complete tS H) (restrict p s hp)) := by
      conv_lhs => rw [← rename_restrict p s hp]
      rw [eval_rename]
      congr 1
      apply congrArg (fun fn => eval fn (restrict p s hp))
      funext i
      simp [complete, extend, tS, i.property]
    rw [hcomp]
  rw [hlaw p₁ h1, hlaw p₂ h2]
  apply mean_congr
  intro H
  exact congrArg f (heq (complete t (extend s H PVSim.Causal.zero)))

/-! ## 6. Concrete Prelude Stream Exhaustion (`CausalStreams.streamCode`) -/

/-- Flatten `2 * n` `State` blocks into `16 * n` 31-bit words matching `HonestPrelude.stream`. -/
def words31OfBlocks (n : ℕ) (bs : Fin (2 * n) → State) : Fin (16 * n) → Fin (2 ^ 31) :=
  fun k => stateWords31 (bs ⟨k.val / 8, by omega⟩) ⟨k.val % 8, by omega⟩

theorem uMean_words31OfBlocks (n : ℕ) (f : (Fin (16 * n) → Fin (2 ^ 31)) → ℚ) :
    uMean (fun bs : Fin (2 * n) → State => f (words31OfBlocks n bs)) = uMean f := by
  let splitN : (Fin (2 * n) → (Fin 8 → Fin (2 ^ 31))) ≃ₑ (Fin (16 * n) → Fin (2 ^ 31)) :=
    { toFun := fun g k => g ⟨k.val / 8, by omega⟩ ⟨k.val % 8, by omega⟩
      invFun := fun w i j => w ⟨8 * i.val + j.val, by omega⟩
      left_inv := fun g => by
        funext i j
        have hd : (8 * i.val + j.val) / 8 = i.val := by omega
        have hm : (8 * i.val + j.val) % 8 = j.val := by omega
        simp [hd, hm]
      right_inv := fun w => by
        funext k; exact congrArg w (Fin.ext (by dsimp only; omega)) }
  have hpush : ∀ (m : ℕ) (g : (Fin m → Fin 8 → Fin (2 ^ 31)) → ℚ),
      uMean (fun bs : Fin m → State => g (fun i => stateWords31 (bs i))) = uMean g := by
    intro m
    induction m with
    | zero =>
      intro g
      haveI : Unique (Fin 0 → State) := inferInstance
      haveI : Unique (Fin 0 → Fin 8 → Fin (2 ^ 31)) := inferInstance
      have h0 : ∀ bs : Fin 0 → State, g (fun i => stateWords31 (bs i)) = g default :=
        fun _ => congrArg g (Subsingleton.elim _ _)
      have h1 : ∀ w : Fin 0 → Fin 8 → Fin (2 ^ 31), g w = g default :=
        fun _ => congrArg g (Subsingleton.elim _ _)
      rw [uMean_congr h0, uMean_congr h1, uMean_const, uMean_const]
    | succ m ih =>
      intro g
      let eS : (State × (Fin m → State)) ≃ₑ (Fin (m + 1) → State) :=
        { toFun := fun p => Fin.cases p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨a, b⟩ => by apply Prod.ext; simp; funext i; simp
          right_inv := fun f => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      let eW : ((Fin 8 → Fin (2 ^ 31)) × (Fin m → Fin 8 → Fin (2 ^ 31))) ≃ₑ
          (Fin (m + 1) → Fin 8 → Fin (2 ^ 31)) :=
        { toFun := fun p => Fin.cases p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨a, b⟩ => by apply Prod.ext; simp; funext i; simp
          right_inv := fun f => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← uMean_equiv eS]
      rw [uMean_prod (fun s rest => g (fun i => stateWords31 (eS (s, rest) i)))]
      have hstep : ∀ s : State,
          uMean (fun rest : Fin m → State => g (fun i => stateWords31 (eS (s, rest) i))) =
          uMean (fun restW : Fin m → Fin 8 → Fin (2 ^ 31) =>
            g (eW (stateWords31 s, restW))) := by
        intro s
        have heq : ∀ rest : Fin m → State,
            (fun i => stateWords31 (eS (s, rest) i)) =
            eW (stateWords31 s, fun j => stateWords31 (rest j)) := by
          intro rest; funext i; refine Fin.cases ?_ ?_ i <;> simp [eS, eW]
        simp_rw [heq]
        exact ih (fun restW => g (eW (stateWords31 s, restW)))
      rw [uMean_congr hstep, uMean_stateWords31 (fun w0 => uMean (fun restW => g (eW (w0, restW)))),
          ← uMean_prod]
      exact uMean_equiv eW g
  have h0 := hpush (2 * n) (fun g => f (splitN g))
  rw [uMean_equiv splitN f] at h0
  exact h0

/-- Program that fetches the `2 * n` fresh `ExtraFrame.expand source seed c` blocks upfront
and runs `tapeStreamExhaust` on the resulting `16 * n` 31-bit words. -/
def fetchExpandBlocks (source : Bool) (seed : State) :
    ∀ (m : ℕ), ℕ → Program Bytes State (Fin m → State)
  | 0, _ => .done (fun i => Fin.elim0 i)
  | m + 1, c =>
      .ask (ExtraFrame.expand source seed c).address fun b =>
      AspisV8R19.OracleProgramOps.bind (fetchExpandBlocks source seed m (c + 1)) fun rest =>
        .done (Fin.cases b rest)

theorem fetchExpandBlocks_eval (H : Hash) (source : Bool) (seed : State) :
    ∀ (m c : ℕ) (i : Fin m),
      (eval H (fetchExpandBlocks source seed m c)).2 i =
        H (ExtraFrame.expand source seed (c + i.val)).address
  | 0, _, i => Fin.elim0 i
  | m + 1, c, i => by
    simp only [fetchExpandBlocks, eval, eval_bind]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cases_zero, Fin.val_zero, Nat.add_zero]
    · intro j
      simp only [Fin.cases_succ, Fin.val_succ]
      have h := fetchExpandBlocks_eval H source seed m (c + 1) j
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem expand_address_inj (source : Bool) (seed : State) {c₁ c₂ : ℕ}
    (h1 : c₁ < 2 ^ 64) (h2 : c₂ < 2 ^ 64)
    (heq : (ExtraFrame.expand source seed c₁).address = (ExtraFrame.expand source seed c₂).address) :
    c₁ = c₂ := by
  simp only [ExtraFrame.address, List.append_assoc] at heq
  have hle : le c₁ 8 = le c₂ 8 := List.append_cancel_left (List.append_cancel_left heq)
  have hdig : ∀ k < 8, (c₁ / 256 ^ k) % 256 = (c₂ / 256 ^ k) % 256 := by
    intro k hk
    have hg := congrArg (fun l : Bytes => l[k]?) hle
    simp only [le, List.getElem?_map, List.getElem?_range, hk, ↓reduceIte,
      Option.map_some, Option.some.injEq, Fin.ext_iff] at hg
    exact hg
  have hpow : (256 : ℕ) ^ 8 = 2 ^ 64 := by norm_num
  have hr1 := foldr_radix_reconstruct (by omega : 0 < 256) 8 c₁ (by rw [hpow]; exact h1)
  have hr2 := foldr_radix_reconstruct (by omega : 0 < 256) 8 c₂ (by rw [hpow]; exact h2)
  rw [← hr1, ← hr2]
  have hfold : ∀ l : List ℕ, (∀ k ∈ l, k < 8) →
      l.foldr (fun i n => (c₁ / 256 ^ i) % 256 + 256 * n) 0 =
      l.foldr (fun i n => (c₂ / 256 ^ i) % 256 + 256 * n) 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l' ihl =>
      simp only [List.foldr_cons]
      rw [hdig a (hl a (List.mem_cons_self ..)), ihl (fun k hk => hl k (List.mem_cons_of_mem _ hk))]
  exact hfold (List.range 8) (fun k hk => List.mem_range.mp hk)

theorem lazyMean_fetchExpandBlocks (source : Bool) (seed : State) :
    ∀ (m c : ℕ) (hmc : c + m ≤ 2 ^ 64) (t : Table Bytes State)
      (hfresh : ∀ j < m, t (ExtraFrame.expand source seed (c + j)).address = none)
      (f : (Fin m → State) → ℚ),
      lazyMean (fetchExpandBlocks source seed m c) t (fun v => f v.2) = uMean f
  | 0, _, _, t, _, f => by
    simp only [fetchExpandBlocks, lazyMean]
    haveI : Unique (Fin 0 → State) := inferInstance
    have h0 : ∀ g : Fin 0 → State, f g = f (fun i => Fin.elim0 i) :=
      fun g => congrArg f (Subsingleton.elim _ _)
    rw [uMean_congr h0, uMean_const]
  | m + 1, c, hmc, t, hfresh, f => by
    simp only [fetchExpandBlocks, lazyMean]
    have h0 : t (ExtraFrame.expand source seed c).address = none := by
      simpa using hfresh 0 (by omega)
    rw [h0]
    let eS : (State × (Fin m → State)) ≃ₑ (Fin (m + 1) → State) :=
      { toFun := fun p => Fin.cases p.1 p.2
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun ⟨a, b⟩ => by apply Prod.ext; simp; funext i; simp
        right_inv := fun g => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← uMean_equiv eS f]
    rw [uMean_prod (fun b rest => f (eS (b, rest)))]
    change uMean _ = uMean _
    apply uMean_congr
    intro b
    rw [lazyMean_bind]
    have hfresh' : ∀ j < m,
        put t (ExtraFrame.expand source seed c).address b
          (ExtraFrame.expand source seed (c + 1 + j)).address = none := by
      intro j hj
      have hne : (ExtraFrame.expand source seed (c + 1 + j)).address ≠
          (ExtraFrame.expand source seed c).address := by
        intro heq
        have := expand_address_inj source seed (by omega) (by omega) heq
        omega
      simp only [put, hne, ↓reduceIte]
      have := hfresh (j + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    have hinner := lazyMean_fetchExpandBlocks source seed m (c + 1) (by omega)
      (put t (ExtraFrame.expand source seed c).address b) hfresh'
      (fun rest => f (Fin.cases b rest))
    simpa [lazyMean, eS] using hinner

private theorem stream_succ_value_none_iff (H : Hash) (source : Bool) (seed : State) (n' : ℕ) (cur : Cursor) :
    (PVSim.Prelude.stream H source seed (n' + 1) cur).value = none ↔
      match (PVSim.Prelude.sample H source seed 16 cur).value with
      | none => True
      | some _ => (PVSim.Prelude.stream H source seed n' (PVSim.Prelude.sample H source seed 16 cur).cursor).value = none := by
  conv_lhs => unfold PVSim.Prelude.stream
  dsimp only
  cases h1 : (PVSim.Prelude.sample H source seed 16 cur).value with
  | none => simp
  | some v =>
    simp only
    cases h2 : (PVSim.Prelude.stream H source seed n' (PVSim.Prelude.sample H source seed 16 cur).cursor).value <;> simp [h2]

/-- Equivalence between `HonestPrelude.stream` and `tapeStreamExhaust` on the `16 * n`
31-bit words read from `ExtraFrame.expand source seed 0 .. (2*n - 1)`. -/
private theorem stream_exhaust_iff_tape (H : Hash) (source : Bool) (seed : State)
    (N : ℕ) (hN : 2 * N < 2 ^ 64)
    (n k pos : ℕ) (cur : Cursor)
    (hlen : n = 0 ∨ 16 * (n - 1) + k ≤ 16 * N - pos)
    (hpos : pos ≤ 16 * N)
    (hwle : cur.word ≤ 8)
    (hcur : if cur.word = 8 then pos = 8 * cur.counter
      else 0 < cur.counter ∧ pos = 8 * (cur.counter - 1) + cur.word ∧
           cur.block = H (ExtraFrame.expand source seed (cur.counter - 1)).address) :
    (match n with
     | 0 => False
     | n' + 1 =>
         let a := PVSim.Prelude.sample H source seed k cur
         match a.value with
         | none => True
         | some _ => (PVSim.Prelude.stream H source seed n' a.cursor).value = none) ↔
      tapeStreamExhaust (2 ^ 31) (16 * N - pos)
        (fun i => words31OfBlocks N (fun c => H (ExtraFrame.expand source seed c.val).address)
          ⟨pos + i.val, by omega⟩) n k = true := by
  match n, k with
  | 0, _ => simp [tapeStreamExhaust]
  | n + 1, 0 => simp [PVSim.Prelude.sample, tapeStreamExhaust]
  | n + 1, k + 1 =>
    have hltL : pos < 16 * N := by omega
    have hL : 16 * N - pos = (16 * N - (pos + 1)) + 1 := by omega
    -- Compute the next candidate and cursor!
    have hword_val : (PVSim.Prelude.next H source seed cur).1 =
        (words31OfBlocks N (fun c => H (ExtraFrame.expand source seed c.val).address)
          ⟨pos, hltL⟩).val := by
      unfold PVSim.Prelude.next
      by_cases hw8 : cur.word = 8
      · simp only [hw8, ↓reduceIte] at hcur ⊢
        rw [candidate_eq_stateWords31 _ ⟨0, by omega⟩]
        unfold words31OfBlocks
        have hd : pos / 8 = cur.counter := by omega
        have hm : pos % 8 = 0 := by omega
        simp [PVSim.Prelude.answer, hd, hm]
      · simp only [hw8, ↓reduceIte] at hcur ⊢
        obtain ⟨hcpos, hpeq, hblk⟩ := hcur
        have hwlt : cur.word < 8 := by omega
        rw [hblk, candidate_eq_stateWords31 _ ⟨cur.word, hwlt⟩]
        unfold words31OfBlocks
        have hd : pos / 8 = cur.counter - 1 := by omega
        have hm : pos % 8 = cur.word := by omega
        simp [hd, hm]
    have hcur_next :
        let cur' := (PVSim.Prelude.next H source seed cur).2.1
        cur'.word ≤ 8 ∧
        (if cur'.word = 8 then pos + 1 = 8 * cur'.counter
         else 0 < cur'.counter ∧ pos + 1 = 8 * (cur'.counter - 1) + cur'.word ∧
              cur'.block = H (ExtraFrame.expand source seed (cur'.counter - 1)).address) := by
      unfold PVSim.Prelude.next
      by_cases hw8 : cur.word = 8
      · simp only [hw8, ↓reduceIte] at hcur ⊢
        have hc1 : cur.counter + 1 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hc1]
        refine ⟨by omega, ?_⟩
        simp only [show ¬ (1 = 8) by omega, ↓reduceIte]
        exact ⟨by omega, by omega, rfl⟩
      · simp only [hw8, ↓reduceIte] at hcur ⊢
        obtain ⟨hcpos, hpeq, hblk⟩ := hcur
        refine ⟨by omega, ?_⟩
        by_cases hw7 : cur.word + 1 = 8
        · simp only [hw7, ↓reduceIte]; omega
        · simp only [hw7, ↓reduceIte]; exact ⟨hcpos, by omega, hblk⟩
    -- Unfold LHS one step and RHS one step!
    have hrhs_step : ∀ (L L' : ℕ) (hL' : L = L' + 1) (W : Fin L → Fin (2 ^ 31)),
        tapeStreamExhaust (2 ^ 31) L W (n + 1) (k + 1) =
        if (W ⟨0, by omega⟩).val < 2 ^ 31 - 1 then
          tapeStreamExhaust (2 ^ 31) L' (fun i => W ⟨i.val + 1, by omega⟩) n 16
        else
          tapeStreamExhaust (2 ^ 31) L' (fun i => W ⟨i.val + 1, by omega⟩) (n + 1) k := by
      intro L L' hL' W
      subst hL'
      rfl
    rw [hrhs_step (16 * N - pos) (16 * N - (pos + 1)) hL]
    have hmod_eq : PVSim.Prelude.modulus = 2 ^ 31 - 1 := by unfold PVSim.Prelude.modulus; norm_num
    unfold PVSim.Prelude.sample
    dsimp only
    have hpos0 : (⟨pos + 0, by omega⟩ : Fin (16 * N)) = ⟨pos, hltL⟩ := Fin.ext (Nat.add_zero pos)
    rw [hmod_eq, hpos0, ← hword_val]
    by_cases hacc : (PVSim.Prelude.next H source seed cur).1 < 2 ^ 31 - 1
    · simp only [hacc, ↓reduceIte]
      cases n with
      | zero => simp [PVSim.Prelude.stream, tapeStreamExhaust]
      | succ n' =>
        have hrec := stream_exhaust_iff_tape H source seed N hN (n' + 1) 16 (pos + 1)
          (PVSim.Prelude.next H source seed cur).2.1 (by omega) (by omega) hcur_next.1 hcur_next.2
        have hstep_eq : (fun i : Fin (16 * N - (pos + 1)) =>
            words31OfBlocks N (fun c => H (ExtraFrame.expand source seed c.val).address)
              ⟨pos + (i.val + 1), by omega⟩) =
            (fun i : Fin (16 * N - (pos + 1)) =>
            words31OfBlocks N (fun c => H (ExtraFrame.expand source seed c.val).address)
              ⟨pos + 1 + i.val, by omega⟩) := by
          funext i; exact congrArg (words31OfBlocks N _) (Fin.ext (by dsimp only; omega))
        rw [stream_succ_value_none_iff, hstep_eq]
        exact hrec
    · simp only [hacc, ↓reduceIte]
      have hrec := stream_exhaust_iff_tape H source seed N hN (n + 1) k (pos + 1)
        (PVSim.Prelude.next H source seed cur).2.1 (by omega) (by omega) hcur_next.1 hcur_next.2
      have hstep_eq : (fun i : Fin (16 * N - (pos + 1)) =>
          words31OfBlocks N (fun c => H (ExtraFrame.expand source seed c.val).address)
            ⟨pos + (i.val + 1), by omega⟩) =
          (fun i : Fin (16 * N - (pos + 1)) =>
          words31OfBlocks N (fun c => H (ExtraFrame.expand source seed c.val).address)
            ⟨pos + 1 + i.val, by omega⟩) := by
        funext i; exact congrArg (words31OfBlocks N _) (Fin.ext (by dsimp only; omega))
      rw [hstep_eq]
      exact hrec
termination_by (n, k)

/-- **Real Prelude Stream Exhaustion Theorem (directly on `CausalStreams.streamCode`)**:
for any `n` with `2 * n < 2^64` and any initial table `t` fresh on `ExtraFrame.expand source seed 0 .. 2*n - 1`,
`lazyMean (streamCode source seed n initial) t (fun v => ind (v.2.value = none)) ≤ n / 2^496`. -/
theorem lazyMean_streamCode_exhaust_le (source : Bool) (seed : State) (n : ℕ)
    (hn : 2 * n < 2 ^ 64) (t : Table Bytes State)
    (hfresh : ∀ j < 2 * n, t (ExtraFrame.expand source seed j).address = none) :
    lazyMean (streamCode source seed n initial) t (fun v => ind (v.2.value = none)) ≤
      (n : ℚ) / (2 : ℚ) ^ 496 := by
  let pBool : Program Bytes State Bool :=
    AspisV8R19.OracleProgramOps.bind (streamCode source seed n initial) (fun r => .done (decide (r.value = none)))
  let qBool : Program Bytes State Bool :=
    AspisV8R19.OracleProgramOps.bind (fetchExpandBlocks source seed (2 * n) 0) (fun bs =>
      .done (tapeStreamExhaust (2 ^ 31) (16 * n) (words31OfBlocks n bs) n 16))
  have hp_eq : lazyMean (streamCode source seed n initial) t (fun v => ind (v.2.value = none)) =
      lazyMean pBool t (fun v => ind (v.2 = true)) := by
    rw [lazyMean_bind]
    apply lazyMean_congr
    intro r
    simp [lazyMean, ind]
  have hq_eq : lazyMean qBool t (fun v => ind (v.2 = true)) =
      uMean (fun bs : Fin (2 * n) → State =>
        ind (tapeStreamExhaust (2 ^ 31) (16 * n) (words31OfBlocks n bs) n 16 = true)) := by
    rw [lazyMean_bind]
    have hc : lazyMean (fetchExpandBlocks source seed (2 * n) 0) t
        (fun r₁ => lazyMean (.done (tapeStreamExhaust (2 ^ 31) (16 * n) (words31OfBlocks n r₁.2) n 16))
          (putReads t r₁.1) (fun r₂ => ind (r₂.2 = true))) =
        lazyMean (fetchExpandBlocks source seed (2 * n) 0) t
          (fun r₁ => ind (tapeStreamExhaust (2 ^ 31) (16 * n) (words31OfBlocks n r₁.2) n 16 = true)) := by
      apply lazyMean_congr; intro r₁; rfl
    rw [hc]
    exact lazyMean_fetchExpandBlocks source seed (2 * n) 0 (by omega) t
      (fun j hj => by simpa using hfresh j hj)
      (fun bs => ind (tapeStreamExhaust (2 ^ 31) (16 * n) (words31OfBlocks n bs) n 16 = true))
  have heval_eq : ∀ H : Bytes → State, (eval H pBool).2 = (eval H qBool).2 := by
    intro H
    simp only [pBool, qBool, eval_bind, eval, streamCode_eval]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    have hblocks : (eval H (fetchExpandBlocks source seed (2 * n) 0)).2 =
        fun c : Fin (2 * n) => H (ExtraFrame.expand source seed c.val).address := by
      funext c
      simpa using fetchExpandBlocks_eval H source seed (2 * n) 0 c
    rw [hblocks]
    cases n with
    | zero => simp [PVSim.Prelude.stream, tapeStreamExhaust]
    | succ n' =>
      rw [stream_succ_value_none_iff]
      have hst := stream_exhaust_iff_tape H source seed (n' + 1) hn (n' + 1) 16 0 initial
        (by omega) (by omega) (by simp [initial]) (by simp [initial])
      simpa only [Nat.sub_zero, Nat.zero_add] using hst
  rw [hp_eq, lazyMean_outcome_eq_of_eval_eq pBool qBool t (fun b => ind (b = true)) heval_eq,
      hq_eq, uMean_words31OfBlocks n (fun w => ind (tapeStreamExhaust (2 ^ 31) (16 * n) w n 16 = true))]
  exact tapeStreamExhaust_pin3_le n

/-- Concrete `.maskExhausted` bound directly on `CausalStreams.streamCode false seed 21345 initial`. -/
theorem lazyMean_maskStream_exhaust_le (seed : State) (t : Table Bytes State)
    (hfresh : ∀ j < 2 * 21345, t (ExtraFrame.expand false seed j).address = none) :
    lazyMean (streamCode false seed 21345 initial) t (fun v => ind (v.2.value = none)) ≤
      (21345 : ℚ) / (2 : ℚ) ^ 496 :=
  lazyMean_streamCode_exhaust_le false seed 21345 (by norm_num) t hfresh

/-- Concrete `.dExhausted` bound directly on `CausalStreams.streamCode true seed 4096 initial`. -/
theorem lazyMean_dStream_exhaust_le (seed : State) (t : Table Bytes State)
    (hfresh : ∀ j < 2 * 4096, t (ExtraFrame.expand true seed j).address = none) :
    lazyMean (streamCode true seed 4096 initial) t (fun v => ind (v.2.value = none)) ≤
      (4096 : ℚ) / (2 : ℚ) ^ 496 :=
  lazyMean_streamCode_exhaust_le true seed 4096 (by norm_num) t hfresh

#print axioms qm31_sample_transport
#print axioms ordinary_sample_transport
#print axioms gamma_sample_transport
#print axioms queryScan_exhaustion_bound_blocks
#print axioms queryScan_transport_blocks
#print axioms lazyMean_maskStream_exhaust_le
#print axioms lazyMean_dStream_exhaust_le
#print axioms lazyMean_outcome_eq_of_eval_eq

end AspisCPT.Samplers
