import AspisRRPageCore
import AspisRRIdxFinalTable

/-!
# AspisRRPageEquiv — Fresh-Key Campaign Equivalence & Ideal Key-Freshness Bound

Proves two self-contained building blocks for `AspisRRPageHop`:
1. `KeysFresh B K` and `not_keysFresh_uploadIdealLaw_le`: under `FixKeys.uploadIdealLaw`,
   the probability that `K : Fin n → Fin 8 → State` fails `KeysFresh B K` is at most
   `(8 * n * B.card + 56 * n * n : ℚ) / 2 ^ 190`.
2. `fnLog_page_redirect_iff_allSlots_of_keysFresh`: on any draw `d = drawWithUploadKeys ... H K rc`
   satisfying `KeysFresh (seen s0) K`, `IdxRedirectContract` on `fnLog ... Fpage ... (0, s0) () A d`
   is equivalent to `IdxRedirectContract` on
   `fnLog ... FmodelAllSlots ... [] () (withholdDeadOwn ... effLive A 0) d`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPage

open Classical
open scoped BigOperators
open V1Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Prelude PVSim.Causal
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PTOP.PrivacyGame (average)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem
open ManySpend.RrFinalM2 ManySpend.RrFix
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame AspisRR.RealDelivered
open AspisRR.TableRoot AspisRR.TableGlue AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)

private abbrev RplWire := ManySpend2.AspisPublication.Publication

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication

/-! ## 1. `KeysFresh` and Ideal-Law Freshness Bound -/

/-- All `8 * n` upload keys `K : Fin n → Fin 8 → State` are outside `B` and pairwise distinct. -/
def KeysFresh (B : Finset State) {n : Nat} (K : Fin n → Fin 8 → State) : Prop :=
  (∀ (i : Fin n) (k : Fin 8), K i k ∉ B) ∧
  (∀ (i1 i2 : Fin n) (k1 k2 : Fin 8), (i1, k1) ≠ (i2, k2) → K i1 k1 ≠ K i2 k2)

private theorem average_indicator_coord_eq {ι β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype β] [Nonempty β] (p : ι) (b : β) :
    average (fun f : ι → β => PTOP.T1AssemblyPivot.indicator (f p = b)) =
      (1 : ℚ) / (Fintype.card β : ℚ) := by
  let Rest := { q : ι // q ≠ p }
  let e : _root_.Equiv (ι → β) (β × (Rest → β)) :=
    { toFun := fun f => (f p, fun q => f q.val)
      invFun := fun z q => if h : q = p then z.1 else z.2 ⟨q, h⟩
      left_inv := fun f => by
        funext q
        by_cases h : q = p
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨v, r⟩ =>
        Prod.ext (by simp) (funext fun ⟨q, hq⟩ => by simp [hq]) }
  rw [← PTOP.PrivacyGame.average_equiv e.symm]
  have hpt : ∀ z : β × (Rest → β),
      PTOP.T1AssemblyPivot.indicator (e.symm z p = b) =
        PTOP.T1AssemblyPivot.indicator (z.1 = b) := by
    intro ⟨v, r⟩; simp [e]
  simp_rw [hpt]
  rw [PTOP.PrivacyGame.average_prod]
  simp_rw [PTOP.PrivacyGame.average_const]
  unfold PTOP.PrivacyGame.average PTOP.T1AssemblyPivot.indicator
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_div]

private theorem average_indicator_pair_eq {ι β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype β] [Nonempty β] (p1 p2 : ι) (hne : p1 ≠ p2) :
    average (fun f : ι → β => PTOP.T1AssemblyPivot.indicator (f p1 = f p2)) =
      (1 : ℚ) / (Fintype.card β : ℚ) := by
  let Rest := { q : ι // q ≠ p1 }
  let e : _root_.Equiv (ι → β) (β × (Rest → β)) :=
    { toFun := fun f => (f p1, fun q => f q.val)
      invFun := fun z q => if h : q = p1 then z.1 else z.2 ⟨q, h⟩
      left_inv := fun f => by
        funext q
        by_cases h : q = p1
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨v, r⟩ =>
        Prod.ext (by simp) (funext fun ⟨q, hq⟩ => by simp [hq]) }
  rw [← PTOP.PrivacyGame.average_equiv e.symm]
  have hpt : ∀ z : β × (Rest → β),
      PTOP.T1AssemblyPivot.indicator (e.symm z p1 = e.symm z p2) =
        PTOP.T1AssemblyPivot.indicator (z.1 = z.2 ⟨p2, hne.symm⟩) := by
    intro ⟨v, r⟩; simp [e, hne.symm]
  simp_rw [hpt]
  rw [PTOP.PrivacyGame.average_prod, PTOP.PrivacyGame.average_comm]
  have hinner : ∀ r : Rest → β,
      average (fun v : β => PTOP.T1AssemblyPivot.indicator (v = r ⟨p2, hne.symm⟩)) =
        (1 : ℚ) / (Fintype.card β : ℚ) := by
    intro r
    unfold PTOP.PrivacyGame.average PTOP.T1AssemblyPivot.indicator
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_div]
  simp_rw [hinner]
  exact PTOP.PrivacyGame.average_const _

private theorem average_indicator_exists_le {α ι : Type} [Fintype α] [Nonempty α]
    (S : Finset ι) (P : ι → α → Prop) :
    average (fun x : α => PTOP.T1AssemblyPivot.indicator (∃ i ∈ S, P i x)) ≤
      ∑ i ∈ S, average (fun x : α => PTOP.T1AssemblyPivot.indicator (P i x)) := by
  unfold PTOP.PrivacyGame.average
  rw [← Finset.sum_div]
  have hcard : (0 : ℚ) < (Fintype.card α : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff_of_pos_right hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases h : ∃ i ∈ S, P i x
  · rcases h with ⟨i0, hi0, hP0⟩
    have h1 : PTOP.T1AssemblyPivot.indicator (∃ i ∈ S, P i x) = 1 :=
      if_pos ⟨i0, hi0, hP0⟩
    rw [h1]
    have hmem : (1 : ℚ) = PTOP.T1AssemblyPivot.indicator (P i0 x) := (if_pos hP0).symm
    rw [hmem]
    exact Finset.single_le_sum (f := fun i => PTOP.T1AssemblyPivot.indicator (P i x))
      (fun i _ => by unfold PTOP.T1AssemblyPivot.indicator; split_ifs <;> norm_num) hi0
  · have h0 : PTOP.T1AssemblyPivot.indicator (∃ i ∈ S, P i x) = 0 := if_neg h
    rw [h0]
    exact Finset.sum_nonneg (fun i _ => by
      unfold PTOP.T1AssemblyPivot.indicator; split_ifs <;> norm_num)

private theorem inv_state_card_le_inv_pow190 :
    (1 : ℚ) / (Fintype.card State : ℚ) ≤ (1 : ℚ) / (2 ^ 190 : ℚ) := by
  have h190 : (2 : ℚ) ^ 190 ≤ (Fintype.card State : ℚ) := PTOP.Satisfier.state_has_190_bits
  have hpos : (0 : ℚ) < (2 : ℚ) ^ 190 := by positivity
  exact one_div_le_one_div_of_le hpos h190

/-- Under `FixKeys.uploadIdealLaw`, the probability that `KeysFresh B K` fails is at most
`(8 * n * B.card + 56 * n * n) / 2 ^ 190`. -/
theorem not_keysFresh_uploadIdealLaw_le {n : Nat} {Aux : Type}
    (D : Finset Bytes) (outside : Bytes → State) (auxLaw : HonestCall.Law Aux)
    (B : Finset State) :
    (FixKeys.uploadIdealLaw (n := n) D outside auxLaw).mass (fun x => ¬ KeysFresh B x.2.1) ≤
      ((8 * n * B.card + 56 * n * n : Nat) : ℚ) / (2 ^ 190 : ℚ) := by
  rw [mass_expectation, uploadIdealLaw, expectation_bind]
  have hinner : ∀ table : ↥D → State,
      expectation (ManySpend.FiniteLaw.bind (uniformLaw (Fin n → Fin 8 → State)) fun K =>
        ManySpend.FiniteLaw.push auxLaw fun aux => (extendTable D outside table, K, aux))
        (fun x => PTOP.T1AssemblyPivot.indicator (¬ KeysFresh B x.2.1)) =
      average (fun K : Fin n → Fin 8 → State =>
        PTOP.T1AssemblyPivot.indicator (¬ KeysFresh B K)) := by
    intro table
    rw [expectation_bind]
    have hconst : ∀ K : Fin n → Fin 8 → State,
        expectation (ManySpend.FiniteLaw.push auxLaw fun aux => (extendTable D outside table, K, aux))
          (fun x => PTOP.T1AssemblyPivot.indicator (¬ KeysFresh B x.2.1)) =
        PTOP.T1AssemblyPivot.indicator (¬ KeysFresh B K) := by
      intro K
      rw [expectation_push]
      dsimp only
      exact expectation_const auxLaw _
    simp_rw [hconst]
    exact expectation_uniform _
  simp_rw [hinner]
  rw [expectation_uniform, PTOP.PrivacyGame.average_const]
  -- Uncurry `Fin n → Fin 8 → State` to `Fin n × Fin 8 → State`
  let e : _root_.Equiv ((Fin n × Fin 8) → State) (Fin n → Fin 8 → State) :=
    Equiv.curry (Fin n) (Fin 8) State
  rw [← PTOP.PrivacyGame.average_equiv e]
  let S_init : Finset ((Fin n × Fin 8) × State) := Finset.univ ×ˢ B
  let S_pair : Finset ((Fin n × Fin 8) × (Fin n × Fin 8)) :=
    Finset.univ.filter (fun p => p.1.1.val < p.2.1.val ∨
      (p.1.1 = p.2.1 ∧ p.1.2.val < p.2.2.val))
  have hcov : ∀ f : (Fin n × Fin 8) → State,
      PTOP.T1AssemblyPivot.indicator (¬ KeysFresh B (e f)) ≤
      PTOP.T1AssemblyPivot.indicator (∃ z ∈ S_init, f z.1 = z.2) +
      PTOP.T1AssemblyPivot.indicator (∃ p ∈ S_pair, f p.1 = f p.2) := by
    intro f
    unfold PTOP.T1AssemblyPivot.indicator
    by_cases hf : KeysFresh B (e f)
    · simp only [hf, not_true_eq_false, ↓reduceIte]
      exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    · simp only [hf, not_false_eq_true, ↓reduceIte]
      unfold KeysFresh at hf
      push Not at hf
      by_cases h1 : ∃ (i : Fin n) (k : Fin 8), e f i k ∈ B
      · rcases h1 with ⟨i, k, hmem⟩
        have hz : ∃ z ∈ S_init, f z.1 = z.2 :=
          ⟨((i, k), f (i, k)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
        simp only [hz, ↓reduceIte]
        exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
      · push Not at h1
        rcases hf h1 with ⟨i1, i2, k1, k2, hne, heq⟩
        have hp : ∃ p ∈ S_pair, f p.1 = f p.2 := by
          rcases lt_trichotomy i1.val i2.val with hlt | heqi | hgt
          · exact ⟨((i1, k1), (i2, k2)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hlt⟩, heq⟩
          · have hi : i1 = i2 := Fin.ext heqi
            subst hi
            have hk : k1 ≠ k2 := fun hk => hne (by rw [hk])
            rcases lt_trichotomy k1.val k2.val with hklt | hkeq | hkgt
            · exact ⟨((i1, k1), (i1, k2)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, hklt⟩⟩, heq⟩
            · exact absurd (Fin.ext hkeq) hk
            · exact ⟨((i1, k2), (i1, k1)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, hkgt⟩⟩, heq.symm⟩
          · exact ⟨((i2, k2), (i1, k1)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hgt⟩, heq.symm⟩
        simp only [hp, ↓reduceIte]
        exact le_add_of_nonneg_left (by split_ifs <;> norm_num)
  have havg_le :
      average (fun f : (Fin n × Fin 8) → State =>
        PTOP.T1AssemblyPivot.indicator (¬ KeysFresh B (e f))) ≤
      average (fun f : (Fin n × Fin 8) → State =>
        PTOP.T1AssemblyPivot.indicator (∃ z ∈ S_init, f z.1 = z.2)) +
      average (fun f : (Fin n × Fin 8) → State =>
        PTOP.T1AssemblyPivot.indicator (∃ p ∈ S_pair, f p.1 = f p.2)) := by
    unfold PTOP.PrivacyGame.average
    rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun f _ => hcov f) (by positivity)
  have hterm1 :
      average (fun f : (Fin n × Fin 8) → State =>
        PTOP.T1AssemblyPivot.indicator (∃ z ∈ S_init, f z.1 = z.2)) ≤
      (S_init.card : ℚ) * ((1 : ℚ) / (Fintype.card State : ℚ)) := by
    refine (average_indicator_exists_le S_init _).trans ?_
    have heq : ∑ z ∈ S_init,
        average (fun f : (Fin n × Fin 8) → State => PTOP.T1AssemblyPivot.indicator (f z.1 = z.2)) =
        ∑ _z ∈ S_init, (1 : ℚ) / (Fintype.card State : ℚ) :=
      Finset.sum_congr rfl (fun z _ => average_indicator_coord_eq z.1 z.2)
    rw [heq, Finset.sum_const, nsmul_eq_mul]
  have hterm2 :
      average (fun f : (Fin n × Fin 8) → State =>
        PTOP.T1AssemblyPivot.indicator (∃ p ∈ S_pair, f p.1 = f p.2)) ≤
      (S_pair.card : ℚ) * ((1 : ℚ) / (Fintype.card State : ℚ)) := by
    refine (average_indicator_exists_le S_pair _).trans ?_
    have heq : ∑ p ∈ S_pair,
        average (fun f : (Fin n × Fin 8) → State => PTOP.T1AssemblyPivot.indicator (f p.1 = f p.2)) =
        ∑ _p ∈ S_pair, (1 : ℚ) / (Fintype.card State : ℚ) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hne : p.1 ≠ p.2 := by
        intro hpeq
        have hf := (Finset.mem_filter.mp hp).2
        rw [hpeq] at hf
        rcases hf with hlt | ⟨_, hlt⟩ <;> exact Nat.lt_irrefl _ hlt
      exact average_indicator_pair_eq p.1 p.2 hne
    rw [heq, Finset.sum_const, nsmul_eq_mul]
  have hcard1 : S_init.card = 8 * n * B.card := by
    simp only [S_init, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hcard2 : S_pair.card ≤ 56 * n * n := by
    have hdisj : Disjoint S_pair (S_pair.map ⟨Prod.swap, Prod.swap_injective⟩) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.mp hp2 with ⟨q, hq, hqp⟩
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hq).2
      have hpq : p.1 = q.2 ∧ p.2 = q.1 := by
        cases hqp; exact ⟨rfl, rfl⟩
      rw [hpq.1, hpq.2] at h1
      rcases h1 with hlt1 | ⟨heq1, hk1⟩ <;> rcases h2 with hlt2 | ⟨heq2, hk2⟩
      · omega
      · rw [heq2] at hlt1; exact Nat.lt_irrefl _ hlt1
      · rw [heq1] at hlt2; exact Nat.lt_irrefl _ hlt2
      · omega
    have h2card : 2 * S_pair.card ≤ Fintype.card ((Fin n × Fin 8) × (Fin n × Fin 8)) := by
      have hu := Finset.card_le_univ (S_pair ∪ S_pair.map ⟨Prod.swap, Prod.swap_injective⟩)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, ← two_mul] at hu
      exact hu
    have htot : Fintype.card ((Fin n × Fin 8) × (Fin n × Fin 8)) = 64 * n * n := by
      simp [Fintype.card_prod, Fintype.card_fin]
      ring
    rw [htot] at h2card
    have hle : 2 * S_pair.card ≤ 2 * (56 * n * n) := h2card.trans (by nlinarith)
    omega
  have hstep :
      (S_init.card : ℚ) * ((1 : ℚ) / (Fintype.card State : ℚ)) +
      (S_pair.card : ℚ) * ((1 : ℚ) / (Fintype.card State : ℚ)) ≤
      ((8 * n * B.card + 56 * n * n : Nat) : ℚ) / (2 ^ 190 : ℚ) := by
    have hsum_le : (S_init.card : ℚ) + (S_pair.card : ℚ) ≤
        ((8 * n * B.card + 56 * n * n : Nat) : ℚ) := by
      exact_mod_cast (by omega : S_init.card + S_pair.card ≤ 8 * n * B.card + 56 * n * n)
    calc
      (S_init.card : ℚ) * ((1 : ℚ) / (Fintype.card State : ℚ)) +
        (S_pair.card : ℚ) * ((1 : ℚ) / (Fintype.card State : ℚ))
        = ((S_init.card : ℚ) + (S_pair.card : ℚ)) * ((1 : ℚ) / (Fintype.card State : ℚ)) := by ring
      _ ≤ ((8 * n * B.card + 56 * n * n : Nat) : ℚ) * ((1 : ℚ) / (2 ^ 190 : ℚ)) :=
          mul_le_mul hsum_le inv_state_card_le_inv_pow190 (by positivity) (by positivity)
      _ = ((8 * n * B.card + 56 * n * n : Nat) : ℚ) / (2 ^ 190 : ℚ) := by ring
  linarith

/-! ## 2. Fresh-Batch Invariant under `drawWithUploadKeys` -/

/-- Set of all upload keys from call indices strictly before `i`. -/
def prevBatchNonces {n : Nat} (K : Fin n → Fin 8 → State) (i : Nat) : Finset State :=
  (Finset.univ.filter fun j : Fin n => j.val < i).biUnion
    (fun j => Finset.univ.image (K j))

theorem prevBatchNonces_zero {n : Nat} (K : Fin n → Fin 8 → State) :
    prevBatchNonces K 0 = ∅ := by
  ext x
  simp [prevBatchNonces]

theorem prevBatchNonces_mono {n : Nat} (K : Fin n → Fin 8 → State) {i j : Nat} (hij : i ≤ j) :
    prevBatchNonces K i ⊆ prevBatchNonces K j := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
  refine Finset.mem_biUnion.mpr ⟨a, ?_, hxa⟩
  have halt := (Finset.mem_filter.mp ha).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, Nat.lt_of_lt_of_le halt hij⟩

theorem batchNonces_setNonces {pc : PC50} {ks : Fin 8 → State} :
    batchNonces (setNonces pc ks) = Finset.univ.image ks := by
  ext x
  simp only [batchNonces, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    simp [publicCoins, coinsOf50, Nat.mod_eq_of_lt k.isLt, setNonces]
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    simp [publicCoins, coinsOf50, Nat.mod_eq_of_lt k.isLt, setNonces]

theorem prevBatchNonces_succ {n : Nat} (K : Fin n → Fin 8 → State) (i : Nat) (hi : i < n) :
    prevBatchNonces K i ∪ Finset.univ.image (K ⟨i, hi⟩) ⊆ prevBatchNonces K (i + 1) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx1 | hx2
  · exact prevBatchNonces_mono K (Nat.le_succ i) hx1
  · exact Finset.mem_biUnion.mpr ⟨⟨i, hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self i⟩, hx2⟩

theorem drawWithUploadKeys_samplerCoins_realCoins
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (H : Bytes → State) (K : Fin n → Fin 8 → State) (rc : Fin n → PC50)
    (i : Nat) (hi : i < n) :
    ((drawWithUploadKeys P D n rest H K rc).samplerCoins i).realCoins =
      setNonces (rc ⟨i, hi⟩) (K ⟨i, hi⟩) := by
  unfold drawWithUploadKeys canonDraw MultiRpl.drawOfInd MultiCampaign.drawOf MultiCampaign.seedAt
  simp only [hi, ↓reduceDIte]

theorem batchFresh_of_keysFresh {B seenSet : Finset State} {n : Nat}
    {K : Fin n → Fin 8 → State} {rc : Fin n → PC50} {i : Nat} (hi : i < n)
    (hfresh : KeysFresh B K)
    (hsub : seenSet ⊆ B ∪ prevBatchNonces K i) :
    BatchFresh seenSet (setNonces (rc ⟨i, hi⟩) (K ⟨i, hi⟩)) := by
  refine ⟨?_, ?_⟩
  · intro k hmem
    have hval : (publicCoins (setNonces (rc ⟨i, hi⟩) (K ⟨i, hi⟩)) k.val).1 = K ⟨i, hi⟩ k := by
      simp [publicCoins, coinsOf50, Nat.mod_eq_of_lt k.isLt, setNonces]
    rw [hval] at hmem
    rcases Finset.mem_union.mp (hsub hmem) with hB | hprev
    · exact hfresh.1 ⟨i, hi⟩ k hB
    · rcases Finset.mem_biUnion.mp hprev with ⟨j, hj, hxj⟩
      rcases Finset.mem_image.mp hxj with ⟨k', _, hk'eq⟩
      have hjlt : j.val < i := (Finset.mem_filter.mp hj).2
      have hne : (j, k') ≠ (⟨i, hi⟩, k) := by
        intro heq
        have hjval : j.val = i := congrArg (fun p => p.1.val) heq
        omega
      exact hfresh.2 j ⟨i, hi⟩ k' k hne hk'eq
  · intro k1 k2 hne heq
    have hv1 : (publicCoins (setNonces (rc ⟨i, hi⟩) (K ⟨i, hi⟩)) k1.val).1 = K ⟨i, hi⟩ k1 := by
      simp [publicCoins, coinsOf50, Nat.mod_eq_of_lt k1.isLt, setNonces]
    have hv2 : (publicCoins (setNonces (rc ⟨i, hi⟩) (K ⟨i, hi⟩)) k2.val).1 = K ⟨i, hi⟩ k2 := by
      simp [publicCoins, coinsOf50, Nat.mod_eq_of_lt k2.isLt, setNonces]
    rw [hv1, hv2] at heq
    exact hfresh.2 ⟨i, hi⟩ ⟨i, hi⟩ k1 k2 (fun h => hne (congrArg Prod.snd h)) heq

/-! ## 3. Log Matching (`LogsMatch`) and Campaign Equivalence under `KeysFresh` -/

/-- Two execution logs match for redirect resistance if they have identical `honestStatements`
and identical accepted verdict publications in `visible`. -/
def LogsMatch {Public Request Publication Q A Ctx : Type}
    (L1 L2 : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  honestStatements L1 = honestStatements L2 ∧
  ∀ pub : Publication, (.verdict pub true) ∈ visible L1 ↔ (.verdict pub true) ∈ visible L2

theorem logsMatch_refl {Public Request Publication Q A Ctx : Type}
    (L : List (Entry Public Request Publication Q A Ctx)) : LogsMatch L L :=
  ⟨rfl, fun _ => Iff.rfl⟩

theorem logsMatch_cons_same {Public Request Publication Q A Ctx : Type}
    (e : Entry Public Request Publication Q A Ctx)
    {L1 L2 : List (Entry Public Request Publication Q A Ctx)}
    (h : LogsMatch L1 L2) :
    LogsMatch (e :: L1) (e :: L2) := by
  refine ⟨?_, ?_⟩
  · unfold honestStatements at *
    simp only [List.filterMap_cons]
    cases e with
    | read _ _ _ => exact h.1
    | event ev =>
      cases ev with
      | checked _ _ b =>
        cases b
        · exact h.1
        · dsimp only; exact congrArg _ h.1
      | _ => exact h.1
  · intro pub
    have h2 := h.2 pub
    unfold visible at h2 ⊢
    simp only [List.filterMap_cons]
    cases visibleEntry e with
    | none => exact h2
    | some v => simp only [List.mem_cons, h2]

theorem logsMatch_cons_replyReturned {Public Request Publication Q A Ctx : Type}
    (i : Nat) (rep1 rep2 : Reply Publication) (d1 d2 : Bool)
    {L1 L2 : List (Entry Public Request Publication Q A Ctx)}
    (h : LogsMatch L1 L2) :
    LogsMatch (.event (.replyReturned i rep1 d1) :: L1)
              (.event (.replyReturned i rep2 d2) :: L2) := by
  refine ⟨?_, ?_⟩
  · unfold honestStatements at *
    simp only [List.filterMap_cons]
    exact h.1
  · intro pub
    have h2 := h.2 pub
    unfold visible at h2 ⊢
    simp only [List.filterMap_cons, visibleEntry]
    cases d1 <;> cases d2 <;> simp [h2]

theorem logsMatch_append_left {Public Request Publication Q A Ctx : Type}
    (pre : List (Entry Public Request Publication Q A Ctx))
    {L1 L2 : List (Entry Public Request Publication Q A Ctx)}
    (h : LogsMatch L1 L2) :
    LogsMatch (pre ++ L1) (pre ++ L2) := by
  induction pre with
  | nil => exact h
  | cons e rest ih => exact logsMatch_cons_same e ih

theorem logsMatch_fnRedirectContract_iff {Public Request Publication Q A Ctx Statement Nullifier : Type}
    (pubStmt : Publication → Public)
    (V : PublicParser Public Statement Nullifier)
    {L1 L2 : List (Entry Public Request Publication Q A Ctx)}
    (h : LogsMatch L1 L2) :
    FnRedirectContract pubStmt V L1 ↔ FnRedirectContract pubStmt V L2 := by
  have hbook : honestBook V L1 = honestBook V L2 := by
    unfold honestBook; rw [h.1]
  constructor
  · rintro ⟨k, pub, s, hk, hparse, hnot, u, hu, hsh⟩
    have hmem1 : (.verdict pub true) ∈ visible L1 := List.mem_iff_getElem?.mpr ⟨k, hk⟩
    have hmem2 : (.verdict pub true) ∈ visible L2 := (h.2 pub).mp hmem1
    rcases List.mem_iff_getElem?.mp hmem2 with ⟨k', hk'⟩
    exact ⟨k', pub, s, hk', hparse, hbook ▸ hnot, u, hbook ▸ hu, hsh⟩
  · rintro ⟨k, pub, s, hk, hparse, hnot, u, hu, hsh⟩
    have hmem2 : (.verdict pub true) ∈ visible L2 := List.mem_iff_getElem?.mpr ⟨k, hk⟩
    have hmem1 : (.verdict pub true) ∈ visible L1 := (h.2 pub).mpr hmem2
    rcases List.mem_iff_getElem?.mp hmem1 with ⟨k', hk'⟩
    exact ⟨k', pub, s, hk', hparse, hbook.symm ▸ hnot, u, hbook.symm ▸ hu, hsh⟩

private theorem trace_bind_run {Public Request Publication Q A Ctx R1 R2 : Type}
    (H : Q → A)
    (t : HonestCall.Trace Public Request Publication Q A Ctx R1)
    (k : R1 → HonestCall.Trace Public Request Publication Q A Ctx R2) :
    (t.bind k).run H =
      let z1 := t.run H
      let z2 := (k z1.1).run H
      (z2.1, z1.2 ++ z2.2) := by
  induction t with
  | done r => rfl
  | read o q next ih =>
    simp only [HonestCall.Trace.bind, HonestCall.Trace.run, ih (H q), List.cons_append]
  | mark e next ih =>
    simp only [HonestCall.Trace.bind, HonestCall.Trace.run, ih, List.cons_append]

/-- Campaign-level equivalence under `KeysFresh (seen s0) K`: `fnLog` with `Fpage` over an
arbitrary store `(S, s0, stStore)` satisfying `WalletStoreContract stStore seen ioOk` matches
`fnLog` with `FmodelAllSlots` over `modelNonceStore` (`[]`) on `withholdDeadOwn ... effLive A 0`. -/
theorem fnLog_page_logsMatch_allSlots_of_keysFresh {S W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State) (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    
    
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ idx, callLive idx = true → ∀ (j : Fin schedule.length) (k : Fin 8),
      ((schedule[j.val]'j.isLt).effects.data k.val).available = avail idx k)
    (havDead : ∀ idx, callLive idx = false → avail idx ⟨0, Nat.zero_lt_succ 7⟩ = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (d0 : Input)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (s0 : S)
    (H : Bytes → State) (K : Fin n → Fin 8 → State) (rc : Fin n → PC50)
    (hfresh : KeysFresh (seen s0) K) :
    let rows := compiledRows schedule
    let RP := MultiTable.provider rows fallback entry side initial simInitial
      cost charges (payloadSerializer compactProofVecOfPublication) exposed
    let effLive := fun idx => callLive idx && ioOk
    let d := drawWithUploadKeys (MultiTable.protocols rows) dom n rest H K rc
    ∀ (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (q k m i j o idx : Nat) (s : S) (stM : NonceStore),
      OwnCampBounded own q k m C →
      i + m ≤ n →
      seen s ∪ pairStoreSeen stM ⊆ seen s0 ∪ prevBatchNonces K i →
      LogsMatch
        ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fpage schedule fallback stStore avail failure dupAbort)
          (fun _ _ => ()) (pubOfIdx d0) verdict own d C () (idx, s) i j o).run d.oracle).2
        ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (FmodelAllSlots rows fallback entry (payloadSerializer compactProofVecOfPublication))
          (fun _ _ => ()) (pubOfIdx d0) verdict own d
          (withholdDeadOwn RP.base.allowed RP.base.allowedDecidable effLive C idx)
          () stM i j o).run d.oracle).2 := by
  intro rows RP effLive d C
  induction C with
  | stop b =>
    intro q k m i j o idx s stM _ _ _
    exact logsMatch_refl []
  | ask qry next ih =>
    intro q k m i j o idx s stM hB him hsub
    cases q with
    | zero => exact hB.elim
    | succ q' =>
      dsimp only [withholdDeadOwn, fnGame, HonestCall.Trace.run]
      exact logsMatch_cons_same _ (ih (d.oracle qry) q' k m i j o idx s stM (hB _) him hsub)
  | call r deliver next ih =>
    intro q k m i j o idx s stM hB him hsub
    cases m with
    | zero => exact hB.elim
    | succ m' =>
      have hi : i < n := by omega
      have hrc : (d.samplerCoins i).realCoins = setNonces (rc ⟨i, hi⟩) (K ⟨i, hi⟩) :=
        drawWithUploadKeys_samplerCoins_realCoins (MultiTable.protocols rows) dom n rest H K rc i hi
      dsimp only [withholdDeadOwn]
      by_cases hallow : RP.base.allowed () r
      · have hbf : BatchFresh (seen s ∪ pairStoreSeen stM) (d.samplerCoins i).realCoins := by
          rw [hrc]
          exact batchFresh_of_keysFresh hi hfresh hsub
        have hbn : batchNonces (d.samplerCoins i).realCoins = Finset.univ.image (K ⟨i, hi⟩) := by
          rw [hrc]; exact batchNonces_setNonces
        by_cases hlive : effLive idx = true
        · have hcl : callLive idx = true := (Bool.and_eq_true _ _).mp hlive |>.1
          have hio : ioOk = true := (Bool.and_eq_true _ _).mp hlive |>.2
          subst hio
          have hstep := Fpage_fresh_live schedule fallback entry distinct stStore seen wc
            platform   mapRow  contents_exact reserve72 
            hco htz    hrange hpair  sortTotal sortAdopted
            dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
             hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
            wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
            haw hae returned htg hg4 avail failure dupAbort idx (havLive idx hcl)
            r hallow d.oracle (d.samplerCoins i).realCoins s stM hbf
          have hsub' :
              seen (Fpage schedule fallback stStore avail failure dupAbort r d.oracle
                (d.samplerCoins i).realCoins (idx, s)).2.2 ∪
              pairStoreSeen (FmodelAllSlots rows fallback entry
                (payloadSerializer compactProofVecOfPublication) r d.oracle
                (d.samplerCoins i).realCoins stM).2 ⊆
              seen s0 ∪ prevBatchNonces K (i + 1) := by
            intro x hx
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · rcases Finset.mem_union.mp (hstep.2.2.1 hx1) with hxs | hxb
              · rcases Finset.mem_union.mp (hsub (Finset.mem_union_left _ hxs)) with h0 | hp
                · exact Finset.mem_union_left _ h0
                · exact Finset.mem_union_right _ (prevBatchNonces_mono K (Nat.le_succ i) hp)
              · rw [hbn] at hxb
                exact Finset.mem_union_right _
                  (prevBatchNonces_succ K i hi (Finset.mem_union_right _ hxb))
            · rcases Finset.mem_union.mp (hstep.2.2.2 hx2) with hxs | hxb
              · rcases Finset.mem_union.mp (hsub (Finset.mem_union_right _ hxs)) with h0 | hp
                · exact Finset.mem_union_left _ h0
                · exact Finset.mem_union_right _ (prevBatchNonces_mono K (Nat.le_succ i) hp)
              · rw [hbn] at hxb
                exact Finset.mem_union_right _
                  (prevBatchNonces_succ K i hi (Finset.mem_union_right _ hxb))
          simp only [hallow, hlive, decide_true, ↓reduceIte, fnGame, HonestCall.Trace.run]
          refine logsMatch_cons_same _ (logsMatch_cons_same _ ?_)
          rw [hstep.1]
          refine logsMatch_cons_same _ ?_
          have hpairEq : (Fpage schedule fallback stStore avail failure dupAbort r d.oracle
              (d.samplerCoins i).realCoins (idx, s)).2 =
              (idx + 1, (Fpage schedule fallback stStore avail failure dupAbort r d.oracle
                (d.samplerCoins i).realCoins (idx, s)).2.2) :=
            Prod.ext hstep.2.1 rfl
          rw [hpairEq]
          exact ih _ q k m' (i + 1) j o (idx + 1) _ _ (hB _) (by omega) hsub'
        · have hdead : (callLive idx && ioOk) = false := Bool.eq_false_iff.mpr hlive
          have hbfS : BatchFresh (seen s) (d.samplerCoins i).realCoins :=
            ⟨fun k hk => hbf.1 k (Finset.mem_union_left _ hk), hbf.2⟩
          have hbfM : BatchFresh (pairStoreSeen stM) (d.samplerCoins i).realCoins :=
            ⟨fun k hk => hbf.1 k (Finset.mem_union_right _ hk), hbf.2⟩
          have hstepP := Fpage_fresh_dead schedule fallback entry distinct stStore seen ioOk wc
            platform   mapRow  contents_exact reserve72 
            hco htz    hrange hpair  sortTotal sortAdopted
            dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
             hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
            wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
            haw hae returned htg callLive avail havLive havDead failure dupAbort idx hdead
            r hallow d.oracle (d.samplerCoins i).realCoins s hbfS
          have hstepM := FmodelAllSlots_seen_mono_of_fresh schedule fallback entry distinct
            platform   mapRow  contents_exact reserve72 
            hco htz    hrange hpair  sortTotal sortAdopted
            dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
             hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
            wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
            haw hae returned htg hg4 (fun _ => failure idx) r hallow d.oracle
            (d.samplerCoins i).realCoins stM hbfM
          have hsub' :
              seen (Fpage schedule fallback stStore avail failure dupAbort r d.oracle
                (d.samplerCoins i).realCoins (idx, s)).2.2 ∪
              pairStoreSeen (FmodelAllSlots rows fallback entry
                (payloadSerializer compactProofVecOfPublication) r d.oracle
                (d.samplerCoins i).realCoins stM).2 ⊆
              seen s0 ∪ prevBatchNonces K (i + 1) := by
            intro x hx
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · rcases Finset.mem_union.mp (hstepP.2.2 hx1) with hxs | hxb
              · rcases Finset.mem_union.mp (hsub (Finset.mem_union_left _ hxs)) with h0 | hp
                · exact Finset.mem_union_left _ h0
                · exact Finset.mem_union_right _ (prevBatchNonces_mono K (Nat.le_succ i) hp)
              · rw [hbn] at hxb
                exact Finset.mem_union_right _
                  (prevBatchNonces_succ K i hi (Finset.mem_union_right _ hxb))
            · rcases Finset.mem_union.mp (hstepM hx2) with hxs | hxb
              · rcases Finset.mem_union.mp (hsub (Finset.mem_union_right _ hxs)) with h0 | hp
                · exact Finset.mem_union_left _ h0
                · exact Finset.mem_union_right _ (prevBatchNonces_mono K (Nat.le_succ i) hp)
              · rw [hbn] at hxb
                exact Finset.mem_union_right _
                  (prevBatchNonces_succ K i hi (Finset.mem_union_right _ hxb))
          have hdec : @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = true :=
            @decide_eq_true _ (RP.base.allowedDecidable () r) hallow
          rw [if_pos hdec, if_neg hlive]
          dsimp only [fnGame]
          rw [if_pos hdec, if_pos hdec]
          dsimp only [HonestCall.Trace.run]
          refine logsMatch_cons_same _ (logsMatch_cons_same _ ?_)
          refine logsMatch_cons_replyReturned i _ _ deliver false ?_
          rw [hstepP.1]
          have hpairEq : (Fpage schedule fallback stStore avail failure dupAbort r d.oracle
              (d.samplerCoins i).realCoins (idx, s)).2 =
              (idx + 1, (Fpage schedule fallback stStore avail failure dupAbort r d.oracle
                (d.samplerCoins i).realCoins (idx, s)).2.2) :=
            Prod.ext hstepP.2.1 rfl
          rw [hpairEq]
          exact ih (if deliver then some none else none) q k m' (i + 1) j o (idx + 1) _ _
            (hB _) (by omega) hsub'
      · have hsub' : seen s ∪ pairStoreSeen stM ⊆ seen s0 ∪ prevBatchNonces K (i + 1) := by
          intro x hx
          rcases Finset.mem_union.mp (hsub hx) with h0 | hp
          · exact Finset.mem_union_left _ h0
          · exact Finset.mem_union_right _ (prevBatchNonces_mono K (Nat.le_succ i) hp)
        simp only [hallow, decide_false, Bool.false_eq_true, ↓reduceIte, fnGame, HonestCall.Trace.run]
        refine logsMatch_cons_same _ (logsMatch_cons_same _ (logsMatch_cons_same _ ?_))
        exact ih _ q k m' (i + 1) j o idx s stM (hB _) (by omega) hsub'
  | prove x w next ih =>
    intro q k m i j o idx s stM hB him hsub
    rcases hB with ⟨q1, q2, _, _, hnext⟩
    dsimp only [withholdDeadOwn, fnGame]
    rw [trace_bind_run, trace_bind_run]
    dsimp only
    refine logsMatch_append_left _ (logsMatch_cons_same _ ?_)
    exact ih _ q2 k m i j (o + 1) idx s stM (hnext _) him hsub
  | submit code next ih =>
    intro q k m i j o idx s stM hB him hsub
    cases k with
    | zero => exact hB.elim
    | succ k' =>
      rcases hB with ⟨q1, q2, _, _, hnext⟩
      dsimp only [withholdDeadOwn, fnGame]
      rw [trace_bind_run, trace_bind_run]
      dsimp only
      refine logsMatch_append_left _ (logsMatch_cons_same _ ?_)
      exact ih _ q2 k' m i (j + 1) o idx s stM (hnext _) him hsub
  | advance p next ih =>
    intro q k m i j o idx s stM hB him hsub
    dsimp only [withholdDeadOwn, fnGame, HonestCall.Trace.run]
    exact logsMatch_cons_same _ (ih q k m i j o idx s stM hB him hsub)

/-- Top-level `KeysFresh` redirect equivalence between `Fpage` on `(0, s0)` with `A`
and `FmodelAllSlots` on `[]` with `withholdDeadOwn ... effLive A 0`. -/
theorem fnLog_page_redirect_iff_allSlots_of_keysFresh {S W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State) (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    
    
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ idx, callLive idx = true → ∀ (j : Fin schedule.length) (k : Fin 8),
      ((schedule[j.val]'j.isLt).effects.data k.val).available = avail idx k)
    (havDead : ∀ idx, callLive idx = false → avail idx ⟨0, Nat.zero_lt_succ 7⟩ = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (d0 : Input)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (dom : Finset Bytes) (b : HonestCall.Budget)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (s0 : S)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA : OwnInClass own b A)
    (H : Bytes → State) (K : Fin b.calls → Fin 8 → State) (rc : Fin b.calls → PC50)
    (hfresh : KeysFresh (seen s0) K) :
    let rows := compiledRows schedule
    let RP := MultiTable.provider rows fallback entry side initial simInitial
      cost charges (payloadSerializer compactProofVecOfPublication) exposed
    let effLive := fun idx => callLive idx && ioOk
    let d := drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc
    IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fpage schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) verdict own (0, s0) () A d) ↔
    IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry (payloadSerializer compactProofVecOfPublication))
        (fun _ _ => ()) (pubOfIdx d0) verdict own initial.nonces ()
        (withholdDeadOwn RP.base.allowed RP.base.allowedDecidable effLive A 0) d) := by
  intro rows RP effLive d
  have hsub0 : seen s0 ∪ pairStoreSeen initial.nonces ⊆ seen s0 ∪ prevBatchNonces K 0 := by
    simp [hinitEmpty, pairStoreSeen, prevBatchNonces_zero]
  exact logsMatch_fnRedirectContract_iff wireIStatement realSourceParser
    (fnLog_page_logsMatch_allSlots_of_keysFresh schedule fallback entry distinct
      stStore seen ioOk wc platform   mapRow  contents_exact
      reserve72  hco htz    hrange hpair 
      sortTotal sortAdopted dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow
      hrev  htry_arr  hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
       wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
      haw hae returned htg hg4 callLive avail havLive havDead failure dupAbort
      side initial simInitial cost charges exposed d0 verdict own dom b.calls rest s0
      H K rc hfresh A b.work b.submissions b.calls 0 0 0 0 s0 initial.nonces hA (by omega) hsub0)

end AspisRRPage
end
