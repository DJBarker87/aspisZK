import nkmodel.Base
import Cost3.Security
import Cost3.Proved
import Sound.Charges

/-!
# Updated Extractor Cost (`XCOST`) and Per-Proof Soundness Bounds for `V2-PIN-8`

Updates `Cost3` (`docs/v2-128/XCOST3.md`) and `Sound.Charges` / `Closeout7.Bounds7`
for the split-key layout (`139` copy links, `215` active rows, `118` max enabled links,
copy degree `2,832 + 514 = 3,346`):

1. **Metered 139-link check (`checkOneLinkNKM`, `checkLinksNKM`)**:
   meters all `139` split-key copy links over `M` at `139 • checkOneLinkCost`
   (`+6` links = `+438` operations over the `133`-link `Cost.checkWitnessCost`),
   and proves exact equivalence with `differenceNK s (ordered D a) 0 = 0`.
2. **Updated per-acceptance extraction costs (`perAcceptanceCostNK`, `perAcceptanceCostByteNK`)**:
   - Grouped RO (scaled `546/194/194` B leaves): `99,014,690,564` ops (`< 2^37`).
   - Self-contained byte oracle (`C_log_byte = 5,912`): `99,014,419,793` ops (`< 2^37`).
3. **Recomputed per-proof soundness bound (no grinding)**:
   - Copy error `copyCostNK = 469 * (3346 * atom)^2 ≤ Sound.cost .copy` (`< 2^-277`).
   - Exact-field submission bound `R_NK ≤ submitLimit = 7/10 * 2^-133` (`< 2^-133.5`).
   - Staged single-submission bound (`Q = 0, k = 1, L ≤ 1369`):
     `errorNK 0 1 L = factor * submissionNK + J L < 1 / 2^133` (`≈ 2^-133.049`).
   - Updated XCOST3 campaign and multi-extraction bounds (`Q = 0, 2^64, 2^80, 2^96, 2^120`,
     and `k = 2^116` multi-extraction with `poseidonBound < 1/2`).
-/

noncomputable section
namespace V2.NKModel.Cost

open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost2.Security V2.Cost3 V2.Cost3.Security
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Metered 139-link copy check over `M` -/

theorem edgeNK_widths_ok :
    ∀ i : LinkNK, (edgeNK i).src.width = (edgeNK i).dst.width ∧ (edgeNK i).src.width ≤ 24 := by
  decide +kernel

/-- Metered equality check for split-key copy link `i : Fin 139` directly over `M`. -/
def checkOneLinkNKM (s : Statement) (a : Witness M) (i : LinkNK) : CostM Bool := do
  tickCmp 1
  if enabledNK s i then do
    let e := edgeNK i
    let oks ← tabM fun k : Fin 24 =>
      if k.val < e.src.width then do
        let u ← readCellM a e.src.r (e.src.start + k.val)
        let v ← readCellM a e.dst.r (e.dst.start + k.val)
        mEq u v
      else CostM.pure true
    CostM.pure ((List.ofFn oks).all id)
  else CostM.pure true

theorem checkOneLinkNKM_cost_le (s : Statement) (a : Witness M) (i : LinkNK) :
    (checkOneLinkNKM s a i).cost ≤ checkOneLinkCost := by
  unfold checkOneLinkNKM
  simp only [bind_cost, tickCmp]
  apply OpCost.add_le_add (OpCost.le_refl _)
  split
  · simp only [bind_cost, mk_pure_cost, OpCost.add_zero, tabM_cost]
    exact sumFin_le_const fun k => by
      split
      · simp only [bind_cost, readCellM_cost, mEq]; exact OpCost.le_refl _
      · exact OpCost.zero_le _
  · exact OpCost.zero_le _

/-- Metered equality check across all `139` split-key copy links over `M`. -/
def checkLinksNKM (s : Statement) (a : Witness M) : CostM Bool := do
  let oks ← tabM fun i : LinkNK => checkOneLinkNKM s a i
  CostM.pure ((List.ofFn oks).all id)

theorem checkLinksNKM_cost_le (s : Statement) (a : Witness M) :
    (checkLinksNKM s a).cost ≤ 139 • checkOneLinkCost := by
  rw [checkLinksNKM, bind_cost, mk_pure_cost, OpCost.add_zero, tabM_cost]
  exact sumFin_le_const fun i => checkOneLinkNKM_cost_le s a i

private theorem list_all_ofFn_nk {n : ℕ} (f : Fin n → Bool) :
    (List.ofFn f).all id = true ↔ ∀ i : Fin n, f i = true := by
  simp [List.all_eq_true]

theorem checkOneLinkNKM_iff (D : Geometry M F G) (hb : D.b = algebraMap M F)
    (s : Statement) (a : Witness M) (i : LinkNK) :
    (checkOneLinkNKM s a i).val = true ↔
      (enabledNK s i = true →
        patternNK (ordered D a) i (edgeNK i).src = patternNK (ordered D a) i (edgeNK i).dst) := by
  have ⟨hw_eq, hw_le⟩ := edgeNK_widths_ok i
  unfold checkOneLinkNKM
  simp only [bind_val]
  by_cases hon : enabledNK s i = true
  · simp only [hon, ↓reduceIte, bind_val, mk_pure_val, tabM_val, list_all_ofFn_nk, true_implies]
    constructor
    · intro hall
      apply Polynomial.ext
      intro n
      cases n with
      | zero => rw [constantNK, constantNK]
      | succ k =>
        by_cases hk : k < (edgeNK i).src.width
        · have hk' : k < (edgeNK i).dst.width := hw_eq ▸ hk
          rw [coefficientNK _ i (edgeNK i).src k hk, coefficientNK _ i (edgeNK i).dst k hk',
            cell_ordered_eq D hb, cell_ordered_eq D hb]
          have hok := hall ⟨k, by omega⟩
          simp only [hk, ↓reduceIte, bind_val] at hok
          dsimp only [readCellM, readAt, mEq] at hok
          rw [decide_eq_true_eq] at hok
          rw [hok]
        · have hk' : ¬k < (edgeNK i).dst.width := hw_eq ▸ hk
          have h0 (e : Endpoint) (hge : ¬k < e.width) :
              (patternNK (ordered D a) i e).coeff (k + 1) = 0 := by
            rw [patternNK, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
              Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
            have := Finset.mem_range.mp hj; omega
          rw [h0 _ hk, h0 _ hk']
    · intro heq k
      split
      · rename_i hk
        have hk' : k.val < (edgeNK i).dst.width := hw_eq ▸ hk
        have hc := congrArg (fun p : Polynomial F => p.coeff (k.val + 1)) heq
        rw [coefficientNK _ i (edgeNK i).src k.val hk,
          coefficientNK _ i (edgeNK i).dst k.val hk',
          cell_ordered_eq D hb, cell_ordered_eq D hb] at hc
        simp only [bind_val]
        dsimp only [readCellM, readAt, mEq]
        rw [decide_eq_true_eq]
        exact (algebraMap M F).injective hc
      · rfl
  · simp [hon]

theorem checkLinksNKM_iff (D : Geometry M F G) (hb : D.b = algebraMap M F)
    (s : Statement) (a : Witness M) :
    (checkLinksNKM s a).val = true ↔ (baseNK s D).copies a 0 = 0 := by
  simp only [checkLinksNKM, bind_val, mk_pure_val, tabM_val, list_all_ofFn_nk, baseNK]
  change (∀ i : LinkNK, (checkOneLinkNKM s a i).val = true) ↔ differenceNK s (ordered D a) 0 = 0
  unfold differenceNK
  constructor
  · intro h
    have hall : ∀ i : LinkNK, enabledNK s i = true →
        patternNK (ordered D a) i (edgeNK i).src = patternNK (ordered D a) i (edgeNK i).dst :=
      fun i => (checkOneLinkNKM_iff D hb s a i).mp (h i)
    exact ite_eq_left hall
  · intro h i
    split at h
    · rename_i hall
      exact (checkOneLinkNKM_iff D hb s a i).mpr (hall i)
    · exact (one_ne_zero h).elim

/-! ## 2. Updated XCOST3 per-acceptance extraction costs (`+6` links = `+438` ops) -/

/-- Exact incremental cost of the `6` additional copy links (`139 - 133 = 6`). -/
def extraLinkCostNK : OpCost := 6 • checkOneLinkCost

theorem extraLinkCostNK_exact :
    extraLinkCostNK = ⟨0, 0, 0, 150, 288, 0⟩ ∧ extraLinkCostNK.total = 438 :=
  ⟨rfl, rfl⟩

/-- Per-acceptance cost for the split-key grouped-RO extractor on the scaled layout. -/
def perAcceptanceCostNK : OpCost := perAcceptanceCost3 + extraLinkCostNK

/-- Per-acceptance cost for the split-key self-contained byte-oracle extractor. -/
def perAcceptanceCostByteNK : OpCost := perAcceptanceCostByte + extraLinkCostNK

theorem perAcceptanceCostNK_exact :
    perAcceptanceCostNK =
      ⟨8013167078, 8361330724, 16779008, 26822764584, 29225187794, 26575461376⟩ ∧
    perAcceptanceCostNK.fieldOps = 16391276810 ∧
    perAcceptanceCostNK.total = 99014690564 :=
  ⟨rfl, rfl, rfl⟩

theorem perAcceptanceCostByteNK_exact :
    perAcceptanceCostByteNK =
      ⟨8013245891, 8361421345, 16779008, 26822474497, 29225189283, 26575309769⟩ ∧
    perAcceptanceCostByteNK.fieldOps = 16391446244 ∧
    perAcceptanceCostByteNK.total = 99014419793 :=
  ⟨rfl, rfl, rfl⟩

theorem perAcceptanceCostNK_lt_pow37 : perAcceptanceCostNK.total < 2 ^ 37 := by
  rw [perAcceptanceCostNK_exact.2.2]; decide

theorem perAcceptanceCostByteNK_lt_pow37 : perAcceptanceCostByteNK.total < 2 ^ 37 := by
  rw [perAcceptanceCostByteNK_exact.2.2]; decide

def C_acc_nk : ℕ := perAcceptanceCostNK.total
def C_acc_byte_nk : ℕ := perAcceptanceCostByteNK.total

theorem C_acc_nk_eq : C_acc_nk = 99014690564 := perAcceptanceCostNK_exact.2.2
theorem C_acc_byte_nk_eq : C_acc_byte_nk = 99014419793 := perAcceptanceCostByteNK_exact.2.2

/-! ## 3. Recomputed per-proof soundness bound (`< 2^-133`, no grinding) -/

/-- Exact copy-check list charge for the split-key layout: `118 * 24 + 279 + 235 = 3,346`. -/
def copyCostNK : ℚ := 469 * (3346 * atom) ^ 2

theorem copyCostNK_le_charge : copyCostNK ≤ Sound.cost .copy := by
  unfold copyCostNK Sound.cost rowCost
  have ha := atom_nonneg
  have h1 : (3346 : ℚ) * atom ≤ 3724 * atom :=
    mul_le_mul_of_nonneg_right (by norm_num) ha
  have h2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) ha) h1 2
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

theorem copyCostNK_lt_pow277 : copyCostNK < 1 / (2 : ℚ) ^ 277 := by
  have ha : atom ≤ (21 / 20) / (2 : ℚ) ^ 155 := (le_div_iff₀ (by positivity)).mpr atom_scaled
  have h1 := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℚ) ≤ 3346) atom_nonneg)
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℚ) ≤ 3346)) 2
  have h2 : copyCostNK ≤ 469 * (3346 * ((21 / 20) / (2 : ℚ) ^ 155)) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hnum : (469 : ℚ) * (3346 * (21 / 20)) ^ 2 < (2 : ℚ) ^ 33 := by norm_num
  have hpow : ((2 : ℚ) ^ 155) ^ 2 = (2 : ℚ) ^ 33 * (2 : ℚ) ^ 277 := by
    rw [← pow_mul, ← pow_add]
  have h3 : (469 : ℚ) * (3346 * ((21 / 20) / (2 : ℚ) ^ 155)) ^ 2 < 1 / (2 : ℚ) ^ 277 := by
    rw [← mul_div_assoc, div_pow, ← mul_div_assoc, hpow,
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact mul_lt_mul_of_pos_right hnum (by positivity)
  exact h2.trans_lt h3

/-- Per-test soundness charge vector for the split-key layout (`copyCostNK` at `.copy`). -/
def costNK : Test → ℚ
  | .copy => copyCostNK
  | t => Sound.cost t

theorem costNK_le (i : Test) : costNK i ≤ Sound.cost i := by
  cases i
  · exact copyCostNK_le_charge
  all_goals exact le_rfl

theorem costNK_nonneg (i : Test) : 0 ≤ costNK i := by
  cases i
  · unfold costNK copyCostNK; have := atom_nonneg; positivity
  all_goals exact cost_nonneg _

def R_NK : ℚ := ∑ i ∈ tests, costNK i

theorem R_NK_le_R : R_NK ≤ Sound.R :=
  Finset.sum_le_sum fun i _ => costNK_le i

theorem R_NK_le_submitLimit : R_NK ≤ submitLimit :=
  R_NK_le_R.trans submission_bound

/-- Staged single-submission allowance matching `Closeout7.Stages7.submission`:
10 equality challenges, 10 masked rounds, 6 final rounds, 1 of each other test,
plus 1,369 copy/auxiliary allowances. -/
def submissionNK : ℚ :=
  R_NK + 9 * (costNK .equality + costNK .masked) +
    5 * costNK .finalRounds + 1369 * costNK .copy

theorem submissionNK_nonneg : 0 ≤ submissionNK := by
  have hr : 0 ≤ R_NK := Finset.sum_nonneg fun i _ => costNK_nonneg i
  unfold submissionNK
  exact add_nonneg (add_nonneg (add_nonneg hr (mul_nonneg (by norm_num)
    (add_nonneg (costNK_nonneg _) (costNK_nonneg _))))
    (mul_nonneg (by norm_num) (costNK_nonneg _)))
    (mul_nonneg (by norm_num) (costNK_nonneg _))

theorem submissionNK_le : submissionNK ≤ 997 / 1000 * unit133 := by
  have ha : atom ≤ (21 / 20) / (2 : ℚ) ^ 155 := (le_div_iff₀ (by positivity)).mpr atom_scaled
  have hc := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℚ) ≤ 3346) atom_nonneg)
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℚ) ≤ 3346)) 2
  have hr := R_NK_le_submitLimit
  unfold submitLimit unit133 at hr
  unfold submissionNK costNK copyCostNK
  simp only [Sound.cost, rowCost, unit133]
  linarith only [hr, ha, hc]

/-- Combined byte-oracle soundness error for `Q` prior reads, `k` submissions, and
full oracle log length `L`. -/
def errorNK (Q k L : ℕ) : ℚ :=
  factor * ((Q : ℚ) * readLimit + (k : ℚ) * submissionNK) + J L

theorem errorNK_nonneg (Q k L : ℕ) : 0 ≤ errorNK Q k L := by
  have hf : 0 ≤ factor := zero_le_one.trans (by
    unfold factor; exact le_trans (le_max_left _ _) (le_max_left _ _))
  have hs := submissionNK_nonneg
  unfold errorNK J readLimit unit133
  positivity

/-- **Per-proof soundness bound (no grinding)**: for one payment, one submission,
no prior queries (`Q = 0, k = 1`), and log length `L ≤ 1,369`, the soundness error
is strictly below `2^-133` (`≈ 2^-133.049`). -/
theorem errorNK_single {L : ℕ} (hl : L ≤ 1369) : errorNK 0 1 L < unit133 := by
  have hj : J L ≤ J 1369 := by
    unfold J
    have hh := Nat.choose_le_choose 2 hl
    gcongr
  have hf : factor ≤ 1001 / 1000 := by linarith only [factor_small]
  have h := mul_le_mul hf submissionNK_le submissionNK_nonneg (by norm_num)
  simp only [errorNK, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
  refine (add_le_add h hj).trans_lt ?_
  rw [J, Nat.choose_two_right, unit133]
  norm_num

/-! ## 4. Updated XCOST3 campaign and multi-extraction bounds for `V2-PIN-8` -/

def combinedBoundSharedNK (Q A k h U : ℕ) : ℚ :=
  (Q : ℚ) * readLimit + (k : ℚ) * submitLimit +
    J (totalOracleCalls Q A k) + poseidonBound (U + C_log * totalOracleCalls Q A k + C_acc_nk * k) h

def fullByteOracleBoundNK (Q k h U : ℕ) : ℚ :=
  (Q : ℚ) * (factor * readLimit) + J Q +
    poseidonBound (U + C_log_byte * Q + C_acc_byte_nk * k) h

/-- Fresh submission (`Q = 0, k = 1, h = 1`) with baseline adversary work `U = 3840 * 1369`:
strictly below `(701 / 1000) * 2^-133 < 2^-133` (`≈ 133.51` bits). -/
theorem fresh_submission_133_bits_nk :
    combinedBoundSharedNK 0 0 1 1 (baselineAdversaryWork 0 0 1) < (701 / 1000 : ℚ) * unit133 ∧
    combinedBoundSharedNK 0 0 1 1 (baselineAdversaryWork 0 0 1) < 1 / (2 : ℚ) ^ 133 := by
  let n : ℕ := baselineAdversaryWork 0 0 1 + C_log * totalOracleCalls 0 0 1 + C_acc_nk * 1
  have hle : (n : ℚ) ≤ 1 * (2 : ℚ) ^ 37 := by
    have hn : n ≤ 2 ^ 37 := by
      dsimp only [n, baselineAdversaryWork, totalOracleCalls]
      rw [C_log_eq, C_acc_nk_eq]; decide
    exact_mod_cast (by simpa using hn : n ≤ 1 * 2 ^ 37)
  have hdom37 : (1 : ℚ) * (2 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 300 := by
    rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
  have hp : poseidonBound n 1 < 1 / (2 : ℚ) ^ 233 :=
    poseidonBound_lt_scaled (n : ℚ) 1 37 233 3 ⟨n, rfl⟩ hle (by norm_num) (by norm_num)
      hdom37 (by norm_num) (by decide) n rfl
  have h1 : combinedBoundSharedNK 0 0 1 1 (baselineAdversaryWork 0 0 1) <
      (701 / 1000 : ℚ) * unit133 := by
    unfold combinedBoundSharedNK submitLimit J unit133 totalOracleCalls
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, Nat.choose_two_right]
    have hgap : ((1369 * 1 * (1369 * 1 - 1) / 2 : ℕ) + (1369 * 1 : ℕ) * ((1369 * 1 : ℕ) + 1) : ℚ) / 2 ^ 256 +
        1 / (2 : ℚ) ^ 233 < (1 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133) := by norm_num
    have hp' : poseidonBound (baselineAdversaryWork 0 0 1 + C_log * (1369 * 1) + C_acc_nk * 1) 1 < 1 / (2 : ℚ) ^ 233 := by
      simpa [n, totalOracleCalls] using hp
    linarith
  exact ⟨h1, h1.trans (by unfold unit133; norm_num)⟩

/-- Multi-extraction at `k = 2^116` (`Q = 0, h = 1`, with adversary work `U = 3840 * 1369 * k`):
the Poseidon2 collision/preimage term remains strictly below `1/2` for both split-key extractors. -/
theorem multi_extraction_nk :
    let k := 2 ^ 116
    let U := 3840 * 1369 * k
    poseidonBound (U + C_log * (1369 * k) + C_acc_nk * k) 1 < 1 / 2 ∧
    poseidonBound (U + C_log_byte * (1369 * k) + C_acc_byte_nk * k) 1 < 1 / 2 := by
  have boundOf (coeff : ℕ) (hc : coeff ≤ 100000000000) :
      poseidonBound (coeff * 2 ^ 116) 1 < 1 / 2 := by
    let n : ℕ := coeff * 2 ^ 116
    have hle : (n : ℚ) ≤ (3 / 4 : ℚ) * (2 : ℚ) ^ 153 := by
      have h1 : (coeff : ℚ) ≤ (3 / 4 : ℚ) * (2 : ℚ) ^ 37 := by
        have hq : (coeff : ℚ) ≤ 100000000000 := by exact_mod_cast hc
        linarith [show (100000000000 : ℚ) ≤ (3 / 4 : ℚ) * (2 : ℚ) ^ 37 by norm_num]
      calc (n : ℚ) = (coeff : ℚ) * (2 : ℚ) ^ 116 := by
            simp only [n, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ((3 / 4 : ℚ) * (2 : ℚ) ^ 37) * (2 : ℚ) ^ 116 := by
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (3 / 4 : ℚ) * (2 : ℚ) ^ 153 := by
            rw [mul_assoc, ← pow_add]
    have hdom : (3 / 4 : ℚ) * (2 : ℚ) ^ 153 ≤ (2 : ℚ) ^ 300 := by
      calc (3 / 4 : ℚ) * (2 : ℚ) ^ 153 ≤ 1 * (2 : ℚ) ^ 153 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℚ) ^ 153 := one_mul _
        _ ≤ (2 : ℚ) ^ 300 := pow_le_pow_right₀ (by norm_num) (by decide)
    have h10 : 10 * (3 / 4 : ℚ) ≤ (2 : ℚ) ^ 153 := by
      calc 10 * (3 / 4 : ℚ) ≤ (2 : ℚ) ^ 4 := by norm_num
        _ ≤ (2 : ℚ) ^ 153 := pow_le_pow_right₀ (by norm_num) (by decide)
    simpa only [pow_one] using poseidonBound_lt_scaled (n : ℚ) (3 / 4) 153 1 3
      ⟨n, rfl⟩ hle (by norm_num) h10 hdom (by norm_num) (by decide) n rfl
  constructor
  · have heq : 3840 * 1369 * 2 ^ 116 + C_log * (1369 * 2 ^ 116) + C_acc_nk * 2 ^ 116 =
        (3840 * 1369 + C_log * 1369 + C_acc_nk) * 2 ^ 116 := by ring
    rw [heq]
    exact boundOf _ (by rw [C_log_eq, C_acc_nk_eq]; decide)
  · have heq : 3840 * 1369 * 2 ^ 116 + C_log_byte * (1369 * 2 ^ 116) + C_acc_byte_nk * 2 ^ 116 =
        (3840 * 1369 + C_log_byte * 1369 + C_acc_byte_nk) * 2 ^ 116 := by ring
    rw [heq]
    exact boundOf _ (by rw [C_log_byte_eq, C_acc_byte_nk_eq]; decide)

#print axioms checkOneLinkNKM_cost_le
#print axioms checkLinksNKM_cost_le
#print axioms checkLinksNKM_iff
#print axioms perAcceptanceCostNK_exact
#print axioms perAcceptanceCostByteNK_exact
#print axioms perAcceptanceCostNK_lt_pow37
#print axioms perAcceptanceCostByteNK_lt_pow37
#print axioms copyCostNK_le_charge
#print axioms copyCostNK_lt_pow277
#print axioms submissionNK_le
#print axioms errorNK_single
#print axioms fresh_submission_133_bits_nk
#print axioms multi_extraction_nk
end V2.NKModel.Cost
