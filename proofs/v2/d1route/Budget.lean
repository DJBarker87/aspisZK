import d1route.Adaptive
import d1sound.Enclosure

noncomputable section
namespace V2Model.D1Route.BudgetModel
open FG FG.Capacity FG.Chain FG.Routed Redirect3 V2.Redirect2 V2.Campaign V2.Cost2.Security
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512

/-! ## Lean `Budget` and `Costed` receipts for tabulated, origin-filtered `findOpening` -/

/-- Build a `FG.Routed.Budget` receipt at total work `Q + auxCeiling n h k D T` from explicit
primitive-call lists for the public permutation log, caller, honest-proof simulator, setup,
tabulated searches (`collision` and origin-filtered `findOpening`), and batch extractor. -/
def derivedBudget {m a n k D T Q : ℕ} {O : Type} (c : Reader m a O)
    (caller sim setup search batch : PubView m a → Oracle → List (Work.Call k))
    (callerPaid : ∀ v π,
      (c.log (c.play v π)).length + Work.charge (caller v π) + (a + 5 * m) ≤ Q)
    (simPaid : ∀ v π, Work.charge (sim v π) ≤ 2972 * n)
    (setupPaid : ∀ v π, Work.charge (setup v π) ≤ 3 * D + a + 6 * n)
    (searchPaid : ∀ v π, Work.charge (search v π) ≤ 2 * (T + k) + 3 * (k + T))
    (batchPaid : ∀ v π, Work.charge (batch v π) ≤ 57 * k)
    (inRegime : Q + auxCeiling n a k D T < 2 ^ 128) :
    Budget c (Q + auxCeiling n a k D T) k where
  extra v π := ⟨caller v π, sim v π ++ setup v π ++ search v π, batch v π⟩
  paid v π := by
    have hlog :
        Work.charge ((c.log (c.play v π)).map fun _ => Work.Call.permute (k := k) .outside) =
          (c.log (c.play v π)).length := by
      simp [Work.charge, Work.price, List.map_const']
    unfold cost Work.Receipt.total auxCeiling
    rw [hlog]
    simp only [charge_append]
    have h1 := callerPaid v π
    have h2 := simPaid v π
    have h3 := setupPaid v π
    have h4 := searchPaid v π
    have h5 := batchPaid v π
    omega
  regime := inRegime

/-- Discharge all three `Costed` fields of `D1Route.Checks` at `u = auxCeiling n h k D T`
directly from per-sample `AuxReceipt` call logs. -/
def checks_of_auxReceipt {I V : Type} {h n r k Q D T : ℕ} {curve : ℕ → ℚ}
    (g : Game d1 I V h n r k) (W : Wallet g) (p : Pin.Pool g)
    (reg : Registry g W p) (law : PMF (Keys h))
    (salt : Runs (Sample h n r) (Tag × Tag) k)
    (null : Runs (Sample h n r) NullifierPair k)
    (binding : Runs (Sample h n r) (Opening × Opening) k)
    (salts : CR salt (SaltFamilyCR_24 d1) 6 (inRange saltCRBound))
    (serials : CR null NullifierHashCR_24 4 (inRange crBound))
    (secure : CR binding Opening.collide 6 (inRange curve))
    (rec : ∀ z, AuxReceipt g (recovery g W) Q D T z)
    (runSalt : salt (Live.simTapeJoint law n r)
      (active g W (reduceSalt ∘ (history g W p reg).ledger))
      (fun z => saltReceipt g (recovery g W) (rec z)))
    (runNull : null (Live.simTapeJoint law n r)
      (active g W (collision ∘ inputs g (recovery g W)))
      (fun z => nfReceipt g (recovery g W) (rec z)))
    (runBind : binding (Live.simTapeJoint law n r)
      (active g W (findOpening g (recovery g W) (history g W p reg) (spends g W)))
      (fun z => openingReceipt g (recovery g W) (history g W p reg) (spends g W) (rec z)))
    (range : Q + auxCeiling n h k D T + 6 < 2 ^ 128) :
    Checks g W p reg law Q (auxCeiling n h k D T) curve where
  salt := salt
  null := null
  binding := binding
  salts := salts
  serials := serials
  secure := secure
  saltCalls := ⟨fun z => saltReceipt g (recovery g W) (rec z), runSalt, fun z =>
    ⟨(rec z).callerLe, (receipts_bound g (recovery g W) (history g W p reg) (spends g W) (rec z)).1⟩⟩
  nullCalls := ⟨fun z => nfReceipt g (recovery g W) (rec z), runNull, fun z =>
    ⟨(rec z).callerLe, (receipts_bound g (recovery g W) (history g W p reg) (spends g W) (rec z)).2.1⟩⟩
  bindingCalls := ⟨fun z => openingReceipt g (recovery g W) (history g W p reg) (spends g W) (rec z),
    runBind, fun z =>
    ⟨(rec z).callerLe, (receipts_bound g (recovery g W) (history g W p reg) (spends g W) (rec z)).2.2⟩⟩
  range := range

/-! ## Exact component breakdown and derived bounds at `uDerived = 3,229,614,080` -/

local notation "N0" => (2 ^ 20 : ℕ)
local notation "Q64" => (2 ^ 64 : ℕ)
local notation "Q96" => (2 ^ 96 : ℕ)
local notation "Q127" => (2 ^ 127 : ℕ)
local notation "UD" => uDerived

theorem uDerived_breakdown :
    2972 * N0 = 3116367872 ∧
    57 * N0 = 59768832 ∧
    3 * (8 * N0) + N0 + 6 * N0 = 32505856 ∧
    2 * (3 * N0 + N0) = 8388608 ∧
    3 * (N0 + 3 * N0) = 12582912 ∧
    UD = 3229614080 ∧
    UD = 3080 * N0 ∧
    UD = 385 * 2 ^ 23 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, uDerived_eq, ?_, ?_⟩ <;>
    rw [uDerived_eq] <;> decide

/-- Exact bit-width enclosure:
`31.5882 < 537/17 < log2(uDerived) < 1232/39 < 31.5898 < 31.6`, and
`23.583 < 283/12 < log2(findOpeningMax) < 401/17 < 23.589`. -/
theorem uDerived_bits :
    2 ^ 146 < (385 : ℕ) ^ 17 ∧
    (385 : ℕ) ^ 39 < 2 ^ 335 ∧
    (385 : ℕ) ^ 10 < 2 ^ 86 ∧
    UD < 2 ^ 32 ∧
    2 ^ 19 < (3 : ℕ) ^ 12 ∧
    (3 : ℕ) ^ 17 < 2 ^ 27 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  rw [uDerived_eq]
  norm_num

private theorem exclEq (m t : ℕ) (le : m ≤ t) :
    exclusions m (t - m) = 2 * m * t + 1 := by
  have e := Nat.sub_add_cancel le
  unfold exclusions
  calc
    _ = 2 * m * (t - m + m) + 1 := by ring
    _ = _ := by rw [e]

theorem key64Derived :
    Q64 + UD + 6 < 2 ^ 128 ∧
    (1 : ℝ) / 2 ^ 99 < keyCost (N0 + 5 * N0) N0 N0 (Q64 + UD) 6 ∧
    keyCost (N0 + 5 * N0) N0 N0 (Q64 + UD) 6 < (1 : ℝ) / 2 ^ 98 := by
  unfold keyCost
  rw [uDerived_eq, exclEq _ _ (by norm_num)]
  norm_num [V2.Sound.p]

theorem collision64Derived :
    (crBound (Q64 + UD + 4) : ℝ) < (1 : ℝ) / 2 ^ 181 ∧
    (saltCRBound (Q64 + UD + 6) : ℝ) < (1 : ℝ) / 2 ^ 179 := by
  have a : crBound (Q64 + UD + 4) < (1 : ℚ) / 2 ^ 181 := by
    rw [uDerived_eq, crBound, ite_eq_left (by norm_num [pM]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM])
  have b : saltCRBound (Q64 + UD + 6) < (1 : ℚ) / 2 ^ 179 := by
    rw [uDerived_eq, saltCRBound, ite_eq_left (by norm_num [pM]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM])
  exact ⟨by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr a,
    by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr b⟩

theorem key96Derived :
    Q96 + UD + 6 < 2 ^ 128 ∧
    (1 : ℝ) / 2 ^ 67 < keyCost (N0 + 5 * N0) N0 N0 (Q96 + UD) 6 ∧
    keyCost (N0 + 5 * N0) N0 N0 (Q96 + UD) 6 < (1 : ℝ) / 2 ^ 66 := by
  unfold keyCost
  rw [uDerived_eq, exclEq _ _ (by norm_num)]
  norm_num [V2.Sound.p]

theorem collision96Derived :
    (crBound (Q96 + UD + 4) : ℝ) < (1 : ℝ) / 2 ^ 117 ∧
    (saltCRBound (Q96 + UD + 6) : ℝ) < (1 : ℝ) / 2 ^ 115 := by
  have a : crBound (Q96 + UD + 4) < (1 : ℚ) / 2 ^ 117 := by
    rw [uDerived_eq, crBound, ite_eq_left (by norm_num [pM]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM])
  have b : saltCRBound (Q96 + UD + 6) < (1 : ℚ) / 2 ^ 115 := by
    rw [uDerived_eq, saltCRBound, ite_eq_left (by norm_num [pM]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM])
  exact ⟨by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr a,
    by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr b⟩

theorem key127Derived :
    Q127 + UD + 6 < 2 ^ 128 ∧
    (1 : ℝ) / 2 ^ 36 < keyCost (N0 + 5 * N0) N0 N0 (Q127 + UD) 6 ∧
    keyCost (N0 + 5 * N0) N0 N0 (Q127 + UD) 6 < (1 : ℝ) / 2 ^ 35 := by
  unfold keyCost
  rw [uDerived_eq, exclEq _ _ (by norm_num)]
  norm_num [V2.Sound.p]

theorem collision127Derived :
    (crBound (Q127 + UD + 4) : ℝ) < (1 : ℝ) / 2 ^ 55 ∧
    (saltCRBound (Q127 + UD + 6) : ℝ) < (1 : ℝ) / 2 ^ 53 := by
  have a : crBound (Q127 + UD + 4) < (1 : ℚ) / 2 ^ 55 := by
    rw [uDerived_eq, crBound, ite_eq_left (by norm_num [pM]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM])
  have b : saltCRBound (Q127 + UD + 6) < (1 : ℚ) / 2 ^ 53 := by
    rw [uDerived_eq, saltCRBound, ite_eq_left (by norm_num [pM]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM])
  exact ⟨by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr a,
    by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr b⟩

theorem pairKey96Derived :
    keyCost (1 + 5 * 2) 1 2 (Q96 + UD) 6 =
      ((22 * (Q96 + UD) + 3 : ℕ) : ℝ) / ((V2.Sound.p ^ 6 : ℕ) : ℝ) ∧
    keyCost (1 + 5 * 2) 1 2 (Q96 + UD) 6 < (1 : ℝ) / 2 ^ 85 := by
  constructor
  · unfold keyCost
    rw [exclEq _ _ (by rw [uDerived_eq]; norm_num)]
  · unfold keyCost
    rw [uDerived_eq, exclEq _ _ (by norm_num)]
    norm_num [V2.Sound.p]

/-- D1 recovery error at `n = 2^20`, `Q = 2^96` using the D1 215-row privacy enclosure. -/
theorem error96D1 :
    (1 : ℝ) / 2 ^ 38 < Work.error N0 Q96 ∧ Work.error N0 Q96 < (1 : ℝ) / 2 ^ 37 := by
  have privLo : (0 : ℝ) ≤ pin3PrivacyBound N0 Q96 0 0 := privacyNonneg N0 Q96
  have privHi : pin3PrivacyBound N0 Q96 0 0 < (1 : ℝ) / 2 ^ 130 := by
    rw [Live.pin3PrivacyBound_eq]
    exact zeroAllowancesD1.2.trans (by norm_num)
  have one : (1 : ℚ) ≤ V2.Sound.RO.factor := le_max_of_le_left (le_max_left _ _)
  have up : V2.Sound.RO.factor < 1 + 1 / (2 : ℚ) ^ 95 := by
    linarith only [V2.Sound.RO.factor_small]
  have pos : 0 < V2.Sound.readLimit := by
    unfold V2.Sound.readLimit V2.Sound.unit133
    positivity
  have pairLo : (659 / 1000 : ℚ) / 2 ^ 133 ≤ V2.Sound.RO.factor * V2.Sound.readLimit :=
    le_trans (by norm_num [V2.Sound.readLimit, V2.Sound.unit133]) (mul_le_mul_of_nonneg_right one pos.le)
  have pairHi : V2.Sound.RO.factor * V2.Sound.readLimit < (6590001 / 10000000 : ℚ) / 2 ^ 133 :=
    (mul_lt_mul_of_pos_right up pos).trans_le (by norm_num [V2.Sound.readLimit, V2.Sound.unit133])
  have rbLo : (659 / 1000 : ℝ) / 2 ^ 133 ≤ ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr pairLo
  have rbHi : ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) < (6590001 / 10000000 : ℝ) / 2 ^ 133 := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr pairHi
  have low := mul_le_mul_of_nonneg_left rbLo (Nat.cast_nonneg (α := ℝ) (Q96 + 1124 * N0))
  have high := mul_lt_mul_of_pos_left rbHi (show (0 : ℝ) < ((Q96 + 1124 * N0 : ℕ) : ℝ) by positivity)
  unfold Work.error Work.algebra
  constructor
  · refine lt_of_lt_of_le ?_ (add_le_add (add_le_add privLo le_rfl) (add_le_add low le_rfl))
    norm_num [Work.birthday, Work.marked, Work.coupling, Nat.choose_two_right, V2.Sound.RO.radix]
  · refine lt_trans (add_lt_add (add_lt_add_left privHi _) (add_lt_add_left high _)) ?_
    norm_num [Work.birthday, Work.marked, Work.coupling, Nat.choose_two_right, V2.Sound.RO.radix]

theorem d1Route96Derived (curve : ℕ → ℚ) (cm : (curve (Q96 + UD + 6) : ℝ) < (1 : ℝ) / 2 ^ 115) :
    fullBound N0 Q96 UD 6 (keyCost (N0 + 5 * N0) N0 N0 (Q96 + UD) 6) curve < (1 : ℝ) / 2 ^ 37 := by
  refine (min_le_right _ _).trans_lt ?_
  have h1 := error96D1.2
  have h2 := key96Derived.2.2
  have h3 := collision96Derived.1
  have h4 := collision96Derived.2
  have hsum : Work.error N0 Q96 < (66 : ℝ) / 100 / 2 ^ 37 := by
    have privHi : pin3PrivacyBound N0 Q96 0 0 < (1 : ℝ) / 2 ^ 130 := by
      rw [Live.pin3PrivacyBound_eq]
      exact zeroAllowancesD1.2.trans (by norm_num)
    have up : V2.Sound.RO.factor < 1 + 1 / (2 : ℚ) ^ 95 := by
      linarith only [V2.Sound.RO.factor_small]
    have pos : 0 < V2.Sound.readLimit := by
      unfold V2.Sound.readLimit V2.Sound.unit133
      positivity
    have pairHi : V2.Sound.RO.factor * V2.Sound.readLimit < (6590001 / 10000000 : ℚ) / 2 ^ 133 :=
      (mul_lt_mul_of_pos_right up pos).trans_le (by norm_num [V2.Sound.readLimit, V2.Sound.unit133])
    have rbHi : ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) < (6590001 / 10000000 : ℝ) / 2 ^ 133 := by
      simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr pairHi
    have high := mul_lt_mul_of_pos_left rbHi (show (0 : ℝ) < ((Q96 + 1124 * N0 : ℕ) : ℝ) by positivity)
    unfold Work.error Work.algebra
    refine lt_trans (add_lt_add (add_lt_add_left privHi _) (add_lt_add_left high _)) ?_
    norm_num [Work.birthday, Work.marked, Work.coupling, Nat.choose_two_right, V2.Sound.RO.radix]
  linarith

#print axioms derivedBudget
#print axioms checks_of_auxReceipt
#print axioms uDerived_breakdown
#print axioms uDerived_bits
#print axioms key64Derived
#print axioms collision64Derived
#print axioms key96Derived
#print axioms collision96Derived
#print axioms key127Derived
#print axioms collision127Derived
#print axioms pairKey96Derived
#print axioms error96D1
#print axioms d1Route96Derived
end V2Model.D1Route.BudgetModel
