import I3PublicDigestCompleteModel
import CompilerRowBoolean22
import CompilerRowSchedulePacked26
import CompilerRowPoseidonColumnsAgree25
import CompilerRowValueOpenSummand23
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

/-- The compiler's bank cells at `row`, lanes `start .. start + 7`, equal the expected digest (with the node tweak
added to the last lane when `tweak`), as the terminal's digest binding expects. -/
def BankDigest27 (c : I1.Compilation) (row start : Nat) (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool) : Prop :=
  ∀ k, k < 8 → baseToQ (absM31 (I2.bankWord9 c (start + k) row)) = digestExpectedField expected tweak k

theorem digestPrefix_eval27 (old p : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact) (start : Nat)
    (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool) (x : QM31Exact) (n j : Nat) :
    (digestPrefixPolynomial old p s start expected tweak n j).eval x =
      (old j).eval x + (if j < n then s.eval x * ((p (start + j)).eval x - digestExpectedField expected tweak j) else 0) := by
  induction n generalizing j with
  | zero => simp [digestPrefixPolynomial]
  | succ n ih =>
    rw [digestPrefixPolynomial_succ, updatePolynomial]
    by_cases hj : j = n
    · subst hj
      simp only [if_true, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Nat.lt_succ_self, lt_irrefl, if_false]
    · rw [if_neg hj, ih j]
      have : (j < n + 1) ↔ (j < n) := by omega
      simp only [this]

theorem digest_prefix_zero27 (old p : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact) (start : Nat)
    (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool) (x : QM31Exact) (row r0 : Nat)
    (ho : ∀ j, j < 8 → (old j).eval x = 0) (hs : s.eval x = if row = r0 then 1 else 0)
    (hz : row = r0 → ∀ k, k < 8 → (p (start + k)).eval x = digestExpectedField expected tweak k) :
    ∀ j, j < 8 → (digestPrefixPolynomial old p s start expected tweak 8 j).eval x = 0 := by
  intro j hj
  rw [digestPrefix_eval27, ho j hj, if_pos hj]
  by_cases h : row = r0
  · rw [hs, if_pos h, hz h j hj]; simp
  · rw [hs, if_neg h]; simp

theorem digest_prefix_bank_zero27 (c : I1.Compilation) (columns : QColumns) (hag : ColumnsAgreePoseidon25 columns c)
    (point z old : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (ho : ∀ j, j < 8 → (old j).eval x = 0) (rowU : Usize) (hrow : rowU.val < 912 ∧ rowU.val % 16 ≤ 12)
    (start : Nat) (hstart : start ≤ 8) (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool)
    (hbank : r0 = rowU.val → BankDigest27 c rowU.val start expected tweak) :
    ∀ j, j < 8 → (digestPrefixPolynomial old z
      (rowSelectorPolynomial (pointHighPolynomial point) (pointLowPolynomial point) rowU) start expected tweak 8 j).eval x = 0 := by
  refine digest_prefix_zero27 old z _ start expected tweak x rowU.val r0 ho
    (rowSelector_boolean point x r0 hr0 hp rowU) ?_
  intro hr k hk
  have e : (z (start + k)).eval x = colCell23 columns (start + k) r0 := by
    rw [hz (start + k) (by omega), claimAt_eval23 columns point x r0 hr0 hp 0 (start + k) (by omega) (by omega),
      statementRow23_zero]
  rw [e, ← hr, hag (start + k) rowU.val ⟨by omega, hrow.1, hrow.2⟩]
  exact hbank hr.symm k hk

theorem digestPublicRow_val27 (platform : I1.PlatformWord64) (block lane : Usize) (hb : block.val ≤ 60)
    (hl : lane.val ≤ 15) : (digestPublicRow block lane).val = block.val * 16 + lane.val := by
  unfold digestPublicRow
  have h1 := I2.wrap_mul_small platform block 16#usize (by simp; omega)
  have h2 := I2.wrap_add_small platform (Usize.wrapping_mul block 16#usize) lane (by rw [h1]; simp; omega)
  rw [h2, h1]; simp

theorem digestBlockWord_val27 (platform : I1.PlatformWord64) (m : Nat) (hm : m ≤ 20) :
    (digestBlockWord m).val = 34 + m := by
  unfold digestBlockWord
  have hl := digest_level_word platform m hm
  rw [I2.wrap_add_small platform _ _ (by rw [hl]; simp; omega), hl]
  simp

theorem digestEmptyRow_val27 (platform : I1.PlatformWord64) (m : Nat) (hm : m ≤ 20) :
    (digestEmptyRow m).val = (34 + m) * 16 := by
  unfold digestEmptyRow
  have hb := digestBlockWord_val27 platform m hm
  rw [I2.wrap_mul_small platform _ _ (by rw [hb]; simp; omega), hb]
  simp

theorem digestFrontierRow_val27 (platform : I1.PlatformWord64) (m : Nat) (hm : m ≤ 20) :
    (digestFrontierRow m).val = (34 + m) * 16 + 12 := by
  unfold digestFrontierRow
  have hb := digestEmptyRow_val27 platform m hm
  rw [I2.wrap_add_small platform _ _ (by rw [hb]; simp; omega), hb]
  simp

/-- The cell facts the digest lanes need, in terms of the compiler's bank (one row per binding). -/
structure DigestCells27 (c : I1.Compilation) (sp : DigestPublic) : Prop where
  anchor : BankDigest27 c 907 0 sp.anchor false
  nullifier : BankDigest27 c 427 0 sp.nullifier false
  recipient : ∀ a, sp.recipient = some a → BankDigest27 c 475 0 a false
  change : BankDigest27 c 523 0 sp.change false
  walkEmpty : ∀ m, m < 20 → digestEmptyChoice sp.transition.live_snapshot m →
    BankDigest27 c ((34 + m) * 16) 8 (publicEmptyTable[m]!) true
  walkFrontier : ∀ m, m < 20 → ¬ digestEmptyChoice sp.transition.live_snapshot m →
    BankDigest27 c ((34 + m) * 16 + 12) 0 (sp.transition.live_snapshot.frontier[m]!) false
  root : BankDigest27 c 859 0 sp.transition.candidate_afterstate.next_root false
  carry : ∀ k, (digestCarryWord sp.transition.live_snapshot.next_pair_index).val = k → k < 20 →
    BankDigest27 c ((33 + k) * 16 + 11) 0 (sp.transition.candidate_afterstate.next_frontier[k]!) false

section top
variable (platform : I1.PlatformWord64) (c : I1.Compilation) (sp : DigestPublic) (hc : DigestCells27 c sp)
  (columns : QColumns) (hag : ColumnsAgreePoseidon25 columns c)
  (point z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
  (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
  (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)

include platform hag hz hp hr0 in
theorem binding_zero27 (old : Nat → Polynomial QM31Exact) (ho : ∀ j, j < 8 → (old j).eval x = 0)
    (block lane : Usize) (hb : block.val ≤ 56) (hl : lane.val ≤ 12) (expected : Array aspis_core.field.M31 8#usize)
    (hbank : r0 = block.val * 16 + lane.val → BankDigest27 c (block.val * 16 + lane.val) 0 expected false) :
    ∀ j, j < 8 → (digestPublicBindingPolynomial (pointHighPolynomial point) (pointLowPolynomial point) z old block lane
      expected j).eval x = 0 := by
  unfold digestPublicBindingPolynomial
  have hv := digestPublicRow_val27 platform block lane (by omega) (by omega)
  refine digest_prefix_bank_zero27 c columns hag point z old x r0 hr0 hp hz ho _ ⟨by rw [hv]; omega, ?_⟩ 0 (by omega)
    expected false (by rw [hv]; exact hbank)
  rw [hv]; omega

include platform hc hag hz hp hr0 in
theorem append_zero27 (old : Nat → Polynomial QM31Exact) (ho : ∀ j, j < 8 → (old j).eval x = 0) (m : Nat) (hm : m < 20) :
    ∀ j, j < 8 → (digestAppendPolynomial sp.transition.live_snapshot (pointHighPolynomial point)
      (pointLowPolynomial point) z old m j).eval x = 0 := by
  unfold digestAppendPolynomial
  have hl := digest_level_word platform m (by omega)
  split_ifs with h
  · rw [hl]
    have hr := digestEmptyRow_val27 platform m (by omega)
    refine digest_prefix_bank_zero27 c columns hag point z old x r0 hr0 hp hz ho _ ⟨by rw [hr]; omega, by rw [hr]; omega⟩
      8 (by omega) _ true (fun e => ?_)
    rw [hr] at e ⊢
    exact hc.walkEmpty m hm h
  · rw [hl]
    have hr := digestFrontierRow_val27 platform m (by omega)
    refine digest_prefix_bank_zero27 c columns hag point z old x r0 hr0 hp hz ho _ ⟨by rw [hr]; omega, by rw [hr]; omega⟩
      0 (by omega) _ false (fun e => ?_)
    rw [hr] at e ⊢
    exact hc.walkFrontier m hm h

include platform hc hag hz hp hr0 in
theorem walk_zero27 (old : Nat → Polynomial QM31Exact) (ho : ∀ j, j < 8 → (old j).eval x = 0) :
    ∀ n, n ≤ 20 → ∀ j, j < 8 → (digestWalkPolynomial sp.transition.live_snapshot (pointHighPolynomial point)
      (pointLowPolynomial point) z old n j).eval x = 0 := by
  intro n
  induction n with
  | zero => intro _ j hj; exact ho j hj
  | succ n ih =>
    intro hn j hj
    exact append_zero27 platform c sp hc columns hag point z x r0 hr0 hp hz _ (ih (by omega)) n (by omega) j hj

include platform hc hag hz hp hr0 in
theorem public_digest_zero27 :
    ∀ j, j < 8 → (publicDigestPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z j).eval x = 0 := by
  classical
  have bind := fun (old : Nat → Polynomial QM31Exact) ho (block lane : Usize) hb hl expected hbank =>
    binding_zero27 platform c columns hag point z x r0 hr0 hp hz old ho block lane hb hl expected hbank
  have a1 : ∀ j, j < 8 → (digestAnchorPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z j).eval x = 0 := by
    unfold digestAnchorPolynomial
    exact bind (fun _ => 0) (fun _ _ => by simp) 56#usize 11#usize (by decide) (by decide) sp.anchor (fun e => hc.anchor)
  have a2 : ∀ j, j < 8 → (digestNullifierPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z j).eval x = 0 := by
    unfold digestNullifierPolynomial
    exact bind _ (fun j hj => a1 j hj) 26#usize 11#usize (by decide) (by decide) sp.nullifier (fun e => hc.nullifier)
  have a3 : ∀ j, j < 8 → (digestRecipientPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z j).eval x = 0 := by
    unfold digestRecipientPolynomial
    cases hrc : sp.recipient with
    | none => exact a2
    | some a => exact bind _ (fun j hj => a2 j hj) 29#usize 11#usize (by decide) (by decide) a (fun e => hc.recipient a hrc)
  have a4 : ∀ j, j < 8 → (digestPublicPrefixPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z j).eval x = 0 := by
    unfold digestPublicPrefixPolynomial
    exact bind _ (fun j hj => a3 j hj) 32#usize 11#usize (by decide) (by decide) sp.change (fun e => hc.change)
  have a5 := walk_zero27 platform c sp hc columns hag point z x r0 hr0 hp hz _ (fun j hj => a4 j hj) 20 (by omega)
  have a6 : ∀ j, j < 8 → (digestPublicRootPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z j).eval x = 0 := by
    unfold digestPublicRootPolynomial
    exact bind _ a5 53#usize 11#usize (by decide) (by decide) _ (fun e => hc.root)
  unfold publicDigestPolynomial
  split_ifs with hcar
  · have hcv : (digestCarryWord sp.transition.live_snapshot.next_pair_index).val < 20 := hcar
    have hb : (Usize.wrapping_add 33#usize (digestCarryWord sp.transition.live_snapshot.next_pair_index)).val =
        33 + (digestCarryWord sp.transition.live_snapshot.next_pair_index).val := by
      rw [I2.wrap_add_small platform _ _ (by simp; omega)]; simp
    refine bind _ a6 _ 11#usize (by rw [hb]; omega) (by decide) _ (fun e => ?_)
    rw [hb]
    have := hc.carry _ rfl hcv
    simpa [Nat.add_mul, mul_comm] using this
  · exact a6
end top

#print axioms digestPrefix_eval27
#print axioms digest_prefix_zero27
#print axioms digest_prefix_bank_zero27
#print axioms digestPublicRow_val27
#print axioms binding_zero27
#print axioms append_zero27
#print axioms walk_zero27
#print axioms public_digest_zero27
end I3
