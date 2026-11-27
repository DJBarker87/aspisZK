import CompilerRowScheduleEval26
import CompilerRowScheduleRows26
import CompilerRowPoseidonColumnsAgree25
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem u32cast26 (v : U32) (m : Nat) (h : v.val = m) : ((v.val : Nat) : QM31Exact) = (m : QM31Exact) := by rw [h]

theorem zero_cast26 (v : U32) (h : v = 0#u32) : ((v.val : Nat) : QM31Exact) = 0 := by
  rw [h]; simp

theorem v_own26 : (1095958529#u32).val = 1095958529 := by decide
theorem v_note26 : (1095958531#u32).val = 1095958531 := by decide
theorem v_nul26 : (1095958530#u32).val = 1095958530 := by decide
theorem v_8_26 : (8#u32).val = 8 := by decide
theorem v_18_26 : (18#u32).val = 18 := by decide
theorem v_16_26 : (16#u32).val = 16 := by decide

/-- Cell values of the first row of a sponge-starting block, from the compile's bank facts. -/
theorem zfirst26 (c : I1.Compilation) (tr : Bool) (hb : I2.SchedBank26 c tr) (n : Nat) (D L : U32)
    (hs : I2.FirstSpec26 tr n D L) (Zv : Nat → QM31Exact)
    (hc : ∀ k, k < 16 → Zv k = ((I2.bankWord9 c k (16 * n)).val : QM31Exact)) :
    (∀ k, k < 8 → Zv k = 0) ∧ Zv 8 = ((D.val : Nat) : QM31Exact) ∧ Zv 9 = ((L.val : Nat) : QM31Exact) ∧
      ∀ k, 10 ≤ k → k < 16 → Zv k = 0 := by
  have pr := hb.1 n D L hs
  refine ⟨fun k hk => ?_, ?_, ?_, fun k h1 h2 => ?_⟩
  · rw [hc k (by omega), pr k (by omega)]
    simp [show k ≠ 8 by omega, show k ≠ 9 by omega]
  · rw [hc 8 (by omega), pr 8 (by omega)]; simp
  · rw [hc 9 (by omega), pr 9 (by omega)]; simp
  · rw [hc k h2, pr k h2]
    simp [show k ≠ 8 by omega, show k ≠ 9 by omega]

theorem znode_pre26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation) (hnz : I2.NodeZeroRows25 c) (n : Nat)
    (hn : (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) (Zv : Nat → QM31Exact)
    (hc : ∀ k, k < 16 → Zv k = ((I2.bankWord9 c k (16 * n)).val : QM31Exact)) :
    ∀ k, k < 8 → Zv k = 0 := by
  intro k hk
  have hv := I2.usizen9_val n (by omega)
  have z := hnz n (by omega) (I2.node_kind_true_draft std (I2.usizen9 n) (by rw [hv]; exact hn))
  rw [hc k (by omega), z.1 k hk]; simp

theorem znode_abs26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation) (hnz : I2.NodeZeroRows25 c) (n : Nat)
    (hn : (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) (Zv : Nat → QM31Exact)
    (hc : ∀ k, k < 16 → Zv k = ((I2.bankWord9 c k (16 * n + 12)).val : QM31Exact)) :
    ∀ k, 8 ≤ k → k < 16 → Zv k = 0 := by
  intro k h1 h2
  have hv := I2.usizen9_val n (by omega)
  have z := hnz n (by omega) (I2.node_kind_true_draft std (I2.usizen9 n) (by rw [hv]; exact hn))
  rw [hc k h2, z.2 k h1 h2]; simp

theorem zzero_pre26 (c : I1.Compilation) (hb : I2.SchedBank26 c false) (n : Nat) (hn : 27 ≤ n ∧ n ≤ 29)
    (Zv : Nat → QM31Exact) (hc : ∀ k, k < 16 → Zv k = ((I2.bankWord9 c k (16 * n)).val : QM31Exact)) :
    ∀ k, k < 16 → Zv k = 0 := by
  intro k hk
  rw [hc k hk, (hb.2.1 rfl n hn.1 hn.2 k hk).1]; simp

theorem zzero_abs26 (c : I1.Compilation) (hb : I2.SchedBank26 c false) (n : Nat) (hn : 27 ≤ n ∧ n ≤ 29)
    (Zv : Nat → QM31Exact) (hc : ∀ k, k < 16 → Zv k = ((I2.bankWord9 c k (16 * n + 12)).val : QM31Exact)) :
    ∀ k, k < 16 → Zv k = 0 := by
  intro k hk
  rw [hc k hk, (hb.2.1 rfl n hn.1 hn.2 k hk).2]; simp

theorem zeight26 (c : I1.Compilation) (tr : Bool) (hb : I2.SchedBank26 c tr) (n : Nat) (hn : I2.EightSet26 tr n)
    (Zv : Nat → QM31Exact) (hc : ∀ k, k < 16 → Zv k = ((I2.bankWord9 c k (16 * n + 12)).val : QM31Exact)) :
    ∀ k, 8 ≤ k → k < 16 → Zv k = 0 := by
  intro k h1 h2
  rw [hc k h2, hb.2.2.1 n hn k h1 h2]; simp

theorem ztwo26 (c : I1.Compilation) (tr : Bool) (hb : I2.SchedBank26 c tr) (n : Nat) (hn : I2.TwoSet26 tr n)
    (Zv : Nat → QM31Exact) (hc : ∀ k, k < 16 → Zv k = ((I2.bankWord9 c k (16 * n + 12)).val : QM31Exact)) :
    ∀ k, 2 ≤ k → k < 16 → Zv k = 0 := by
  intro k h1 h2
  rw [hc k h2, hb.2.2.2 n hn k h1 h2]; simp

end I3
