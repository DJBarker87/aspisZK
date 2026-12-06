import CompilerRowScheduleMem26
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem zfirst_all26 (c : I1.Compilation) (tr : Bool) (hb : I2.SchedBank26 c tr) (n : Nat)
    (hs : n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (n = 27 ∧ tr = true)) (Zv : Nat → QM31Exact)
    (hc : ∀ k, k < 16 → Zv k = ((I2.bankWord9 c k (16 * n)).val : QM31Exact)) :
    (∀ k, k < 8 → Zv k = 0) ∧ (n = 0 → Zv 8 = ((1095958529 : Nat) : QM31Exact) ∧ Zv 9 = 8) ∧
    ((n = 1 ∨ n = 30 ∨ (n = 27 ∧ tr = true)) → Zv 8 = ((1095958531 : Nat) : QM31Exact) ∧ Zv 9 = 18) ∧
    (n = 25 → Zv 8 = ((1095958530 : Nat) : QM31Exact) ∧ Zv 9 = 16) ∧
    ∀ k, 10 ≤ k → k < 16 → Zv k = 0 := by
  rcases hs with h | h | h | h | h
  · subst h
    obtain ⟨a, b, c', d⟩ := zfirst26 c tr hb 0 _ _ (Or.inl ⟨rfl, rfl, rfl⟩) Zv hc
    refine ⟨a, fun _ => ⟨?_, ?_⟩, fun h => by omega, fun h => by omega, d⟩
    · rw [b, v_own26]
    · rw [c', v_8_26]; norm_num
  · subst h
    obtain ⟨a, b, c', d⟩ := zfirst26 c tr hb 1 _ _ (Or.inr (Or.inl ⟨Or.inl rfl, rfl, rfl⟩)) Zv hc
    refine ⟨a, fun h => by omega, fun _ => ⟨?_, ?_⟩, fun h => by omega, d⟩
    · rw [b, v_note26]
    · rw [c', v_18_26]; norm_num
  · subst h
    obtain ⟨a, b, c', d⟩ := zfirst26 c tr hb 25 _ _ (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) Zv hc
    refine ⟨a, fun h => by omega, fun h => by omega, fun _ => ⟨?_, ?_⟩, d⟩
    · rw [b, v_nul26]
    · rw [c', v_16_26]; norm_num
  · subst h
    obtain ⟨a, b, c', d⟩ := zfirst26 c tr hb 30 _ _ (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), rfl, rfl⟩)) Zv hc
    refine ⟨a, fun h => by omega, fun _ => ⟨?_, ?_⟩, fun h => by omega, d⟩
    · rw [b, v_note26]
    · rw [c', v_18_26]; norm_num
  · obtain ⟨h1, h2⟩ := h
    subst h1
    obtain ⟨a, b, c', d⟩ := zfirst26 c tr hb 27 _ _ (Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨rfl, h2⟩), rfl, rfl⟩)) Zv hc
    refine ⟨a, fun h => by omega, fun _ => ⟨?_, ?_⟩, fun h => by omega, d⟩
    · rw [b, v_note26]
    · rw [c', v_18_26]; norm_num

theorem fact_fr_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0 := by
      intro ht hs k hk
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      by_cases hnd : (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)
      · exact znode_pre26 std c hnz n hnd Z hc k hk
      · exact (zfirst_all26 c true hb n (memPT26 n (by omega)) Z hc).1 k hk

theorem fact_f8o_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact) := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c true hb n (memPT26 n (by omega)) Z hc).2.1 h).1

theorem fact_f8n_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 8 = ((1095958531 : Nat) : QM31Exact) := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c true hb n (memPT26 n (by omega)) Z hc).2.2.1 (notePT26 n (by omega))).1

theorem fact_f8u_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact) := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c true hb n (memPT26 n (by omega)) Z hc).2.2.2.1 h).1

theorem fact_f9o_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → n = 0 → Z 9 = 8 := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c true hb n (memPT26 n (by omega)) Z hc).2.1 h).2

theorem fact_f9n_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 9 = 18 := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c true hb n (memPT26 n (by omega)) Z hc).2.2.1 (notePT26 n (by omega))).2

theorem fact_f9u_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → n = 25 → Z 9 = 16 := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c true hb n (memPT26 n (by omega)) Z hc).2.2.2.1 h).2

theorem fact_fhi_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27) → ∀ k, 10 ≤ k → k < 16 → Z k = 0 := by
      intro ht hs k h1 h2
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact (zfirst_all26 c true hb n (memPT26 n hs) Z hc).2.2.2.2 k h1 h2

theorem fact_fa2_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 12 → (n = 3 ∨ n = 32 ∨ n = 29) → ∀ k, 2 ≤ k → k < 16 → Z k = 0 := by
      intro ht hs
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n + 12)).val : QM31Exact) := by
        intro i hi; exact hcZ i hi n57 (by omega)
      exact ztwo26 c true hb n (twoPT26 n hs) Z hc

theorem fact_fa8_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ n = 27 ∨ n = 28 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0 := by
      intro ht hs
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n + 12)).val : QM31Exact) := by
        intro i hi; exact hcZ i hi n57 (by omega)
      intro k h1 h2
      by_cases hnd : (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)
      · exact znode_abs26 std c hnz n hnd Z hc k h1 h2
      · exact zeight26 c true hb n (eightPT26 n (by omega)) Z hc k h1 h2

theorem schedule_lanes_zero_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (columns : QColumns)
    (hag : ColumnsAgreePoseidon25 columns c) (point z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat)
    (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i) :
    ∀ k, k < 16 →
      ((semanticSchedulePolynomial .PrivateTransfer (pointHighPolynomial point) (pointLowPolynomial point) z).1 k).eval x = 0 ∧
      ((semanticSchedulePolynomial .PrivateTransfer (pointHighPolynomial point) (pointLowPolynomial point) z).2 k).eval x = 0 := by
  obtain ⟨n, t, hn, ht16, hrt⟩ : ∃ n t, n < 64 ∧ t < 16 ∧ r0 = 16 * n + t :=
    ⟨r0 / 16, r0 % 16, by omega, by omega, by omega⟩
  have hh : ∀ j, j < 64 → ((pointHighPolynomial point) j).eval x = if j = n then 1 else 0 := by
    intro j hj
    simp only [pointHighPolynomial, selectorTree_eval]
    apply selectorTree_boolean 6 _ n j (by omega) (by omega)
    intro i hi
    rw [hp i (by omega), ← bit_high22 r0 i hi, show r0 / 16 = n by omega]
  have hl : ∀ j, j < 16 → ((pointLowPolynomial point) j).eval x = if j = t then 1 else 0 := by
    intro j hj
    rw [pointLow_onehot25 point x r0 hr0 hp j hj, show r0 % 16 = t by omega]
  have ez : ∀ i, i < 16 → (z i).eval x = colCell23 columns i r0 := by
    intro i hi
    rw [hz i hi, claimAt_eval23 columns point x r0 hr0 hp 0 i (by omega) (by omega), statementRow23_zero]
  obtain ⟨Z, hZ⟩ : ∃ Z : Nat → QM31Exact, ∀ i, i < 16 → (z i).eval x = Z i := ⟨fun i => (z i).eval x, fun _ _ => rfl⟩
  have hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact) := by
    intro i hi hn57 ht12
    rw [← hZ i hi, ez i hi, hag i r0 ⟨hi, by omega, by omega⟩, baseToQ_word, hrt]
  have fr := fact_fr_PT26 std c hnz hb n t Z hcZ
  have f8o := fact_f8o_PT26 std c hnz hb n t Z hcZ
  have f8n := fact_f8n_PT26 std c hnz hb n t Z hcZ
  have f8u := fact_f8u_PT26 std c hnz hb n t Z hcZ
  have f9o := fact_f9o_PT26 std c hnz hb n t Z hcZ
  have f9n := fact_f9n_PT26 std c hnz hb n t Z hcZ
  have f9u := fact_f9u_PT26 std c hnz hb n t Z hcZ
  have fhi := fact_fhi_PT26 std c hnz hb n t Z hcZ
  have fa2 := fact_fa2_PT26 std c hnz hb n t Z hcZ
  have fa8 := fact_fa8_PT26 std c hnz hb n t Z hcZ
  intro k hk
  constructor
  · by_cases k8 : k < 8
    · exact init_lt8_PT26 _ _ z x n t hn hh hl Z hZ k k8 fr f8o f8n f8u f9o f9n f9u fhi fa2 fa8
    · by_cases k8' : k = 8
      · subst k8'
        exact init_8_PT26 _ _ z x n t hn hh hl Z hZ 8 rfl fr f8o f8n f8u f9o f9n f9u fhi fa2 fa8
      · by_cases k9 : k = 9
        · subst k9
          exact init_9_PT26 _ _ z x n t hn hh hl Z hZ 9 rfl fr f8o f8n f8u f9o f9n f9u fhi fa2 fa8
        · exact init_hi_PT26 _ _ z x n t hn hh hl Z hZ k (by omega) hk fr f8o f8n f8u f9o f9n f9u fhi fa2 fa8
  · by_cases k2 : k < 2
    · exact abs_lt2_PT26 _ _ z x n t hn hh hl Z hZ k k2 fr f8o f8n f8u f9o f9n f9u fhi fa2 fa8
    · by_cases k8 : k < 8
      · exact abs_mid_PT26 _ _ z x n t hn hh hl Z hZ k (by omega) k8 fr f8o f8n f8u f9o f9n f9u fhi fa2 fa8
      · exact abs_hi_PT26 _ _ z x n t hn hh hl Z hZ k (by omega) hk fr f8o f8n f8u f9o f9n f9u fhi fa2 fa8

theorem fact_fr_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29) ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0 := by
      intro ht hs k hk
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      by_cases hnd : (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)
      · exact znode_pre26 std c hnz n hnd Z hc k hk
      · by_cases hz27 : 27 ≤ n ∧ n ≤ 29
        · exact zzero_pre26 c hb n hz27 Z hc k (by omega)
        · exact (zfirst_all26 c false hb n (memW26 n (by omega)) Z hc).1 k hk

theorem fact_f8o_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact) := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c false hb n (memW26 n (by omega)) Z hc).2.1 h).1

theorem fact_f8n_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → (n = 1 ∨ n = 30) → Z 8 = ((1095958531 : Nat) : QM31Exact) := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c false hb n (memW26 n (by omega)) Z hc).2.2.1 (noteW26 n (by omega))).1

theorem fact_f8u_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact) := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c false hb n (memW26 n (by omega)) Z hc).2.2.2.1 h).1

theorem fact_f9o_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → n = 0 → Z 9 = 8 := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c false hb n (memW26 n (by omega)) Z hc).2.1 h).2

theorem fact_f9n_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → (n = 1 ∨ n = 30) → Z 9 = 18 := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c false hb n (memW26 n (by omega)) Z hc).2.2.1 (noteW26 n (by omega))).2

theorem fact_f9u_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → n = 25 → Z 9 = 16 := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact ((zfirst_all26 c false hb n (memW26 n (by omega)) Z hc).2.2.2.1 h).2

theorem fact_f8z_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 8 = 0 := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact zzero_pre26 c hb n h Z hc 8 (by omega)

theorem fact_f9z_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 9 = 0 := by
      intro ht h
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      exact zzero_pre26 c hb n h Z hc 9 (by omega)

theorem fact_fhi_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29)) → ∀ k, 10 ≤ k → k < 16 → Z k = 0 := by
      intro ht hs k h1 h2
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n)).val : QM31Exact) := by
        intro i hi; have h0 := hcZ i hi n57 (by omega); rwa [Nat.add_zero] at h0
      by_cases hz27 : 27 ≤ n ∧ n ≤ 29
      · exact zzero_pre26 c hb n hz27 Z hc k h2
      · exact (zfirst_all26 c false hb n (memW26 n (by omega)) Z hc).2.2.2.2 k h1 h2

theorem fact_fa0_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 12 → (27 ≤ n ∧ n ≤ 29) → ∀ k, k < 2 → Z k = 0 := by
      intro ht hs k hk
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n + 12)).val : QM31Exact) := by
        intro i hi; exact hcZ i hi n57 (by omega)
      exact zzero_abs26 c hb n hs Z hc k (by omega)

theorem fact_fa2_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 12 → ((27 ≤ n ∧ n ≤ 29) ∨ n = 3 ∨ n = 32) → ∀ k, 2 ≤ k → k < 16 → Z k = 0 := by
      intro ht hs
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n + 12)).val : QM31Exact) := by
        intro i hi; exact hcZ i hi n57 (by omega)
      intro k h1 h2
      by_cases hz27 : 27 ≤ n ∧ n ≤ 29
      · exact zzero_abs26 c hb n hz27 Z hc k h2
      · exact ztwo26 c false hb n (twoW26 n (by omega)) Z hc k h1 h2

theorem fact_fa8_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (n t : Nat) (Z : Nat → QM31Exact)
    (hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact)) :
    t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0 := by
      intro ht hs
      subst ht
      have n57 : n < 57 := by omega
      have hc : ∀ i, i < 16 → Z i = ((I2.bankWord9 c i (16 * n + 12)).val : QM31Exact) := by
        intro i hi; exact hcZ i hi n57 (by omega)
      intro k h1 h2
      by_cases hnd : (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)
      · exact znode_abs26 std c hnz n hnd Z hc k h1 h2
      · exact zeight26 c false hb n (eightW26 n (by omega)) Z hc k h1 h2

theorem schedule_lanes_zero_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (columns : QColumns)
    (hag : ColumnsAgreePoseidon25 columns c) (point z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat)
    (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i) :
    ∀ k, k < 16 →
      ((semanticSchedulePolynomial .Withdrawal (pointHighPolynomial point) (pointLowPolynomial point) z).1 k).eval x = 0 ∧
      ((semanticSchedulePolynomial .Withdrawal (pointHighPolynomial point) (pointLowPolynomial point) z).2 k).eval x = 0 := by
  obtain ⟨n, t, hn, ht16, hrt⟩ : ∃ n t, n < 64 ∧ t < 16 ∧ r0 = 16 * n + t :=
    ⟨r0 / 16, r0 % 16, by omega, by omega, by omega⟩
  have hh : ∀ j, j < 64 → ((pointHighPolynomial point) j).eval x = if j = n then 1 else 0 := by
    intro j hj
    simp only [pointHighPolynomial, selectorTree_eval]
    apply selectorTree_boolean 6 _ n j (by omega) (by omega)
    intro i hi
    rw [hp i (by omega), ← bit_high22 r0 i hi, show r0 / 16 = n by omega]
  have hl : ∀ j, j < 16 → ((pointLowPolynomial point) j).eval x = if j = t then 1 else 0 := by
    intro j hj
    rw [pointLow_onehot25 point x r0 hr0 hp j hj, show r0 % 16 = t by omega]
  have ez : ∀ i, i < 16 → (z i).eval x = colCell23 columns i r0 := by
    intro i hi
    rw [hz i hi, claimAt_eval23 columns point x r0 hr0 hp 0 i (by omega) (by omega), statementRow23_zero]
  obtain ⟨Z, hZ⟩ : ∃ Z : Nat → QM31Exact, ∀ i, i < 16 → (z i).eval x = Z i := ⟨fun i => (z i).eval x, fun _ _ => rfl⟩
  have hcZ : ∀ i, i < 16 → n < 57 → t ≤ 12 → Z i = ((I2.bankWord9 c i (16 * n + t)).val : QM31Exact) := by
    intro i hi hn57 ht12
    rw [← hZ i hi, ez i hi, hag i r0 ⟨hi, by omega, by omega⟩, baseToQ_word, hrt]
  have fr := fact_fr_W26 std c hnz hb n t Z hcZ
  have f8o := fact_f8o_W26 std c hnz hb n t Z hcZ
  have f8n := fact_f8n_W26 std c hnz hb n t Z hcZ
  have f8u := fact_f8u_W26 std c hnz hb n t Z hcZ
  have f9o := fact_f9o_W26 std c hnz hb n t Z hcZ
  have f9n := fact_f9n_W26 std c hnz hb n t Z hcZ
  have f9u := fact_f9u_W26 std c hnz hb n t Z hcZ
  have f8z := fact_f8z_W26 std c hnz hb n t Z hcZ
  have f9z := fact_f9z_W26 std c hnz hb n t Z hcZ
  have fhi := fact_fhi_W26 std c hnz hb n t Z hcZ
  have fa0 := fact_fa0_W26 std c hnz hb n t Z hcZ
  have fa2 := fact_fa2_W26 std c hnz hb n t Z hcZ
  have fa8 := fact_fa8_W26 std c hnz hb n t Z hcZ
  intro k hk
  constructor
  · by_cases k8 : k < 8
    · exact init_lt8_W26 _ _ z x n t hn hh hl Z hZ k k8 fr f8o f8n f8u f9o f9n f9u f8z f9z fhi fa0 fa2 fa8
    · by_cases k8' : k = 8
      · subst k8'
        exact init_8_W26 _ _ z x n t hn hh hl Z hZ 8 rfl fr f8o f8n f8u f9o f9n f9u f8z f9z fhi fa0 fa2 fa8
      · by_cases k9 : k = 9
        · subst k9
          exact init_9_W26 _ _ z x n t hn hh hl Z hZ 9 rfl fr f8o f8n f8u f9o f9n f9u f8z f9z fhi fa0 fa2 fa8
        · exact init_hi_W26 _ _ z x n t hn hh hl Z hZ k (by omega) hk fr f8o f8n f8u f9o f9n f9u f8z f9z fhi fa0 fa2 fa8
  · by_cases k2 : k < 2
    · exact abs_lt2_W26 _ _ z x n t hn hh hl Z hZ k k2 fr f8o f8n f8u f9o f9n f9u f8z f9z fhi fa0 fa2 fa8
    · by_cases k8 : k < 8
      · exact abs_mid_W26 _ _ z x n t hn hh hl Z hZ k (by omega) k8 fr f8o f8n f8u f9o f9n f9u f8z f9z fhi fa0 fa2 fa8
      · exact abs_hi_W26 _ _ z x n t hn hh hl Z hZ k (by omega) hk fr f8o f8n f8u f9o f9n f9u f8z f9z fhi fa0 fa2 fa8

#print axioms schedule_lanes_zero_PT26
#print axioms schedule_lanes_zero_W26
end I3
