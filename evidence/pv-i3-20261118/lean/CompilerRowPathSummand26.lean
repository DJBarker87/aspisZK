import CompilerRowPathLanes26
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The packed path summand of the oracle's composition vanishes at every Boolean row, for the compile's
path rows (`PathBank26`, from a successful compile return) and the column agreement at the used path cells. -/
theorem path_summand_zero26 (c : I1.Compilation) (hpb : I2.PathBank26 c) (columns : QColumns)
    (hagp : ColumnsAgreePath26 columns c) (point z succ : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat)
    (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hsu : ∀ i, i < 16 → succ i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i) (j : Nat) :
    (pathPackedPolynomial (pointHighPolynomial point) (pointLowPolynomial point) z succ (fun _ => 0) j).eval x = 0 := by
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
  obtain ⟨Zc, hZc⟩ : ∃ Zc : Nat → QM31Exact, ∀ i, i < 9 → (z i).eval x = Zc i := ⟨fun i => (z i).eval x, fun _ _ => rfl⟩
  obtain ⟨Zn, hZn⟩ : ∃ Zn : Nat → QM31Exact, ∀ i, i < 16 → (succ i).eval x = Zn i :=
    ⟨fun i => (succ i).eval x, fun _ _ => rfl⟩
  refine path_lanes_zero26 _ _ z succ x n t hh hl Zc Zn hZc hZn ?_ j
  intro hn57 ht4
  have ez : ∀ i, i < 16 → (z i).eval x = colCell23 columns i r0 := by
    intro i hi
    rw [hz i hi, claimAt_eval23 columns point x r0 hr0 hp 0 i (by omega) (by omega), statementRow23_zero]
  have es : ∀ i, i < 16 → (succ i).eval x = colCell23 columns i (r0 + 1) := by
    intro i hi
    rw [hsu i hi, claimAt_eval23 columns point x r0 hr0 hp 1 i (by omega) (by omega), statementRow23_one,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨l, hl24, hR⟩ : ∃ l, l < 24 ∧ 912 + I2.pathRow l = r0 :=
    ⟨4 * (n - 57) + (t - 1) / 4, by omega, by unfold I2.pathRow; omega⟩
  have hu : ∀ i, i ≤ 8 → UsedPathCell26 i r0 := by
    intro i hi
    exact ⟨by omega, by omega, by omega, Or.inl ⟨by omega, hi⟩⟩
  have hu' : ∀ i, i < 16 → UsedPathCell26 i (r0 + 1) := by
    intro i hi
    exact ⟨hi, by omega, by omega, Or.inr (by omega)⟩
  have cz : ∀ i, i ≤ 8 → Zc i = (((I2.bankWord9 c i r0).val : Nat) : QM31Exact) := by
    intro i hi
    rw [← hZc i (by omega), ez i (by omega), hagp i r0 (hu i hi), baseToQ_word]
  have cn : ∀ i, i < 16 → Zn i = (((I2.bankWord9 c i (r0 + 1)).val : Nat) : QM31Exact) := by
    intro i hi
    rw [← hZn i hi, es i hi, hagp i (r0 + 1) (hu' i hi), baseToQ_word]
  obtain ⟨le1, h0, h1⟩ := hpb l hl24
  rw [hR] at le1 h0 h1
  rcases (by omega : (I2.bankWord9 c 0 r0).val = 0 ∨ (I2.bankWord9 c 0 r0).val = 1) with hv | hv
  · left
    have e0 : I2.bankWord9 c 0 r0 = 0#u32 := UScalar.eq_of_val_eq (by rw [hv]; rfl)
    refine ⟨?_, ?_⟩
    · rw [cz 0 (by omega), hv]; simp
    · intro k hk
      rw [cn k (by omega), cz (1 + k) (by omega), h0 e0 k hk]
  · right
    have e1 : I2.bankWord9 c 0 r0 = 1#u32 := UScalar.eq_of_val_eq (by rw [hv]; rfl)
    refine ⟨?_, ?_⟩
    · rw [cz 0 (by omega), hv]; simp
    · intro k hk
      rw [cn (8 + k) (by omega), cz (1 + k) (by omega), h1 e1 k hk]

#print axioms path_summand_zero26
end I3
