import CompilerRowPoseidonFinal25
import CompilerRowPoseidonColumnsAgree25
import CompilerRowValueOpenSummand23
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Every cell of the oracle's first sixteen columns is the lift of a compiler M31 word (needed only for the
cells that the Poseidon constraint reads with zero weight). -/
theorem columns_lift25 (platform : I1.PlatformWord64)
    {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci) (noised, mask_only) = ok c1)
    (hl : ∀ i, i < 26 → (c1[i]!).val.length ≤ 1024)
    (hsem : host_semantic.semantic_columns c1 h1 g d = ok columns)
    (hlen : ∀ i, i < 16 → (noised.c1[i]!).val.length = 1024) :
    ∀ i r, i < 16 → r < 1024 → ∃ v : Nat, colCell23 columns i r = (v : QM31Exact) := by
  intro i r hi hr
  have e1 := semantic_columns_lane23 c1 h1 g d columns hl hsem i (by omega)
  have e2 := c1_from_fn_lanes23 dg ci noised mask_only c1 hfrom i hi
  have hr' : r < (noised.c1[i]!).val.length := by rw [hlen i hi]; exact hr
  have hh := map_lift_get23 (noised.c1[i]!).val r hr'
  rw [qm31_inhabited_coherent] at hh
  refine ⟨((noised.c1[i]!).val[r]!).val, ?_⟩
  unfold colCell23
  rw [e1, e2, hh, baseToQ_word]

theorem row_xor12_16n25 : ∀ n, n < 57 → (16 * n) ^^^ 12 = 16 * n + 12 := by decide +kernel

/-- The packed Poseidon summand vanishes at every Boolean row of the 57 Poseidon blocks, for the honest witness.
Hypotheses: `hrows` (from a successful compile return: `poseidon_rows_transfer25` / `_withdrawal25`), the
column/bank agreement at the used Poseidon cells (`columns_agree_poseidon25`), the lift of every cell
(`columns_lift25`), the lane openings of the oracle at the three statement points (as for the value lanes),
and the one-hot local selector at the row (selector readback, retained). -/
theorem poseidon_summand_zero25 (c : I1.Compilation) (hrows : I2.PoseidonRows25 c) (columns : QColumns)
    (hag : ColumnsAgreePoseidon25 columns c)
    (hlift : ∀ i r, i < 16 → r < 1024 → ∃ v : Nat, colCell23 columns i r = (v : QM31Exact))
    (point z succ xor low : Nat → Polynomial QM31Exact) (block : Polynomial QM31Exact)
    (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 912)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i < 16 → succ i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hx : ∀ i, i < 16 → xor i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 2 i)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = r0 % 16 then 1 else 0) (g : Nat) (hg : g < 4) :
    (projectedPoseidonPolynomial z succ xor low block g).eval x = 0 := by
  have hr1 : r0 < 1024 := by omega
  have ez : ∀ i, i < 16 → (z i).eval x = colCell23 columns i r0 := by
    intro i hi
    rw [hz i hi, claimAt_eval23 columns point x r0 hr1 hp 0 i (by omega) (by omega), statementRow23_zero]
  have es : ∀ i, i < 16 → (succ i).eval x = colCell23 columns i (r0 + 1) := by
    intro i hi
    rw [hs i hi, claimAt_eval23 columns point x r0 hr1 hp 1 i (by omega) (by omega), statementRow23_one,
      Nat.mod_eq_of_lt (by omega)]
  have ex : ∀ i, i < 16 → (xor i).eval x = colCell23 columns i (r0 ^^^ 12) := by
    intro i hi
    rw [hx i hi, claimAt_eval23 columns point x r0 hr1 hp 2 i (by omega) (by omega), statementRow23_two]
  have lift_lane : ∀ (r : Nat), r < 1024 → ∀ (P : Nat → Polynomial QM31Exact),
      (∀ i, i < 16 → (P i).eval x = colCell23 columns i r) →
      ∃ N : Nat → Nat, ∀ i, i < 16 → (P i).eval x = (N i : QM31Exact) := by
    intro r hr P hP
    have h : ∀ i, ∃ v : Nat, i < 16 → (P i).eval x = (v : QM31Exact) := by
      intro i
      by_cases hi : i < 16
      · obtain ⟨v, hv⟩ := hlift i r hi hr
        exact ⟨v, fun _ => by rw [hP i hi, hv]⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose N hN using h
    exact ⟨N, hN⟩
  have hbank : ∀ i r, I2.UsedPoseidonCell25 i r → colCell23 columns i r =
      (((I2.bankWord9 c i r).val : Nat) : QM31Exact) := by
    intro i r hu
    rw [hag i r hu, baseToQ_word]
  obtain ⟨n, t, hn, ht, hrt⟩ : ∃ n t, n < 57 ∧ t < 16 ∧ r0 = 16 * n + t := ⟨r0 / 16, r0 % 16, by omega, by omega, by omega⟩
  have hl' : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0 := by
    intro j hj
    rw [hl j hj]
    have : r0 % 16 = t := by omega
    rw [this]
  by_cases ht0 : t = 0
  · -- local row 0: leading pair; the absorb row r0 xor 12 = r0 + 12 is used
    subst ht0
    have hr0' : r0 = 16 * n := by omega
    have hxor : r0 ^^^ 12 = 16 * n + 12 := by rw [hr0']; exact row_xor12_16n25 n hn
    have hz' : ∀ i, i < 16 → (z i).eval x = (((I2.bankWord9 c i (16 * n)).val : Nat) : QM31Exact) := by
      intro i hi
      rw [ez i hi, hr0']
      exact hbank i _ ⟨hi, by omega, by omega⟩
    have hs' : ∀ i, i < 16 → (succ i).eval x = (((I2.bankWord9 c i (16 * n + 1)).val : Nat) : QM31Exact) := by
      intro i hi
      rw [es i hi, hr0']
      exact hbank i _ ⟨hi, by omega, by omega⟩
    have hx' : ∀ i, i < 16 → (xor i).eval x = (((I2.bankWord9 c i (16 * n + 12)).val : Nat) : QM31Exact) := by
      intro i hi
      rw [ex i hi, hxor]
      exact hbank i _ ⟨hi, by omega, by omega⟩
    apply projected_zero25 z succ xor low block x (fun j => (I2.bankWord9 c j (16 * n)).val)
      (fun j => (I2.bankWord9 c j (16 * n + 1)).val) (fun j => (I2.bankWord9 c j (16 * n + 12)).val) 0
      (by omega) hz' hs' hx' hl'
    · intro _ i hi
      exact (hrows n hn).1 i hi
    · intro h1
      omega
    · exact hg
  · by_cases ht10 : t ≤ 10
    · have hz' : ∀ i, i < 16 → (z i).eval x = (((I2.bankWord9 c i (16 * n + t)).val : Nat) : QM31Exact) := by
        intro i hi
        rw [ez i hi, hrt]
        exact hbank i _ ⟨hi, by omega, by omega⟩
      have hs' : ∀ i, i < 16 → (succ i).eval x =
          (((I2.bankWord9 c i (16 * n + (t + 1))).val : Nat) : QM31Exact) := by
        intro i hi
        rw [es i hi, hrt, show 16 * n + t + 1 = 16 * n + (t + 1) from by omega]
        exact hbank i _ ⟨hi, by omega, by omega⟩
      obtain ⟨X, hX⟩ := lift_lane (r0 ^^^ 12) (xor12_lt_1024_23 r0 hr1) xor ex
      apply projected_zero25 z succ xor low block x (fun j => (I2.bankWord9 c j (16 * n + t)).val)
        (fun j => (I2.bankWord9 c j (16 * n + (t + 1))).val) X t ht hz' hs' hX hl'
      · intro h0
        exact absurd h0 ht0
      · intro h1 h2 i hi
        exact (hrows n hn).2 t h1 (by omega) i hi
      · exact hg
    · obtain ⟨N, hN⟩ := lift_lane r0 hr1 z ez
      obtain ⟨M, hM⟩ := lift_lane (r0 + 1) (by omega) succ es
      obtain ⟨X, hX⟩ := lift_lane (r0 ^^^ 12) (xor12_lt_1024_23 r0 hr1) xor ex
      apply projected_zero25 z succ xor low block x N M X t ht hN hM hX hl'
      · intro h0
        exact absurd h0 ht0
      · intro h1 h2
        omega
      · exact hg

end I3
