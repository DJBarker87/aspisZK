import ArithMasks

namespace V2.Prover9.Fill
open Aeneas Aeneas.Std AspisV2Prover
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Coupling.Fifteen.Arith
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy alloc.vec
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.trace_v4
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev Flags := Array Bool 1024#usize

private theorem inc_u (i : Usize) (hi : i.val < 1024) :
    (i.wrapping_add 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change i.val + 1 ≤ 2 ^ 30; omega))

private theorem flag_at (a : Flags) (i : Usize) (hi : i.val < 1024) :
    Array.index_usize a i = Result.ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  simp [Array.index_usize, List.getElem?_eq_getElem (by rw [a.property]; exact hi)]

private theorem trace_rows_eq :
    aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = Result.ok 1024#usize := by
  unfold aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS
  change UScalar.shiftLeft_IScalar 1#usize 10#i32 = _
  have lt : (10#i32).toNat < UScalarTy.Usize.numBits := by
    change 10 < UScalarTy.Usize.numBits
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  rw [UScalar.shiftLeft_IScalar, ite_eq_left (by decide), UScalar.shiftLeft, ite_eq_left lt]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  change ((1#usize).bv <<< (10 : ℕ)).toNat = 1024
  rw [BitVec.toNat_shiftLeft]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by decide))

def inactiveCount (a : Flags) : ℕ → Usize → ℕ
  | 0, _ => 0
  | n + 1, i => (if a.val[i.val]?.getD false then 0 else 1) + inactiveCount a n (i.wrapping_add 1#usize)

theorem search (a : Flags) (n : ℕ) (i f : Usize) (bound : i.val + n = 1024)
    (enough : Inactive a f ∨ (f = 1024#usize ∧ 0 < inactiveCount a n i)) :
    ∃ d, first_inactive_row_loop 1024#usize a f i = Result.ok d ∧ Inactive a d := by
  induction n generalizing i f with
  | zero =>
    rw [inactiveCount] at enough
    refine ⟨f, ?_, enough.resolve_right (fun h => Nat.lt_irrefl 0 h.2)⟩
    unfold first_inactive_row_loop
    rw [loop]
    dsimp only [first_inactive_row_loop.body]
    rw [ite_eq_right (show ¬ i < 1024#usize from (by change ¬ i.val < 1024; omega)), bind_ok]
  | succ n ih =>
    have hi : i.val < 1024 := by omega
    have hi' := inc_u i hi
    have lt : i.val < a.val.length := by rw [a.property]; exact hi
    let b := a.val[i.val]'lt
    let f' := if f = 1024#usize then (if b then f else i) else f
    have hf : first_inactive_row_step f i b = Result.ok f' := by
      unfold first_inactive_row_step
      rw [trace_rows_eq, bind_ok]
      unfold f'
      split_ifs <;> rfl
    have next : Inactive a f' ∨ (f' = 1024#usize ∧
        0 < inactiveCount a n (i.wrapping_add 1#usize)) := by
      unfold f'
      rcases enough with good | ⟨eq, num⟩
      · rw [ite_eq_right (show f ≠ 1024#usize from fun e => by
          have := good.2; rw [e] at this; exact Nat.lt_irrefl _ this)]
        exact Or.inl good
      · rw [ite_eq_left eq]
        rw [inactiveCount, List.getElem?_eq_getElem lt, Option.getD_some] at num
        by_cases hb : b = true
        · rw [ite_eq_left hb]
          rw [ite_eq_left hb, Nat.zero_add] at num
          exact Or.inr ⟨eq, num⟩
        · rw [ite_eq_right hb]
          exact Or.inl ⟨(flag_at a i hi).trans (congrArg Result.ok (Bool.eq_false_iff.mpr hb)), hi⟩
    obtain ⟨d, hd, ok⟩ := ih (i.wrapping_add 1#usize) f' (by omega) next
    refine ⟨d, ?_, ok⟩
    unfold first_inactive_row_loop
    rw [loop]
    dsimp only [first_inactive_row_loop.body]
    rw [ite_eq_left (show i < 1024#usize from hi), flag_at a i hi, bind_ok, hf, bind_ok, bind_lift, bind_ok]
    exact hd

theorem cost_total (a : Flags) (d : Usize) (hd : Inactive a d)
    (n : ℕ) (i : Usize) (bound : i.val + n = 1024) :
    budget a d n i + (if i.val ≤ d.val then 4 else 0) = 4 * inactiveCount a n i := by
  induction n generalizing i with
  | zero =>
    have := hd.2
    rw [budget, inactiveCount, ite_eq_right (by omega)]
  | succ n ih =>
    have hi : i.val < 1024 := by omega
    have hi' := inc_u i hi
    have tail := ih (i.wrapping_add 1#usize) (by omega)
    rw [hi'] at tail
    rw [budget, inactiveCount, cost]
    by_cases he : i = d
    · subst i
      have lt : d.val < a.val.length := by rw [a.property]; exact hi
      have hb := Result.ok_injective ((flag_at a d hi).symm.trans hd.1)
      rw [List.getElem?_eq_getElem lt, Option.getD_some, hb]
      simp only [Bool.false_eq_true, ite_false, bne_self_eq_false]
      split_ifs at * <;> omega
    · have ne : i.val ≠ d.val := fun e => he (UScalar.val_eq_imp _ _ e)
      rw [ite_eq_left (show (i != d) = true from bne_iff_ne.mpr he)]
      split_ifs at * <;> omega

attribute [local irreducible] inactiveCount budget

def Counts : Prop :=
  (∃ c : Vec TraceCell, pool_v1_pair_forest_relation_free_mask_cells_v1 = Result.ok (.Ok c) ∧
    c.val.length = 3773) ∧
  (∃ a : Flags, pool_v1_pair_forest_copy_active_rows = Result.ok (.Ok a) ∧
    inactiveCount a 1024 0#usize = 810)

theorem legacyGeometry_of_counts (h : Counts) : LegacyGeometry := by
  obtain ⟨⟨c, hc, len⟩, a, ha, num⟩ := h
  obtain ⟨d, hd, ok⟩ := search a 1024 0#usize 1024#usize rfl (Or.inr ⟨rfl, by rw [num]; decide⟩)
  have ne : d ≠ 1024#usize := fun e => by
    have := ok.2; rw [e] at this; exact Nat.lt_irrefl _ this
  refine ⟨c, a, d, hc, ha, ?_, ok, ?_⟩
  · unfold first_inactive_row
    rw [trace_rows_eq, bind_ok, hd, bind_ok, ite_eq_right ne, bind_ok]
    rfl
  · have eq := cost_total a d ok 1024 0#usize rfl
    rw [num, show (0#usize).val = 0 from rfl, ite_eq_left (Nat.zero_le _)] at eq
    omega

#print axioms search
#print axioms cost_total
#print axioms legacyGeometry_of_counts
end
end V2.Prover9.Fill
