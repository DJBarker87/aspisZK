import compose5.Binding
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2 AspisV2.r1_pool_adapter_w24
open AspisV2.aspis_statement.pool_v1.f5w24_types
open V2.Funds10.Sample alloc.vec

open V2.Refine.Iff.Fixture V2.Funds2.RuntimeRows24 V2.Funds10
open AspisV2.aspis_r1_cost_probe
open V2.Sound V2.Sound.IOP V2.Refine
open scoped V2.Sound.Concrete
-- Generic byte equality and digest bounds from refine/iff/NonVacuity.lean.
private theorem partialEqArray_refl_ne {T : Type} {n : Usize}
    (inst : core.cmp.PartialEq T T)
    (hrefl : ∀ x : T, inst.ne x x = Result.ok false) (a : Array T n) :
    core.array.equality.PartialEqArray.ne inst a a = Result.ok false := by
  unfold core.array.equality.PartialEqArray.ne
  have heq : core.array.equality.PartialEqArray.eq inst a a = Result.ok true := by
    unfold core.array.equality.PartialEqArray.eq
    rw [ite_eq_left rfl]
    have hzip : ∀ xs : List T,
        (List.zip xs xs).allM (fun p => do
          let b ← inst.ne p.1 p.2
          Result.ok (!b)) = Result.ok true := by
      intro xs; induction xs with
      | nil => simp [Pure.pure]
      | cons x xs ih => simp [List.zip_cons_cons, List.allM_cons, hrefl x, ih, Bind.bind]
    exact hzip a.val
  rw [heq]; simp [Bind.bind]

private theorem digest24_canonical_of_lt (d : Array aspis_core.field.M31 10#usize)
    (hlt : ∀ i : Fin 10, ∃ m, d.val[i.val]? = some m ∧ m.val < p) :
    aspis_statement.poseidon24.digest24_canonical d = Result.ok true := by
  unfold aspis_statement.poseidon24.digest24_canonical
    aspis_statement.poseidon24.digest24_canonical_loop
  have hgo : ∀ (k : ℕ) (i : Usize), i.val + k = 10 →
      aspis_statement.poseidon24.digest24_canonical_loop d i = Result.ok true := by
    intro k; induction k with
    | zero =>
      intro i hi
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]
      unfold aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      have hge : ¬(i.val < 10) := by omega
      simp [hge]
    | succ k ih =>
      intro i hi
      obtain ⟨m, hm, hmlt⟩ := hlt ⟨i.val, by omega⟩
      have hge_false : ¬(m ≥ aspis_core.field.P) := by
        show ¬(aspis_core.field.P.val ≤ m.val); unfold aspis_core.field.P; change ¬(p ≤ m.val); omega
      have hadd : (Std.Usize.wrapping_add i 1#usize).val + k = 10 := by
        rw [Usize.wrapping_add_val_eq]
        have h10 : 10 < UScalar.size .Usize := UScalar.hSize 10#usize
        change (i.val + 1) % UScalar.size .Usize + k = 10
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]
      unfold aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      have hlt10 : i < 10#usize := by show i.val < 10; omega
      have hidx : Array.index_usize d i = Result.ok m := by
        unfold Array.index_usize; rw [show d[i]? = some m from hm]
      rw [ite_eq_left hlt10, hidx, bind_ok, ite_eq_right hge_false]
      simp only [Aeneas.Std.lift, bind_ok]
      have hstep := ih (Std.Usize.wrapping_add i 1#usize) hadd
      unfold aspis_statement.poseidon24.digest24_canonical_loop
        aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS at hstep
      simp only [Aeneas.Std.lift, bind_ok] at hstep
      exact hstep
  exact hgo 10 0#usize rfl

theorem equal32 (b : B32) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 b b = .ok false :=
  partialEqArray_refl_ne _ (by intro x; simp) b

theorem profile_eq : profile = PROFILE_BINDING := by unfold PROFILE_BINDING; rfl
theorem release_eq : release = RELEASE_BINDING := by unfold RELEASE_BINDING; rfl

theorem requestLength : TERMINAL_REQUEST_24_BYTES = .ok 429#usize := by
  simp only [TERMINAL_REQUEST_24_BYTES,PAYMENT_STATEMENT_24_BYTES,bind_ok,
    usize_add_result 8#usize 32#usize 40#usize rfl,
    usize_add_result 40#usize 32#usize 72#usize rfl,
    usize_add_result 72#usize 32#usize 104#usize rfl,
    usize_add_result 104#usize 1#usize 105#usize rfl,
    usize_add_result 105#usize 8#usize 113#usize rfl,
    usize_add_result 113#usize 316#usize 429#usize rfl]

theorem laneChoice : pair_forest_output_lane_24 nf = .ok (.Ok 3#u8) := by
  have c := digest24_canonical_of_lt nf (by
    intro i
    fin_cases i <;> exact ⟨_,rfl,by decide⟩)
  have zero : Array.index_usize nf 0#usize = .ok 2109873211#u32 := by rfl
  unfold pair_forest_output_lane_24
  rw [c,bind_ok,ite_eq_left rfl,zero,bind_ok]
  simp only [lift,bind_ok]
  apply congrArg Result.ok
  apply congrArg core.result.Result.Ok
  apply UScalar.val_eq_imp
  simp

theorem nullifier : PaymentPublic24.nullifier req.payment = .ok nf := by rfl
theorem anchor : PaymentPublic24.anchor_sequence req.payment = .ok 1#u64 := by rfl
#print axioms laneChoice
end V2.Compose.Step3.Capture
