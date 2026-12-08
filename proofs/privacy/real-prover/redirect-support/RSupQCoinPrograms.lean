import RSupQCoinBytes

/-!
# RSupQCoinPrograms — Explicit Oracle Programs & Final-Sumcheck Lockstep Coincidence

Family-free and `WrapAspis`-free (imports ONLY `RSupQCoinBytes` and below).

Constructs explicit `HonestCall.Program Bytes State` representations for:
- `prepareViewProg` / `preparePackedProg` (`≤ 115` queries, all `isPrepareQuery`, `0` Class-D),
  depending on the proof bytes ONLY through `preparePackedParse` (bytes `8..28359`);
- `scalarKProg` (exact 3 queries: absorb, squeeze, advance; exact 1 Class-D for rows `33..39`, len `64`);
- `finalSumcheckRoundsProg` (`≤ 21` queries, `isFinalSumcheckQuery`, `≤ 7` Class-D) and
  `finalSumcheckChecksProg` (`≤ 21` queries, `isFinalSumcheckQuery`);
- `mergedMerkleProg` (`≤ 1,254` queries, all `isMerkleQuery`);
- `packProg` (`≤ 136` queries) and `verifyProg` (`≤ 1,390` queries).

Proves the certificate write-back & lockstep coincidence (`final_rounds_loop_coincidence` and
`final_sumcheck_checks_coincidence`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.Fix32Core

open Aeneas Aeneas.Std Result ProverAspis Classical
open HonestCall ManySpend.FiniteTree ManySpend.TraceFold
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.R2L PTOP.R2L.Asm

/-! ## 1. Result-Monad `Program` Combinators -/

def progBindRes {α β : Type} (p : Program Bytes State (Result α))
    (k : α → Program Bytes State (Result β)) : Program Bytes State (Result β) :=
  progBind p (fun r => match r.match with
    | .ok a => k a
    | .vis i _ => match i with | .fail e => .done (Result.fail e)
    | .div => .done Result.div)

def progBindConstRes {α β : Type} (m : Result α)
    (k : α → Program Bytes State (Result β)) : Program Bytes State (Result β) :=
  progBindRes (.done m) k

theorem evalProgram_progBindRes {α β : Type} (H : Hash)
    (p : Program Bytes State (Result α)) (k : α → Program Bytes State (Result β)) :
    evalProgram H (progBindRes p k) = (evalProgram H p >>= fun a => evalProgram H (k a)) := by
  unfold progBindRes
  rw [evalProgram_progBind]
  cases h : evalProgram H p with
  | ret a =>
    simp only [Result.match.ok, bind_tc_eq, bind_ok]
  | vis i k' =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k'
    rw [he]; simp only [Result.match.fail, evalProgram, bind_tc_eq, bind_fail]
  | div =>
    simp only [Result.match.div, evalProgram, bind_tc_eq, bind_div]

theorem evalProgram_progBindConstRes {α β : Type} (H : Hash)
    (m : Result α) (k : α → Program Bytes State (Result β)) :
    evalProgram H (progBindConstRes m k) = (m >>= fun a => evalProgram H (k a)) := by
  unfold progBindConstRes
  exact evalProgram_progBindRes H (.done m) k

theorem progReadPairs_progBindRes_ok {α β : Type} (H : Hash)
    (p : Program Bytes State (Result α)) (k : α → Program Bytes State (Result β))
    {a : α} (hp : evalProgram H p = ok a) :
    progReadPairs H (progBindRes p k) = progReadPairs H p ++ progReadPairs H (k a) := by
  unfold progBindRes
  rw [progReadPairs_progBind, hp]
  simp only [Result.match.ok]

theorem progReadPairs_progBindConstRes_ok {α β : Type} (H : Hash)
    (m : Result α) (k : α → Program Bytes State (Result β))
    {a : α} (hm : m = ok a) :
    progReadPairs H (progBindConstRes m k) = progReadPairs H (k a) := by
  unfold progBindConstRes
  rw [progReadPairs_progBindRes_ok H (.done m) k hm]
  rfl

theorem queries_progBindRes_le {α β : Type} (H : Hash)
    (p : Program Bytes State (Result α)) (k : α → Program Bytes State (Result β))
    {B1 B2 : Nat} (h1 : queries H p ≤ B1)
    (h2 : ∀ a, evalProgram H p = ok a → queries H (k a) ≤ B2) :
    queries H (progBindRes p k) ≤ B1 + B2 := by
  unfold progBindRes
  rw [queries_progBind]
  cases h : evalProgram H p with
  | ret a =>
    simp only [Result.match.ok]
    have hk := h2 a h
    omega
  | vis i k' =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
    simp only [Result.match.fail, queries]; omega
  | div =>
    simp only [Result.match.div, queries]; omega

theorem queries_progBindRes_le_of {α β : Type} (H : Hash)
    (p : Program Bytes State (Result α)) (k : α → Program Bytes State (Result β))
    {B B1 B2 : Nat} (hB : B1 + B2 ≤ B) (h1 : queries H p ≤ B1)
    (h2 : ∀ a, evalProgram H p = ok a → queries H (k a) ≤ B2) :
    queries H (progBindRes p k) ≤ B :=
  (queries_progBindRes_le H p k h1 h2).trans hB

theorem queries_progBindConstRes_le {α β : Type} (H : Hash)
    (m : Result α) (k : α → Program Bytes State (Result β))
    {B : Nat} (h : ∀ a, m = ok a → queries H (k a) ≤ B) :
    queries H (progBindConstRes m k) ≤ B := by
  unfold progBindConstRes
  exact queries_progBindRes_le_of H (.done m) k (B1 := 0) (B2 := B) (by omega) (Nat.le_refl 0) h

theorem progAllQueries_progBindRes {α β : Type} (H : Hash) (P : Bytes → Prop)
    (p : Program Bytes State (Result α)) (k : α → Program Bytes State (Result β))
    (h1 : progAllQueries H P p)
    (h2 : ∀ a, evalProgram H p = ok a → progAllQueries H P (k a)) :
    progAllQueries H P (progBindRes p k) := by
  unfold progBindRes
  rw [progAllQueries_progBind]
  refine ⟨h1, ?_⟩
  cases h : evalProgram H p with
  | ret a => simp only [Result.match.ok]; exact h2 a h
  | vis i k' =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
    simp only [Result.match.fail, progAllQueries]
  | div => simp only [Result.match.div, progAllQueries]

theorem progAllQueries_progBindConstRes {α β : Type} (H : Hash) (P : Bytes → Prop)
    (m : Result α) (k : α → Program Bytes State (Result β))
    (h : ∀ a, m = ok a → progAllQueries H P (k a)) :
    progAllQueries H P (progBindConstRes m k) :=
  progAllQueries_progBindRes H P (.done m) k trivial h

theorem progCountQueries_progBindRes_le {α β : Type} (H : Hash) (C : Bytes → Prop)
    (p : Program Bytes State (Result α)) (k : α → Program Bytes State (Result β))
    {c1 c2 : Nat} (h1 : progCountQueries H C p ≤ c1)
    (h2 : ∀ a, evalProgram H p = ok a → progCountQueries H C (k a) ≤ c2) :
    progCountQueries H C (progBindRes p k) ≤ c1 + c2 := by
  unfold progBindRes
  rw [progCountQueries_progBind]
  cases h : evalProgram H p with
  | ret a =>
    simp only [Result.match.ok]
    have hk := h2 a h
    omega
  | vis i k' =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
    simp only [Result.match.fail, progCountQueries]; omega
  | div =>
    simp only [Result.match.div, progCountQueries]; omega

theorem progCountQueries_progBindRes_le_of {α β : Type} (H : Hash) (C : Bytes → Prop)
    (p : Program Bytes State (Result α)) (k : α → Program Bytes State (Result β))
    {c c1 c2 : Nat} (hc : c1 + c2 ≤ c) (h1 : progCountQueries H C p ≤ c1)
    (h2 : ∀ a, evalProgram H p = ok a → progCountQueries H C (k a) ≤ c2) :
    progCountQueries H C (progBindRes p k) ≤ c :=
  (progCountQueries_progBindRes_le H C p k h1 h2).trans hc

theorem progCountQueries_progBindConstRes_le {α β : Type} (H : Hash) (C : Bytes → Prop)
    (m : Result α) (k : α → Program Bytes State (Result β))
    {c : Nat} (h : ∀ a, m = ok a → progCountQueries H C (k a) ≤ c) :
    progCountQueries H C (progBindConstRes m k) ≤ c := by
  unfold progBindConstRes
  exact progCountQueries_progBindRes_le_of H C (.done m) k (c1 := 0) (c2 := c) (by omega) (Nat.le_refl 0) h

/-! ## 2. Arithmetic Totality & Vector-Length Helpers -/

theorem reduce_u64_total (x : U64) : ∃ y, aspis_core.field.reduce_u64 x = ok y := by
  unfold aspis_core.field.reduce_u64
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem m31_add_total (x y : aspis_core.field.M31) :
    ∃ z, aspis_core.field.M31.add x y = ok z := by
  unfold aspis_core.field.M31.add
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
  split <;> exact ⟨_, rfl⟩

theorem m31_sub_total (x y : aspis_core.field.M31) :
    ∃ z, aspis_core.field.M31.sub x y = ok z := by
  unfold aspis_core.field.M31.sub
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
  split <;> exact ⟨_, rfl⟩

theorem m31_mul_total (x y : aspis_core.field.M31) :
    ∃ z, aspis_core.field.M31.mul x y = ok z := by
  unfold aspis_core.field.M31.mul
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
  obtain ⟨z, hz⟩ := reduce_u64_total _
  rw [hz]; exact ⟨z, bind_ok _ _⟩

theorem cm31_add_total (x y : aspis_core.field.CM31) :
    ∃ z, aspis_core.field.CM31.add x y = ok z := by
  unfold aspis_core.field.CM31.add
  obtain ⟨a, ha⟩ := m31_add_total x.a y.a
  obtain ⟨b, hb⟩ := m31_add_total x.b y.b
  simp only [ha, hb, bind_tc_eq, bind_ok]; exact ⟨_, rfl⟩

theorem cm31_sub_total (x y : aspis_core.field.CM31) :
    ∃ z, aspis_core.field.CM31.sub x y = ok z := by
  unfold aspis_core.field.CM31.sub
  obtain ⟨a, ha⟩ := m31_sub_total x.a y.a
  obtain ⟨b, hb⟩ := m31_sub_total x.b y.b
  simp only [ha, hb, bind_tc_eq, bind_ok]; exact ⟨_, rfl⟩

theorem cm31_mul_total (x y : aspis_core.field.CM31) :
    ∃ z, aspis_core.field.CM31.mul x y = ok z := by
  unfold aspis_core.field.CM31.mul aspis_core.field.M31.reduce_u64
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
  obtain ⟨m0, hm0⟩ := m31_mul_total x.a y.a
  obtain ⟨m1, hm1⟩ := m31_mul_total x.b y.b
  rw [hm0, bind_ok, hm1, bind_ok]
  obtain ⟨m2, hm2⟩ := reduce_u64_total _
  rw [hm2, bind_ok, bind_ok]
  obtain ⟨m, hm⟩ := m31_sub_total m0 m1
  obtain ⟨m3, hm3⟩ := m31_sub_total m2 m0
  obtain ⟨m4, hm4⟩ := m31_sub_total m3 m1
  simp only [hm, hm3, hm4, bind_tc_eq, bind_ok]; exact ⟨_, rfl⟩

theorem mul_by_r_total (x : aspis_core.field.CM31) :
    ∃ z, aspis_core.field.mul_by_r x = ok z := by
  unfold aspis_core.field.mul_by_r aspis_core.field.M31.double
  obtain ⟨m, hm⟩ := m31_add_total x.a x.a
  obtain ⟨m1, hm1⟩ := m31_sub_total m x.b
  obtain ⟨m2, hm2⟩ := m31_add_total x.b x.b
  obtain ⟨m3, hm3⟩ := m31_add_total x.a m2
  simp only [hm, hm1, hm2, hm3, bind_tc_eq, bind_ok]; exact ⟨_, rfl⟩

theorem qm31_add_total (x y : aspis_core.field.QM31) :
    ∃ z, aspis_core.field.QM31.add x y = ok z := by
  unfold aspis_core.field.QM31.add
  obtain ⟨a, ha⟩ := cm31_add_total x.c0 y.c0
  obtain ⟨b, hb⟩ := cm31_add_total x.c1 y.c1
  simp only [ha, hb, bind_tc_eq, bind_ok]; exact ⟨_, rfl⟩

theorem qm31_sub_total (x y : aspis_core.field.QM31) :
    ∃ z, aspis_core.field.QM31.sub x y = ok z := by
  unfold aspis_core.field.QM31.sub
  obtain ⟨a, ha⟩ := cm31_sub_total x.c0 y.c0
  obtain ⟨b, hb⟩ := cm31_sub_total x.c1 y.c1
  simp only [ha, hb, bind_tc_eq, bind_ok]; exact ⟨_, rfl⟩

theorem qm31_mul_total (x y : aspis_core.field.QM31) :
    ∃ z, aspis_core.field.QM31.mul x y = ok z := by
  unfold aspis_core.field.QM31.mul
  obtain ⟨m0, hm0⟩ := cm31_mul_total x.c0 y.c0
  obtain ⟨m1, hm1⟩ := cm31_mul_total x.c1 y.c1
  obtain ⟨c, hc⟩ := cm31_add_total x.c0 x.c1
  obtain ⟨c1, hc1⟩ := cm31_add_total y.c0 y.c1
  obtain ⟨m2, hm2⟩ := cm31_mul_total c c1
  obtain ⟨c2, hc2⟩ := mul_by_r_total m1
  obtain ⟨c3, hc3⟩ := cm31_add_total m0 c2
  obtain ⟨c4, hc4⟩ := cm31_sub_total m2 m0
  obtain ⟨c5, hc5⟩ := cm31_sub_total c4 m1
  simp only [hm0, hm1, hc, hc1, hm2, hc2, hc3, hc4, hc5, bind_tc_eq, bind_ok]; exact ⟨_, rfl⟩

theorem canonical_qm31_total (x : aspis_core.field.QM31) :
    ∃ z, aspis_core.field.wide_exact.canonical_qm31 x = ok z := by
  unfold aspis_core.field.wide_exact.canonical_qm31
    aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
  have hp : aspis_core.field.P.val ≠ 0 := by unfold aspis_core.field.P; decide
  have hrem : ∀ a : U32, ∃ b, (a % aspis_core.field.P) = ok b := fun a => by
    change ∃ b, UScalar.rem a aspis_core.field.P = ok b
    unfold UScalar.rem
    simp [hp]
  obtain ⟨m, hm⟩ := hrem x.c0.a
  obtain ⟨m1, hm1⟩ := hrem x.c0.b
  obtain ⟨m2, hm2⟩ := hrem x.c1.a
  obtain ⟨m3, hm3⟩ := hrem x.c1.b
  simp only [hm, hm1, hm2, hm3, bind_tc_eq, bind_ok]; exact ⟨_, rfl⟩

theorem wideExact_add_total (x y : aspis_core.field.wide_exact.WideExact) :
    ∃ z, aspis_core.field.wide_exact.WideExact.add x y = ok z := by
  unfold aspis_core.field.wide_exact.WideExact.add
  obtain ⟨q, hq⟩ := qm31_add_total x.c0 y.c0
  obtain ⟨q1, hq1⟩ := qm31_add_total x.c1 y.c1
  simp only [hq, hq1, bind_tc_eq, bind_ok]; exact ⟨_, rfl⟩

theorem wideExact_sub_total (x y : aspis_core.field.wide_exact.WideExact) :
    ∃ z, aspis_core.field.wide_exact.WideExact.sub x y = ok z := by
  unfold aspis_core.field.wide_exact.WideExact.sub
  obtain ⟨q, hq⟩ := qm31_sub_total x.c0 y.c0
  obtain ⟨q1, hq1⟩ := qm31_sub_total x.c1 y.c1
  simp only [hq, hq1, bind_tc_eq, bind_ok]; exact ⟨_, rfl⟩

theorem wideExact_mul_qm31_total (x : aspis_core.field.wide_exact.WideExact)
    (y : aspis_core.field.QM31) :
    ∃ z, aspis_core.field.wide_exact.WideExact.mul_qm31 x y = ok z := by
  unfold aspis_core.field.wide_exact.WideExact.mul_qm31
  obtain ⟨y1, hy1⟩ := canonical_qm31_total y
  obtain ⟨q, hq⟩ := qm31_mul_total x.c0 y1
  obtain ⟨q1, hq1⟩ := qm31_mul_total x.c1 y1
  simp only [hy1, hq, hq1, bind_tc_eq, bind_ok]; exact ⟨_, rfl⟩

theorem array_update_ok_of_lt {T : Type} {N : Usize} (a : Array T N) (i : Usize) (x : T)
    (hi : i.val < N.val) :
    ∃ a', Array.update a i x = ok a' := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  unfold Array.update
  simp [Array.length, a.property, hi, List.getElem?_eq_getElem hlen]

theorem array_index_usize_ok_of_lt {T : Type} {N : Usize} (a : Array T N) (i : Usize)
    (hi : i.val < N.val) :
    ∃ x, Array.index_usize a i = ok x := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val], by simp [Array.index_usize, Array.length, a.property, hi, List.getElem?_eq_getElem hlen]⟩

theorem final_sumcheck_vectors_loop0_len (s : Slice U8) :
    ∀ (rem : Nat) (f f' : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (j : Usize),
      j.val + rem = 64 →
      f.val.length = j.val →
      verifier.candidate.one_tx.final_sumcheck_vectors_loop0 s f j = ok f' →
      f'.val.length = 64 := by
  have h64 : (64#usize : Usize).val = 64 := by decide
  intro rem
  induction rem with
  | zero =>
    intro f f' j hj hlen hrun
    unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop0 at hrun
    rw [loop_step_2] at hrun
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hrun
    unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop0.body at hbody
    have hnotlt : ¬ (j < 64#usize) := by
      change ¬ (j.val < (64#usize : Usize).val); omega
    rw [if_neg hnotlt] at hbody
    have hcf := (res_ok_inj hbody).symm; subst hcf
    have hfeq := res_ok_inj hcont; subst hfeq
    omega
  | succ m ih =>
    intro f f' j hj hlen hrun
    unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop0 at hrun
    rw [loop_step_2] at hrun
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hrun
    unfold verifier.candidate.one_tx.final_sumcheck_vectors_loop0.body at hbody
    have hlt : j < 64#usize := by
      change j.val < (64#usize : Usize).val; omega
    rw [if_pos hlt] at hbody
    obtain ⟨we, _, h1⟩ := res_bind_eq_ok hbody
    obtain ⟨f1, hpush, h2⟩ := res_bind_eq_ok h1
    obtain ⟨j1, hj1, h3⟩ := res_bind_eq_ok h2
    have hj1' := q_res_lift_eq_ok hj1; subst hj1'
    have hcf := (res_ok_inj h3).symm; subst hcf
    have hj1v : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 := by
      rw [pv_usize_wrapping_add_val platformWord_holds j 1#usize (by simp; omega)]; simp
    have hf1_len : f1.val.length = j.val + 1 := by
      unfold alloc.vec.Vec.push at hpush
      dsimp only at hpush
      split at hpush
      · have hfeq := res_ok_inj hpush; subst hfeq; simp [hlen]
      · have hne := congrArg Result.match hpush
        simp [Result.match.fail, Result.match.ok] at hne
    exact ih f1 f' (Std.Usize.wrapping_add j 1#usize) (by omega) (by rw [hj1v]; exact hf1_len) hcont

theorem final_sumcheck_rounds_loop1_loop1_len
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (n : Usize)
    (r : aspis_core.field.QM31) (hn : n.val < 10000) :
    ∀ (rem : Nat) (nf nf' : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (m : Usize),
      m.val + rem = n.val →
      nf.val.length = m.val →
      verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 f n r nf m = ok nf' →
      nf'.val.length = n.val := by
  intro rem
  induction rem with
  | zero =>
    intro nf nf' m hm hlen hrun
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 at hrun
    rw [loop_step_2] at hrun
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hrun
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1.body at hbody
    have hnotlt : ¬ (m < n) := by change ¬ (m.val < n.val); omega
    rw [if_neg hnotlt] at hbody
    have hcf := (res_ok_inj hbody).symm; subst hcf
    have hfeq := res_ok_inj hcont; subst hfeq
    omega
  | succ k ih =>
    intro nf nf' m hm hlen hrun
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 at hrun
    rw [loop_step_2] at hrun
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hrun
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1.body at hbody
    have hlt : m < n := by change m.val < n.val; omega
    rw [if_pos hlt] at hbody
    simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hbody
    obtain ⟨_, _, h1⟩ := res_bind_eq_ok hbody
    obtain ⟨_, _, h2⟩ := res_bind_eq_ok h1
    obtain ⟨_, _, h3⟩ := res_bind_eq_ok h2
    obtain ⟨_, _, h4⟩ := res_bind_eq_ok h3
    obtain ⟨_, _, h5⟩ := res_bind_eq_ok h4
    obtain ⟨_, _, h6⟩ := res_bind_eq_ok h5
    obtain ⟨nf1, hpush, h7⟩ := res_bind_eq_ok h6
    have hcf := (res_ok_inj h7).symm; subst hcf
    have hm1v : (Std.Usize.wrapping_add m 1#usize).val = m.val + 1 := by
      rw [pv_usize_wrapping_add_val platformWord_holds m 1#usize (by simp; omega)]; simp
    have hnf1_len : nf1.val.length = m.val + 1 := by
      unfold alloc.vec.Vec.push at hpush
      dsimp only at hpush
      split at hpush
      · have hfeq := res_ok_inj hpush; subst hfeq; simp [hlen]
      · have hne := congrArg Result.match hpush
        simp [Result.match.fail, Result.match.ok] at hne
    exact ih nf1 nf' (Std.Usize.wrapping_add m 1#usize) (by omega) (by rw [hm1v]; exact hnf1_len) hcont

/-! ## 3. Prepare-Side Program `prepareViewProg` & `preparePackedProg` (`≤ 115`, `isPrepareQuery`, `0` Class-D) -/

private theorem isSemStepQuery_to_isPrepareQuery
    {pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    {q : Bytes} (h : isSemStepQuery q) :
    isPrepareQuery pub q := by
  rcases h with ⟨st, row, framed, hrow, rfl⟩ | ⟨st, rfl⟩ | ⟨st, rfl⟩
  · exact Or.inr (Or.inl (Or.inl ⟨st, row, framed, hrow, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨st, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨st, rfl⟩))

private theorem coreOpeningRow_to_isPrepareQuery
    {pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    (st : TrData) (row : U8) (payload : Slice U8)
    (hrow : 27 ≤ row.val ∧ row.val ≤ 32) :
    ∀ q, (q = qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte) ∨
      (∃ st' : State, q = qChallengeInput st') ∨
      (∃ st' : State, q = qAdvanceInput st')) → isPrepareQuery pub q := by
  intro q hq
  rcases hq with rfl | ⟨st', rfl⟩ | ⟨st', rfl⟩
  · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨toState st, row.val, payload.val.map Asm.sourceByte, hrow, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨st', rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨st', rfl⟩))

theorem r1_semantic_verify_unobserved_prepare_obi
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (semBytes : Slice U8) :
    OracleBoundedInRes liftVerRes
      (fun H => r1_semantic.verify_unobserved Asm.oracleDigest pub semBytes H) 82
      (isPrepareQuery pub) := by
  unfold r1_semantic.verify_unobserved
  apply obiRes_bind_const; intro _
  apply obiRes_bind_const; intro cf
  cases cf with
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never (α := r1_semantic.Verified Hash) residual
    refine obiRes_congr (fun _ => he) ?_
    exact obiRes_mono_B (obiRes_ok_lift liftVerRes (core.result.Result.Err e) _) (Nat.zero_le _)
  | Continue pref =>
    refine obiRes_bind_sub
      (obiRes_mono_P (r1_semantic_public_transcript_obi pub pref.c1_root) (fun q ⟨pb, hpb, hq⟩ =>
        Or.inl ⟨pb, toState pref.c1_root, hpb, hq⟩))
      (by decide) fun r1 => ?_
    cases r1 with
    | Err e =>
      simp only [liftSemRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
      obtain ⟨e', he'⟩ := from_residual_never (α := r1_semantic.Verified Hash) (core.result.Result.Err e)
      refine obiRes_congr (fun _ => he') ?_
      exact obiRes_mono_B (obiRes_ok_lift liftVerRes (core.result.Result.Err e') _) (Nat.zero_le _)
    | Ok st0 =>
      simp only [liftSemRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
      simp only [← bind_tc_eq]
      refine obiRes_bind_sub
        (obiRes_mono_P (r1_wire_begin_obi pref st0) (fun _ h => isSemStepQuery_to_isPrepareQuery h))
        (by decide) fun p => ?_
      rcases p with ⟨r2, st1⟩
      dsimp only [liftSemPair]
      apply obiRes_bind_const; intro cf2
      cases cf2 with
      | Break residual =>
        obtain ⟨e, he⟩ := from_residual_never (α := r1_semantic.Verified Hash) residual
        refine obiRes_congr (fun _ => he) ?_
        exact obiRes_mono_B (obiRes_ok_lift liftVerRes (core.result.Result.Err e) _) (Nat.zero_le _)
      | Continue ch =>
        exact obiRes_mono_P (r1_semantic_verify_finish_obi pub pref st1 ch)
          (fun _ h => isSemStepQuery_to_isPrepareQuery h)

theorem second_alpha_prepare_obi
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (st : TrData) (v : verifier.View) :
    OracleBoundedInRes (liftTrPair aspis_core.field.wide_exact.WideExact)
      (fun H => verifier.second_alpha Asm.oracleDigest (liftTr st H) v) 3
      (isPrepareQuery pub) := by
  unfold verifier.second_alpha
  apply obiRes_bind_const; intro i
  apply obiRes_ite
  · intro _
    apply obiRes_bind_const; intro _
    apply obiRes_bind_const; intro _
    apply obiRes_bind_const; intro _
    apply obiRes_bind_const; intro _
    apply obiRes_bind_const; intro _
    exact obiRes_mono_P (transcript_scalar_obi st 30#u8 _ false)
      (coreOpeningRow_to_isPrepareQuery st 30#u8 _ (by decide))
  · intro _
    exact obiRes_mono_B
      (obiRes_ok_lift (liftTrPair _) (aspis_core.field.wide_exact.WideExact.ZERO, st) _) (by omega)

theorem prepared_new_prepare_obi (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : VerData) (vw : verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    OracleBoundedInRes (idLift ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize))
      (fun H => verifier.Prepared.new Asm.oracleDigest (liftVer v H) vw H g) 33
      (isPrepareQuery pub) := by
  unfold verifier.Prepared.new
  simp only [sem_state_liftVer, bind_ok]
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_new_obi v.transcript.state vw.variant) (fun q ⟨tag, htag, hq⟩ =>
      Or.inr (Or.inl (Or.inr (Or.inl ⟨tag, toState v.transcript.state, htag, hq⟩)))))
    (by decide) fun t => ?_
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_scalar_obi t 27#u8 vw.y1 true)
      (coreOpeningRow_to_isPrepareQuery t 27#u8 vw.y1 (by decide)))
    (by decide) fun p1 => ?_
  rcases p1 with ⟨gamma, t1⟩; dsimp only [liftTrPair]
  apply obiRes_bind_const; intro _
  apply obiRes_bind_const; intro s
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_scalar_obi t1 28#u8 s false)
      (coreOpeningRow_to_isPrepareQuery t1 28#u8 s (by decide)))
    (by decide) fun p2 => ?_
  rcases p2 with ⟨kappa, t2⟩; dsimp only [liftTrPair]
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_scalar_obi t2 29#u8 vw.round0 false)
      (coreOpeningRow_to_isPrepareQuery t2 29#u8 vw.round0 (by decide)))
    (by decide) fun p3 => ?_
  rcases p3 with ⟨alpha0, t3⟩; dsimp only [liftTrPair]
  refine obiRes_bind_sub (second_alpha_prepare_obi pub t3 vw) (by decide) fun p4 => ?_
  rcases p4 with ⟨we, t4⟩; dsimp only [liftTrPair]
  apply obiRes_bind_const; intro i
  apply obiRes_ite <;> intro _
  · refine obiRes_bind_sub
      (obiRes_mono_P (transcript_queries_obi t4 31#u8 vw.final_message)
        (coreOpeningRow_to_isPrepareQuery t4 31#u8 vw.final_message (by decide)))
      (by decide) fun p5 => ?_
    rcases p5 with ⟨r, t5⟩; dsimp only [liftTrPair]
    apply obiRes_bind_const; intro cf
    cases cf with
    | Break residual => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
    | Continue val =>
      apply obiRes_bind_const_eq; intro i1 hi1
      have hi1' := q_res_lift_eq_ok hi1; subst hi1'
      apply obiRes_bind_const; intro s1
      have h32 : 27 ≤ (Std.U8.wrapping_add 31#u8 1#u8).val ∧
          (Std.U8.wrapping_add 31#u8 1#u8).val ≤ 32 := by decide
      refine obiRes_bind_sub
        (obiRes_mono_P (transcript_scalar_k_obi t5 (Std.U8.wrapping_add 31#u8 1#u8) s1)
          (coreOpeningRow_to_isPrepareQuery t5 _ s1 h32))
        (by decide) fun p6 => ?_
      rcases p6 with ⟨rho, t6⟩; dsimp only [liftTrPair]
      apply obiRes_bind_const; intro g1
      have hr : ∀ H, (liftVer v H).roots = v.roots := fun _ => rfl
      have ha : ∀ H, (liftVer v H).alpha = v.alpha := fun _ => rfl
      have hz : ∀ H, (liftVer v H).z = v.z := fun _ => rfl
      have hs6 : ∀ H, (liftTr t6 H).state = t6 := fun _ => rfl
      refine obiRes_congr (fun H => by
        rw [prepared_claim_indep platform v vw.y1 vw.inactive g1 kappa H, hr H, ha H, hz H, hs6 H]) ?_
      exact obiRes_const _ _
  · refine obiRes_bind_sub
      (obiRes_mono_P (transcript_queries_obi t4 30#u8 vw.final_message)
        (coreOpeningRow_to_isPrepareQuery t4 30#u8 vw.final_message (by decide)))
      (by decide) fun p5 => ?_
    rcases p5 with ⟨r, t5⟩; dsimp only [liftTrPair]
    apply obiRes_bind_const; intro cf
    cases cf with
    | Break residual => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
    | Continue val =>
      apply obiRes_bind_const_eq; intro i1 hi1
      have hi1' := q_res_lift_eq_ok hi1; subst hi1'
      apply obiRes_bind_const; intro s1
      have h31 : 27 ≤ (Std.U8.wrapping_add 30#u8 1#u8).val ∧
          (Std.U8.wrapping_add 30#u8 1#u8).val ≤ 32 := by decide
      refine obiRes_bind_sub
        (obiRes_mono_P (transcript_scalar_k_obi t5 (Std.U8.wrapping_add 30#u8 1#u8) s1)
          (coreOpeningRow_to_isPrepareQuery t5 _ s1 h31))
        (by decide) fun p6 => ?_
      rcases p6 with ⟨rho, t6⟩; dsimp only [liftTrPair]
      apply obiRes_bind_const; intro g1
      have hr : ∀ H, (liftVer v H).roots = v.roots := fun _ => rfl
      have ha : ∀ H, (liftVer v H).alpha = v.alpha := fun _ => rfl
      have hz : ∀ H, (liftVer v H).z = v.z := fun _ => rfl
      have hs6 : ∀ H, (liftTr t6 H).state = t6 := fun _ => rfl
      refine obiRes_congr (fun H => by
        rw [prepared_claim_indep platform v vw.y1 vw.inactive g1 kappa H, hr H, ha H, hz H, hs6 H]) ?_
      exact obiRes_const _ _

theorem preparePackedFromView_obi (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    OracleBoundedIn
      (fun H => preparePackedFromView pub v H hook g) 115
      (isPrepareQuery pub) := by
  rw [← obiRes_iff_obi]
  unfold preparePackedFromView
  refine obiRes_bind_sub (r1_semantic_verify_unobserved_prepare_obi pub v.semantic) (by decide) fun r5 => ?_
  cases r5 with
  | Err e =>
    simp only [liftVerRes, core.result.Result.map_err,
      verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError,
      verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_tc_eq, bind_ok]
    exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
  | Ok val2 =>
    simp only [liftVerRes, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    simp only [← bind_tc_eq]
    apply obiRes_bind_const; intro _
    exact prepared_new_prepare_obi platform pub val2 v g

/-- Canonical oracle program for `preparePackedFromView`: depends ONLY on `(pub, v, hook, g)`
(independent of outer proof byte layout). -/
def prepareViewProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    Program Bytes State
      (Result ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize)) :=
  Classical.choose (preparePackedFromView_obi platformWord_holds pub v hook g)

theorem evalProgram_prepareViewProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    evalProgram H (prepareViewProg pub v hook g) = preparePackedFromView pub v H hook g :=
  (Classical.choose_spec (preparePackedFromView_obi platformWord_holds pub v hook g)).1 H

theorem queries_prepareViewProg_le
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    queries H (prepareViewProg pub v hook g) ≤ 115 :=
  (Classical.choose_spec (preparePackedFromView_obi platformWord_holds pub v hook g)).2.1 H

theorem progAllQueries_prepareViewProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    progAllQueries H (isPrepareQuery pub) (prepareViewProg pub v hook g) :=
  (Classical.choose_spec (preparePackedFromView_obi platformWord_holds pub v hook g)).2.2 H

/-- Oracle program for `one_tx.prepare_packed`: parses `proof` via `preparePackedParse` (pure),
then delegates to `prepareViewProg`. -/
def preparePackedProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    Program Bytes State
      (Result ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize)) :=
  progBindConstRes (preparePackedParse proof) fun rv =>
    match rv with
    | core.result.Result.Ok v => prepareViewProg pub v hook g
    | core.result.Result.Err e => .done (ok (core.result.Result.Err e, g))

theorem evalProgram_preparePackedProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    evalProgram H (preparePackedProg pub proof hook g) =
      verifier.candidate.one_tx.prepare_packed Asm.oracleDigest pub proof H hook g := by
  rw [prepare_packed_eq_parse_bind]
  unfold preparePackedProg
  rw [evalProgram_progBindConstRes]
  congr 1; funext rv
  cases rv with
  | Ok v => exact evalProgram_prepareViewProg pub v hook g H
  | Err e => rfl

theorem queries_preparePackedProg_le
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    queries H (preparePackedProg pub proof hook g) ≤ 115 := by
  unfold preparePackedProg
  refine queries_progBindConstRes_le H _ _ fun rv _ => ?_
  cases rv with
  | Ok v => exact queries_prepareViewProg_le pub v hook g H
  | Err e => simp [queries]

theorem progAllQueries_preparePackedProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    progAllQueries H (isPrepareQuery pub) (preparePackedProg pub proof hook g) := by
  unfold preparePackedProg
  refine progAllQueries_progBindConstRes H _ _ _ fun rv _ => ?_
  cases rv with
  | Ok v => exact progAllQueries_prepareViewProg pub v hook g H
  | Err e => trivial

theorem progCountQueries_preparePackedProg_D_zero
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    progCountQueries H isClassD (preparePackedProg pub proof hook g) = 0 :=
  progCountQueries_eq_zero_of_disjoint H (fun _ h => isPrepareQuery_disjoint_isClassD h) _
    (progAllQueries_preparePackedProg pub proof hook g H)

theorem preparePackedProg_eq_of_slice8
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (s1 s2 : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (hl1 : 28359 ≤ s1.val.length) (hl2 : 28359 ≤ s2.val.length)
    (heq : s1.val.slice 8 28359 = s2.val.slice 8 28359) :
    preparePackedProg pub s1 hook g = preparePackedProg pub s2 hook g := by
  unfold preparePackedProg
  rw [preparePackedParse_eq_of_slice8 s1 s2 hl1 hl2 heq]

/-! ## 4. Explicit 3-Query Program for `Transcript.scalar_k` -/

/-- Exact 3-query oracle program for `Transcript.scalar_k`:
1. absorb `qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte)`,
2. squeeze `qChallengeInput (toState absorbed)`,
3. advance `qAdvanceInput (toState absorbed)`. -/
def scalarKProg (st : TrData) (row : U8) (payload : Slice U8) :
    Program Bytes State (Result (aspis_core.field.QM31 × TrData)) :=
  .ask (qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte)) fun absSt =>
    let absorbed := Asm.sourceState absSt
    .ask (qChallengeInput (toState absorbed)) fun blkSt =>
      let blk := Asm.sourceState blkSt
      .ask (qAdvanceInput (toState absorbed)) fun advSt =>
        let adv := Asm.sourceState advSt
        .done (do
          let out ← sampler.qm31_sample blk
          let i ← Aeneas.Std.lift (UScalar.cast .Usize row)
          let we ← aspis_core.field.wide_exact.WideExact.from_qm31 out
          trace.value 4#u16 i we
          ok (out, adv))

private theorem flatMap_parts_4_qcoin (a b c d : Slice U8) :
    (Array.to_slice (Array.make 4#usize [a, b, c, d])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) =
    a.val.map Asm.sourceByte ++ b.val.map Asm.sourceByte ++
      (c.val.map Asm.sourceByte ++ d.val.map Asm.sourceByte) := by
  simp [Array.to_slice, Array.make, List.append_assoc]

private theorem flatMap_parts_2_qcoin (a b : Slice U8) :
    (Array.to_slice (Array.make 2#usize [a, b])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) =
    a.val.map Asm.sourceByte ++ b.val.map Asm.sourceByte := by
  simp [Array.to_slice, Array.make]

private theorem flatMap_absorb_eq (st : TrData) (row : U8) (payload : Slice U8) :
    (Array.to_slice (Array.make 4#usize
      [ Array.to_slice st
      , Array.to_slice (Array.make 2#usize [0#u8, Std.U8.wrapping_add 160#u8 row])
      , Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (Slice.len payload)))
      , payload ])).val.flatMap (fun part => part.val.map Asm.sourceByte) =
    qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte) := by
  rw [flatMap_parts_4_qcoin]
  have ha1 : (Array.to_slice st).val = st.val := by simp [Array.to_slice]
  have ha2 : (Array.to_slice (Array.make 2#usize [0#u8, Std.U8.wrapping_add 160#u8 row])).val.map
      Asm.sourceByte = [Asm.sourceByte 0#u8, Asm.sourceByte (Std.U8.wrapping_add 160#u8 row)] := by
    simp [Array.to_slice, Array.make]
  have ha3 : (Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (Slice.len payload)))).val =
      (core.num.U32.to_le_bytes (UScalar.cast .U32 (Slice.len payload))).val := by
    simp [Array.to_slice]
  have hz : Asm.sourceByte 0#u8 = 0 := by decide
  rw [ha1, array32_map_sourceByte_eq_bytes, ha2, hz, sourceByte_wrapping_add_160,
    ha3, u32_to_le_bytes_cast_slice_len]
  rfl

private theorem flatMap_sq_eq (a : Array U8 32#usize) :
    (Array.to_slice (Array.make 2#usize
      [Array.to_slice a, Array.to_slice (Array.make 1#usize [1#u8])])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) = qChallengeInput (toState a) := by
  rw [flatMap_parts_2_qcoin]
  have ha1 : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
  have ha2 : (Array.to_slice (Array.make 1#usize [1#u8])).val.map Asm.sourceByte =
      [Asm.sourceByte 1#u8] := by simp [Array.to_slice, Array.make]
  have h1 : Asm.sourceByte 1#u8 = 1 := by decide
  rw [ha1, array32_map_sourceByte_eq_bytes, ha2, h1]
  rfl

private theorem flatMap_adv_eq (a : Array U8 32#usize) :
    (Array.to_slice (Array.make 2#usize
      [Array.to_slice a, Array.to_slice (Array.make 1#usize [2#u8])])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) = qAdvanceInput (toState a) := by
  rw [flatMap_parts_2_qcoin]
  have ha1 : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
  have ha2 : (Array.to_slice (Array.make 1#usize [2#u8])).val.map Asm.sourceByte =
      [Asm.sourceByte 2#u8] := by simp [Array.to_slice, Array.make]
  have h2 : Asm.sourceByte 2#u8 = 2 := by decide
  rw [ha1, array32_map_sourceByte_eq_bytes, ha2, h2]
  rfl

private theorem resMap_bind_right {α β γ : Type} (f : β → γ) (m : Result α) (k : α → Result β) :
    resMap f (Std.bind m k) = Std.bind m (fun a => resMap f (k a)) := by
  cases m with
  | ret a => simp [bind_ok]
  | vis e k' =>
    obtain ⟨err, herr⟩ := result_vis_eq_fail e k'; rw [herr]
    simp [resMap, bind_fail]
  | div => simp [resMap, bind_div]

theorem evalProgram_scalarKProg (st : TrData) (row : U8) (payload : Slice U8) (H : Hash) :
    transcript.Transcript.scalar_k Asm.oracleDigest (liftTr st H) row payload =
      resMap (fun p => liftTrPair aspis_core.field.QM31 p H)
        (evalProgram H (scalarKProg st row payload)) := by
  unfold transcript.Transcript.scalar_k transcript.Transcript.block transcript.Transcript.absorb
    scalarKProg liftTr liftTrPair
  simp only [evalProgram, Aeneas.Std.lift, bind_tc_eq, std_bind_assoc, bind_ok]
  change (do
    let a1 ← ok (Asm.sourceState (H (Asm.digestAddress _)))
    let blk ← ok (Asm.sourceState (H (Asm.digestAddress _)))
    let a ← ok (Asm.sourceState (H (Asm.digestAddress _)))
    let out ← sampler.qm31_sample blk
    let we ← aspis_core.field.wide_exact.WideExact.from_qm31 out
    trace.value 4#u16 (UScalar.cast .Usize row) we
    ok (out, ({ state := a, hash := H } : transcript.Transcript Hash))) = _
  have habs : Asm.digestAddress (Array.to_slice (Array.make 4#usize
      [ Array.to_slice st
      , Array.to_slice (Array.make 2#usize [0#u8, Std.U8.wrapping_add 160#u8 row])
      , Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (Slice.len payload)))
      , payload ])) =
      qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte) :=
    flatMap_absorb_eq st row payload
  rw [habs]
  simp only [bind_tc_eq, bind_ok]
  set absorbed := Asm.sourceState (H (qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte)))
  have hsq : Asm.digestAddress (Array.to_slice (Array.make 2#usize
      [Array.to_slice absorbed, Array.to_slice (Array.make 1#usize [1#u8])])) =
      qChallengeInput (toState absorbed) := flatMap_sq_eq absorbed
  have hadv : Asm.digestAddress (Array.to_slice (Array.make 2#usize
      [Array.to_slice absorbed, Array.to_slice (Array.make 1#usize [2#u8])])) =
      qAdvanceInput (toState absorbed) := flatMap_adv_eq absorbed
  rw [hsq, hadv, resMap_bind_right]
  congr 1; funext out
  rw [resMap_bind_right]
  congr 1; funext we
  unfold trace.value
  rw [bind_ok, bind_ok, resMap_ok]
  rfl

theorem queries_scalarKProg (st : TrData) (row : U8) (payload : Slice U8) (H : Hash) :
    queries H (scalarKProg st row payload) = 3 := by
  simp [scalarKProg, queries]

theorem progAllQueries_scalarKProg (st : TrData) (row : U8) (payload : Slice U8) (H : Hash)
    (hrow : 33 ≤ row.val ∧ row.val ≤ 39) (hlen : payload.val.length = 64) :
    progAllQueries H isFinalSumcheckQuery (scalarKProg st row payload) := by
  refine ⟨Or.inl (isClassD_of_row_range (toState st) row payload hrow hlen),
    Or.inr (Or.inl ⟨_, rfl⟩), Or.inr (Or.inr ⟨_, rfl⟩), trivial⟩

theorem progCountQueries_scalarKProg_D (st : TrData) (row : U8) (payload : Slice U8) (H : Hash)
    (hrow : 33 ≤ row.val ∧ row.val ≤ 39) (hlen : payload.val.length = 64) :
    progCountQueries H isClassD (scalarKProg st row payload) = 1 := by
  have hd : isClassD (qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte)) :=
    isClassD_of_row_range (toState st) row payload hrow hlen
  have hnsq : ¬ isClassD (qChallengeInput (toState (Asm.sourceState
      (H (qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte)))))) :=
    qChallengeInput_not_isClassD _
  have hnadv : ¬ isClassD (qAdvanceInput (toState (Asm.sourceState
      (H (qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte)))))) :=
    qAdvanceInput_not_isClassD _
  simp [scalarKProg, progCountQueries, hd, hnsq, hnadv]

/-! ## 5. Final-Sumcheck Programs (`pack` vs `verify`) & Lockstep Coincidence -/

/-- Explicit oracle program for `one_tx.final_sumcheck_rounds_loop1` (6 rounds, rows `34..39`). -/
def finalSumcheckRoundsLoop1Prog (i : U32) :
    Nat → Usize → alloc.vec.Vec aspis_core.field.wide_exact.WideExact → TrData →
    alloc.vec.Vec aspis_core.field.wide_exact.WideExact → alloc.vec.Vec U8 →
    Program Bytes State (Result (alloc.vec.Vec U8))
  | 0, _, _, _, _, out => .done (ok out)
  | m + 1, s, f, t, u, out =>
    progBindConstRes (alloc.vec.Vec.len f / 2#usize) fun n =>
    progBindConstRes (verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0
      { start := 0#usize, «end» := n } f u
      aspis_core.field.wide_exact.WideExact.ZERO
      aspis_core.field.wide_exact.WideExact.ZERO
      aspis_core.field.wide_exact.WideExact.ZERO) fun st =>
    progBindConstRes (aspis_core.field.wide_exact.WideExact.sub st.2.2 st.2.1) fun we =>
    progBindConstRes (aspis_core.field.wide_exact.WideExact.sub we st.2.1) fun we1 =>
    progBindConstRes (aspis_core.field.wide_exact.WideExact.add we1 st.1) fun we2 =>
    progBindConstRes (aspis_core.field.wide_exact.WideExact.mul_m31 we2 i) fun c2 =>
    progBindConstRes (aspis_core.field.wide_exact.WideExact.to_le_bytes st.1) fun a =>
    progBindConstRes (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (Array.to_slice a)) fun out1 =>
    progBindConstRes (aspis_core.field.wide_exact.WideExact.to_le_bytes c2) fun a1 =>
    progBindConstRes (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 (Array.to_slice a1)) fun out2 =>
    let row := Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)
    let lo := Std.Usize.wrapping_mul 64#usize s
    let hi := Std.Usize.wrapping_add lo 64#usize
    progBindConstRes (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) out2
      { start := lo, «end» := hi }) fun s5 =>
    progBindRes (scalarKProg t row s5) fun rt =>
    progBindConstRes (verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 f n rt.1
      (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n) 0#usize) fun next_f1 =>
    progBindConstRes (verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop2 u n rt.1
      (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n) 0#usize) fun next_u1 =>
    finalSumcheckRoundsLoop1Prog i m (Std.Usize.wrapping_add s 1#usize) next_f1 rt.2 next_u1 out2

theorem evalProgram_finalSumcheckRoundsLoop1Prog (i : U32) (H : Hash) :
    ∀ (rem : Nat) (s : Usize)
      (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (t : TrData)
      (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (out : alloc.vec.Vec U8),
      s.val + rem = 6 →
      evalProgram H (finalSumcheckRoundsLoop1Prog i rem s f t u out) =
        verifier.candidate.one_tx.final_sumcheck_rounds_loop1 Asm.oracleDigest
          { start := s, «end» := 6#usize } f (liftTr t H) u i out := by
  intro rem
  induction rem with
  | zero =>
    intro s f t u out hs
    unfold finalSumcheckRoundsLoop1Prog verifier.candidate.one_tx.final_sumcheck_rounds_loop1
    rw [loop_step_5, final_sumcheck_rounds_loop1_body_none Asm.oracleDigest i s (by omega), bind_ok]
    rfl
  | succ m ih =>
    intro s f t u out hs
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platformWord_holds s 6#usize (by simp; omega) (by simp)
    have hs'_eq : s' = Std.Usize.wrapping_add s 1#usize := by
      apply UScalar.eq_of_val_eq
      rw [pv_usize_wrapping_add_val platformWord_holds s 1#usize (by simp; omega)]; simp [hs'v]
    subst hs'_eq
    unfold finalSumcheckRoundsLoop1Prog
    conv_rhs =>
      unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1
      rw [loop_step_5, final_sumcheck_rounds_loop1_body_some Asm.oracleDigest i s _ hnext]
    simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, Aeneas.Std.lift,
      bind_tc_eq, std_bind_assoc, bind_ok]
    congr 1; funext n
    congr 1; funext st
    congr 1; funext we
    congr 1; funext we1
    congr 1; funext we2
    congr 1; funext c2
    congr 1; funext a
    congr 1; funext out1
    congr 1; funext a1
    congr 1; funext out2
    congr 1; funext s5
    rw [evalProgram_scalarKProg]
    cases hsk : evalProgram H (scalarKProg t _ s5) with
    | ret rt =>
      simp only [resMap_ok, liftTrPair, bind_tc_eq, bind_ok]
      congr 1; funext nf1
      congr 1; funext nu1
      exact ih (Std.Usize.wrapping_add s 1#usize) nf1 rt.2 nu1 out2 (by omega)
    | vis e k' =>
      obtain ⟨err, herr⟩ := result_vis_eq_fail e k'; rw [herr]
      simp [resMap, bind_tc_eq, bind_fail]
    | div =>
      simp [resMap, bind_tc_eq, bind_div]

private theorem row_round_add_range (s : Usize) (hs : s.val < 6) :
    33 ≤ (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)).val ∧
    (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)).val ≤ 39 := by
  have hrr : verifier.candidate.one_tx.ROW_ROUND.val = 34 := by
    unfold verifier.candidate.one_tx.ROW_ROUND; decide
  have hc : (UScalar.cast .U8 s).val = s.val := by
    change (BitVec.setWidth 8 s.bv).toNat = s.val
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (show s.bv.toNat < 2 ^ 8 from Nat.lt_trans hs (by decide))
  have hadd : (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)).val =
      (34 + s.val) % 256 := by
    rw [← hrr, ← hc]
    exact BitVec.toNat_add _ _
  rw [hadd, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem usize_mul_64_vals (s : Usize) (hs : s.val < 6) :
    (Std.Usize.wrapping_mul 64#usize s).val = 64 * s.val ∧
    (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 64#usize s) 64#usize).val = 64 * s.val + 64 := by
  have hm : (Std.Usize.wrapping_mul 64#usize s).val = 64 * s.val := by
    have h1 := PlatformWord.usize_wrapping_mul_val 64#usize s (by simp; omega)
    simpa using h1
  have ha : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 64#usize s) 64#usize).val =
      64 * s.val + 64 := by
    rw [pv_usize_wrapping_add_val platformWord_holds _ 64#usize (by simp [hm]; omega), hm]; simp
  exact ⟨hm, ha⟩

theorem queries_finalSumcheckRoundsLoop1Prog_le (i : U32) (H : Hash) :
    ∀ (rem : Nat) (s : Usize)
      (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (t : TrData)
      (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (out : alloc.vec.Vec U8),
      s.val + rem = 6 →
      queries H (finalSumcheckRoundsLoop1Prog i rem s f t u out) ≤ 3 * rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _; simp [finalSumcheckRoundsLoop1Prog, queries]
  | succ m ih =>
    intro s f t u out hs
    unfold finalSumcheckRoundsLoop1Prog
    have hs'v : (Std.Usize.wrapping_add s 1#usize).val = s.val + 1 := by
      rw [pv_usize_wrapping_add_val platformWord_holds s 1#usize (by simp; omega)]; simp
    repeat (refine queries_progBindConstRes_le H _ _ fun _ _ => ?_)
    refine queries_progBindRes_le_of H _ _ (B1 := 3) (B2 := 3 * m) (by omega)
      (by rw [queries_scalarKProg]) (fun rt _ => ?_)
    refine queries_progBindConstRes_le H _ _ fun _ _ => ?_
    refine queries_progBindConstRes_le H _ _ fun _ _ => ?_
    exact ih _ _ _ _ _ (by omega)

theorem progAllQueries_finalSumcheckRoundsLoop1Prog (i : U32) (H : Hash) :
    ∀ (rem : Nat) (s : Usize)
      (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (t : TrData)
      (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (out : alloc.vec.Vec U8),
      s.val + rem = 6 →
      progAllQueries H isFinalSumcheckQuery (finalSumcheckRoundsLoop1Prog i rem s f t u out) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _; trivial
  | succ m ih =>
    intro s f t u out hs
    unfold finalSumcheckRoundsLoop1Prog
    have hs'v : (Std.Usize.wrapping_add s 1#usize).val = s.val + 1 := by
      rw [pv_usize_wrapping_add_val platformWord_holds s 1#usize (by simp; omega)]; simp
    repeat (refine progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_)
    rename_i s5 hs5
    obtain ⟨hlo, hhi⟩ := usize_mul_64_vals s (by omega)
    have hs5_len : s5.val.length = 64 := by
      have := vec_index_range_len _ s5 _ _ hs5; omega
    refine progAllQueries_progBindRes H _ _ _
      (progAllQueries_scalarKProg t _ s5 H (row_round_add_range s (by omega)) hs5_len)
      fun rt _ => ?_
    refine progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_
    refine progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_
    exact ih _ _ _ _ _ (by omega)

theorem progCountQueries_finalSumcheckRoundsLoop1Prog_D_le (i : U32) (H : Hash) :
    ∀ (rem : Nat) (s : Usize)
      (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (t : TrData)
      (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (out : alloc.vec.Vec U8),
      s.val + rem = 6 →
      progCountQueries H isClassD (finalSumcheckRoundsLoop1Prog i rem s f t u out) ≤ rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _; simp [finalSumcheckRoundsLoop1Prog, progCountQueries]
  | succ m ih =>
    intro s f t u out hs
    unfold finalSumcheckRoundsLoop1Prog
    have hs'v : (Std.Usize.wrapping_add s 1#usize).val = s.val + 1 := by
      rw [pv_usize_wrapping_add_val platformWord_holds s 1#usize (by simp; omega)]; simp
    repeat (refine progCountQueries_progBindConstRes_le H _ _ _ fun _ _ => ?_)
    rename_i s5 hs5
    obtain ⟨hlo, hhi⟩ := usize_mul_64_vals s (by omega)
    have hs5_len : s5.val.length = 64 := by
      have := vec_index_range_len _ s5 _ _ hs5; omega
    refine progCountQueries_progBindRes_le_of H isClassD _ _ (c1 := 1) (c2 := m) (by omega)
      (by rw [progCountQueries_scalarKProg_D t _ s5 H (row_round_add_range s (by omega)) hs5_len])
      (fun rt _ => ?_)
    refine progCountQueries_progBindConstRes_le H _ _ _ fun _ _ => ?_
    refine progCountQueries_progBindConstRes_le H _ _ _ fun _ _ => ?_
    exact ih _ _ _ _ _ (by omega)

/-- Monotonicity of `out` in `finalSumcheckRoundsLoop1Prog`: later rounds only append bytes,
so the prefix `out.val` is preserved verbatim in `cert_out.val`. -/
theorem finalSumcheckRoundsLoop1Prog_prefix (i : U32) (H : Hash) :
    ∀ (rem : Nat) (s : Usize)
      (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (t : TrData)
      (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
      (out cert_out : alloc.vec.Vec U8),
      evalProgram H (finalSumcheckRoundsLoop1Prog i rem s f t u out) = ok cert_out →
      out.val.length ≤ cert_out.val.length ∧ cert_out.val.take out.val.length = out.val := by
  intro rem
  induction rem with
  | zero =>
    intro s f t u out cert_out hev
    simp only [finalSumcheckRoundsLoop1Prog, evalProgram] at hev
    have := res_ok_inj hev; subst this
    exact ⟨Nat.le_refl _, List.take_length⟩
  | succ m ih =>
    intro s f t u out cert_out hev
    unfold finalSumcheckRoundsLoop1Prog at hev
    simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hev
    obtain ⟨n, _, hev⟩ := res_bind_eq_ok hev
    obtain ⟨st, _, hev⟩ := res_bind_eq_ok hev
    obtain ⟨we, _, hev⟩ := res_bind_eq_ok hev
    obtain ⟨we1, _, hev⟩ := res_bind_eq_ok hev
    obtain ⟨we2, _, hev⟩ := res_bind_eq_ok hev
    obtain ⟨c2, _, hev⟩ := res_bind_eq_ok hev
    obtain ⟨a, _, hev⟩ := res_bind_eq_ok hev
    obtain ⟨out1, hext1, hev⟩ := res_bind_eq_ok hev
    obtain ⟨a1, _, hev⟩ := res_bind_eq_ok hev
    obtain ⟨out2, hext2, hev⟩ := res_bind_eq_ok hev
    obtain ⟨s5, _, hev⟩ := res_bind_eq_ok hev
    obtain ⟨rt, _, hev⟩ := res_bind_eq_ok hev
    obtain ⟨nf1, _, hev⟩ := res_bind_eq_ok hev
    obtain ⟨nu1, _, hev⟩ := res_bind_eq_ok hev
    have hout1 := vec_extend_from_slice_val out (Array.to_slice a) out1 hext1
    have hout2 := vec_extend_from_slice_val out1 (Array.to_slice a1) out2 hext2
    obtain ⟨hlen, htake⟩ := ih _ nf1 rt.2 nu1 out2 cert_out hev
    have hout2_val : out2.val = out.val ++ ((Array.to_slice a).val ++ (Array.to_slice a1).val) := by
      rw [hout2, hout1, List.append_assoc]
    have hlen_le : out.val.length ≤ out2.val.length := by rw [hout2_val, List.length_append]; omega
    refine ⟨by omega, ?_⟩
    calc
      cert_out.val.take out.val.length
        = (cert_out.val.take out2.val.length).take out.val.length := by
            rw [List.take_take, Nat.min_eq_left hlen_le]
      _ = out2.val.take out.val.length := by rw [htake]
      _ = out.val := by rw [hout2_val, List.take_left]

/-- Explicit oracle program for `one_tx.final_sumcheck_rounds` (row 33 + rows 34..39). -/
def finalSumcheckRoundsProg
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31) :
    Program Bytes State (Result (alloc.vec.Vec U8)) :=
  progBindConstRes (verifier.candidate.one_tx.claims_bytes claim rhs2) fun cb =>
  progBindRes (scalarKProg p.state verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice cb)) fun pr =>
  let u := alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact 64#usize
  progBindConstRes (verifier.candidate.one_tx.final_sumcheck_rounds_loop0 relation query pr.1 u 0#usize) fun u1 =>
  let i := Std.U32.wrapping_shl 1#u32 30#u32
  finalSumcheckRoundsLoop1Prog i 6 0#usize f pr.2 u1 (alloc.vec.Vec.new U8)

theorem evalProgram_finalSumcheckRoundsProg
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31) (H : Hash) :
    evalProgram H (finalSumcheckRoundsProg p claim rhs2 f relation query) =
      verifier.candidate.one_tx.final_sumcheck_rounds Asm.oracleDigest
        p claim rhs2 f relation query H := by
  unfold finalSumcheckRoundsProg verifier.candidate.one_tx.final_sumcheck_rounds
    transcript.Transcript.resume
  simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, Aeneas.Std.lift,
    bind_tc_eq, std_bind_assoc, bind_ok]
  congr 1; funext cb
  change (evalProgram H (scalarKProg p.state verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice cb)) >>= _) =
    (transcript.Transcript.scalar_k Asm.oracleDigest (liftTr p.state H)
      verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice cb) >>= _)
  rw [evalProgram_scalarKProg]
  cases hsk : evalProgram H (scalarKProg p.state verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice cb)) with
  | ret pr =>
    simp only [resMap_ok, liftTrPair, bind_tc_eq, bind_ok]
    congr 1; funext u1
    exact evalProgram_finalSumcheckRoundsLoop1Prog _ H 6 0#usize f pr.2 u1 (alloc.vec.Vec.new U8) (by simp)
  | vis e k' =>
    obtain ⟨err, herr⟩ := result_vis_eq_fail e k'; rw [herr]
    simp [resMap, bind_tc_eq, bind_fail]
  | div =>
    simp [resMap, bind_tc_eq, bind_div]

theorem queries_finalSumcheckRoundsProg_le
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31) (H : Hash) :
    queries H (finalSumcheckRoundsProg p claim rhs2 f relation query) ≤ 21 := by
  unfold finalSumcheckRoundsProg
  refine queries_progBindConstRes_le H _ _ fun cb _ => ?_
  refine queries_progBindRes_le_of H _ _ (B1 := 3) (B2 := 18) (by omega)
    (by rw [queries_scalarKProg]) (fun pr _ => ?_)
  refine queries_progBindConstRes_le H _ _ fun u1 _ => ?_
  exact queries_finalSumcheckRoundsLoop1Prog_le _ H 6 0#usize f pr.2 u1 _ (by simp)

theorem progAllQueries_finalSumcheckRoundsProg
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31) (H : Hash) :
    progAllQueries H isFinalSumcheckQuery (finalSumcheckRoundsProg p claim rhs2 f relation query) := by
  unfold finalSumcheckRoundsProg
  refine progAllQueries_progBindConstRes H _ _ _ fun cb _ => ?_
  have hrc : 33 ≤ verifier.candidate.one_tx.ROW_CLAIMS.val ∧
      verifier.candidate.one_tx.ROW_CLAIMS.val ≤ 39 := by
    unfold verifier.candidate.one_tx.ROW_CLAIMS; decide
  have hslen : (Array.to_slice cb).val.length = 64 := by
    simp [Array.to_slice, cb.property]
  refine progAllQueries_progBindRes H _ _ _
    (progAllQueries_scalarKProg p.state _ (Array.to_slice cb) H hrc hslen) fun pr _ => ?_
  refine progAllQueries_progBindConstRes H _ _ _ fun u1 _ => ?_
  exact progAllQueries_finalSumcheckRoundsLoop1Prog _ H 6 0#usize f pr.2 u1 _ (by simp)

theorem progCountQueries_finalSumcheckRoundsProg_D_le
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31) (H : Hash) :
    progCountQueries H isClassD (finalSumcheckRoundsProg p claim rhs2 f relation query) ≤ 7 := by
  unfold finalSumcheckRoundsProg
  refine progCountQueries_progBindConstRes_le H _ _ _ fun cb _ => ?_
  have hrc : 33 ≤ verifier.candidate.one_tx.ROW_CLAIMS.val ∧
      verifier.candidate.one_tx.ROW_CLAIMS.val ≤ 39 := by
    unfold verifier.candidate.one_tx.ROW_CLAIMS; decide
  have hslen : (Array.to_slice cb).val.length = 64 := by
    simp [Array.to_slice, cb.property]
  refine progCountQueries_progBindRes_le_of H isClassD _ _ (c1 := 1) (c2 := 6) (by omega)
    (by rw [progCountQueries_scalarKProg_D p.state _ (Array.to_slice cb) H hrc hslen])
    (fun pr _ => ?_)
  refine progCountQueries_progBindConstRes_le H _ _ _ fun u1 _ => ?_
  exact progCountQueries_finalSumcheckRoundsLoop1Prog_D_le _ H 6 0#usize f pr.2 u1 _ (by simp)

/-- Explicit oracle program for `one_tx.final_rounds_loop` (verifier side, rows `34..39`). -/
def finalRoundsLoopProg (cert : Slice U8) :
    Nat → Usize → TrData → aspis_core.field.wide_exact.WideExact →
    Array aspis_core.field.QM31 6#usize →
    Program Bytes State (Result (FinalRoundsOut × TrData))
  | 0, _, t, current, r => .done (ok (core.result.Result.Ok (current, r), t))
  | m + 1, s, t, current, r =>
    let lo := Std.Usize.wrapping_mul 64#usize s
    let hi := Std.Usize.wrapping_add lo 64#usize
    progBindConstRes (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) cert
      { start := lo, «end» := hi }) fun bytes =>
    progBindConstRes (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
      { «end» := 32#usize }) fun s0 =>
    progBindConstRes (aspis_core.field.wide_exact.WideExact.from_le_bytes s0) fun o1 =>
    match o1 with
    | none => .done (ok (core.result.Result.Err verifier.Error.Parse, t))
    | some v =>
      progBindConstRes (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes
        { start := 32#usize }) fun s1 =>
      progBindConstRes (aspis_core.field.wide_exact.WideExact.from_le_bytes s1) fun o2 =>
      match o2 with
      | none => .done (ok (core.result.Result.Err verifier.Error.Parse, t))
      | some v1 =>
        let row := Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)
        progBindRes (scalarKProg t row bytes) fun qt =>
        progBindConstRes (Array.update r s qt.1) fun r1 =>
        progBindConstRes (aspis_core.field.wide_exact.WideExact.sub current v) fun we =>
        progBindConstRes (aspis_core.field.wide_exact.WideExact.sub we v) fun we1 =>
        progBindConstRes (aspis_core.field.wide_exact.WideExact.sub we1 v1) fun c1 =>
        progBindConstRes (Array.index_usize r1 s) fun q1 =>
        progBindConstRes (aspis_core.field.wide_exact.WideExact.mul_qm31 v1 q1) fun we2 =>
        progBindConstRes (aspis_core.field.wide_exact.WideExact.add c1 we2) fun we3 =>
        progBindConstRes (aspis_core.field.wide_exact.WideExact.mul_qm31 we3 q1) fun we4 =>
        progBindConstRes (aspis_core.field.wide_exact.WideExact.add v we4) fun current1 =>
        finalRoundsLoopProg cert m (Std.Usize.wrapping_add s 1#usize) qt.2 current1 r1

theorem evalProgram_finalRoundsLoopProg (cert : Slice U8) (H : Hash) :
    ∀ (rem : Nat) (s : Usize) (t : TrData)
      (current : aspis_core.field.wide_exact.WideExact)
      (r : Array aspis_core.field.QM31 6#usize),
      s.val + rem = 6 →
      verifier.candidate.one_tx.final_rounds_loop Asm.oracleDigest
        { start := s, «end» := 6#usize } (liftTr t H) cert current r =
      resMap (fun p => liftTrPair FinalRoundsOut p H)
        (evalProgram H (finalRoundsLoopProg cert rem s t current r)) := by
  intro rem
  induction rem with
  | zero =>
    intro s t current r hs
    unfold finalRoundsLoopProg verifier.candidate.one_tx.final_rounds_loop
    rw [loop_step_4, final_rounds_loop_body_none Asm.oracleDigest cert s (by omega), bind_ok]
    simp only [evalProgram, resMap_ok, liftTrPair, liftTr]
  | succ m ih =>
    intro s t current r hs
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platformWord_holds s 6#usize (by simp; omega) (by simp)
    have hs'_eq : s' = Std.Usize.wrapping_add s 1#usize := by
      apply UScalar.eq_of_val_eq
      rw [pv_usize_wrapping_add_val platformWord_holds s 1#usize (by simp; omega)]; simp [hs'v]
    subst hs'_eq
    unfold finalRoundsLoopProg
    conv_lhs =>
      unfold verifier.candidate.one_tx.final_rounds_loop
      rw [loop_step_4, final_rounds_loop_body_some Asm.oracleDigest cert s _ hnext]
    simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, Aeneas.Std.lift,
      bind_tc_eq, std_bind_assoc, bind_ok]
    rw [resMap_bind_right]
    congr 1; funext bytes
    rw [resMap_bind_right]
    congr 1; funext s0
    rw [resMap_bind_right]
    congr 1; funext o1
    cases o1 with
    | none => simp [bind_ok, resMap_ok, liftTrPair, liftTr, evalProgram]
    | some v =>
      simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
      rw [resMap_bind_right]
      congr 1; funext s1
      rw [resMap_bind_right]
      congr 1; funext o2
      cases o2 with
      | none => simp [bind_ok, resMap_ok, liftTrPair, liftTr, evalProgram]
      | some v1 =>
        simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc, bind_ok]
        rw [resMap_bind_right, evalProgram_scalarKProg]
        cases hsk : evalProgram H (scalarKProg t _ bytes) with
        | ret qt =>
          simp only [resMap_ok, liftTrPair, bind_tc_eq, bind_ok]
          rw [resMap_bind_right]; congr 1; funext r1
          rw [resMap_bind_right]; congr 1; funext we
          rw [resMap_bind_right]; congr 1; funext we1
          rw [resMap_bind_right]; congr 1; funext c1
          rw [resMap_bind_right]; congr 1; funext q1
          rw [resMap_bind_right]; congr 1; funext we2
          rw [resMap_bind_right]; congr 1; funext we3
          rw [resMap_bind_right]; congr 1; funext we4
          rw [resMap_bind_right]; congr 1; funext current1
          exact ih (Std.Usize.wrapping_add s 1#usize) qt.2 current1 r1 (by omega)
        | vis e k' =>
          obtain ⟨err, herr⟩ := result_vis_eq_fail e k'; rw [herr]
          simp [resMap, bind_tc_eq, bind_fail]
        | div =>
          simp [resMap, bind_tc_eq, bind_div]

theorem queries_finalRoundsLoopProg_le (cert : Slice U8) (H : Hash) :
    ∀ (rem : Nat) (s : Usize) (t : TrData)
      (current : aspis_core.field.wide_exact.WideExact)
      (r : Array aspis_core.field.QM31 6#usize),
      s.val + rem = 6 →
      queries H (finalRoundsLoopProg cert rem s t current r) ≤ 3 * rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; simp [finalRoundsLoopProg, queries]
  | succ m ih =>
    intro s t current r hs
    unfold finalRoundsLoopProg
    have hs'v : (Std.Usize.wrapping_add s 1#usize).val = s.val + 1 := by
      rw [pv_usize_wrapping_add_val platformWord_holds s 1#usize (by simp; omega)]; simp
    refine queries_progBindConstRes_le H _ _ fun bytes _ => ?_
    refine queries_progBindConstRes_le H _ _ fun s0 _ => ?_
    refine queries_progBindConstRes_le H _ _ fun o1 _ => ?_
    cases o1 with
    | none => simp [queries]
    | some v =>
      refine queries_progBindConstRes_le H _ _ fun s1 _ => ?_
      refine queries_progBindConstRes_le H _ _ fun o2 _ => ?_
      cases o2 with
      | none => simp [queries]
      | some v1 =>
        refine queries_progBindRes_le_of H _ _ (B1 := 3) (B2 := 3 * m) (by omega)
          (by rw [queries_scalarKProg]) (fun qt _ => ?_)
        repeat (refine queries_progBindConstRes_le H _ _ fun _ _ => ?_)
        exact ih _ qt.2 _ _ (by omega)

theorem progAllQueries_finalRoundsLoopProg (cert : Slice U8) (H : Hash) :
    ∀ (rem : Nat) (s : Usize) (t : TrData)
      (current : aspis_core.field.wide_exact.WideExact)
      (r : Array aspis_core.field.QM31 6#usize),
      s.val + rem = 6 →
      progAllQueries H isFinalSumcheckQuery (finalRoundsLoopProg cert rem s t current r) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; trivial
  | succ m ih =>
    intro s t current r hs
    unfold finalRoundsLoopProg
    have hs'v : (Std.Usize.wrapping_add s 1#usize).val = s.val + 1 := by
      rw [pv_usize_wrapping_add_val platformWord_holds s 1#usize (by simp; omega)]; simp
    refine progAllQueries_progBindConstRes H _ _ _ fun bytes hbytes => ?_
    obtain ⟨hlo, hhi⟩ := usize_mul_64_vals s (by omega)
    have hblen : bytes.val.length = 64 := by
      have := slice_index_range_len cert bytes _ _ hbytes; omega
    refine progAllQueries_progBindConstRes H _ _ _ fun s0 _ => ?_
    refine progAllQueries_progBindConstRes H _ _ _ fun o1 _ => ?_
    cases o1 with
    | none => trivial
    | some v =>
      refine progAllQueries_progBindConstRes H _ _ _ fun s1 _ => ?_
      refine progAllQueries_progBindConstRes H _ _ _ fun o2 _ => ?_
      cases o2 with
      | none => trivial
      | some v1 =>
        refine progAllQueries_progBindRes H _ _ _
          (progAllQueries_scalarKProg t _ bytes H (row_round_add_range s (by omega)) hblen)
          fun qt _ => ?_
        repeat (refine progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_)
        exact ih _ qt.2 _ _ (by omega)

/-- Pure tail of `final_sumcheck_checks` after `final_rounds` returns `Ok (current, r1)` (0 queries). -/
def finalSumcheckChecksTail
    (p : verifier.Prepared) (final_message : Slice U8)
    (lambda : aspis_core.field.QM31) (geometry : verifier.QueryGeometry)
    (hook : verifier.candidate.one_tx.Hook)
    (r : FinalRoundsOut) : Result (core.result.Result Unit verifier.Error) := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (current, r1) := val
    verifier.candidate.one_tx.Hook.note hook (verifier.Phase.QueryPart 5#usize 1#u8)
    let (eq, digits) ← verifier.candidate.one_tx.equality_tables r1
    verifier.candidate.one_tx.Hook.note hook (verifier.Phase.QueryPart 5#usize 2#u8)
    let r2 ← verifier.candidate.one_tx.final_message_at final_message eq
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      verifier.candidate.one_tx.Hook.note hook (verifier.Phase.QueryPart 5#usize 3#u8)
      let r3 ← weights.Weights.new p.variant p.semantic_alpha p.z
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.wide_exact.WideExact))
            p.alpha { «end» := 2#usize }
        let r4 ← weights.Weights.mle_at val2 s1 p.kappa eq digits
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          verifier.candidate.one_tx.Hook.note hook (verifier.Phase.QueryPart 5#usize 4#u8)
          let r5 ← verifier.candidate.one_tx.query_weight_mle p geometry r1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            verifier.candidate.one_tx.Hook.note hook (verifier.Phase.QueryPart 5#usize 5#u8)
            let q ← aspis_core.field.QM31.mul val4 lambda
            let we2 ← aspis_core.field.wide_exact.WideExact.from_qm31 q
            let combined ← aspis_core.field.wide_exact.WideExact.add val3 we2
            let we3 ← aspis_core.field.wide_exact.WideExact.mul val1 combined
            let b ←
              core.cmp.PartialEq.ne.trait_default
                aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
                we3 current
            if b then ok (core.result.Result.Err verifier.Error.Relation)
            else ok (core.result.Result.Ok ())
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame verifier.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame verifier.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame verifier.Error) residual

/-- Explicit oracle program for `one_tx.final_sumcheck_checks` (verifier side, row 33 + rows 34..39). -/
def finalSumcheckChecksProg
    (p : verifier.Prepared) (final_message : Slice U8)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (geometry : verifier.QueryGeometry) (certificate : Slice U8)
    (hook : verifier.candidate.one_tx.Hook) :
    Program Bytes State (Result (core.result.Result Unit verifier.Error)) :=
  progBindConstRes (verifier.candidate.one_tx.claims_bytes claim rhs2) fun a =>
  progBindRes (scalarKProg p.state verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice a)) fun pr =>
  progBindConstRes (aspis_core.field.wide_exact.WideExact.mul_qm31 rhs2 pr.1) fun we =>
  progBindConstRes (aspis_core.field.wide_exact.WideExact.add claim we) fun we1 =>
  progBindRes (finalRoundsLoopProg certificate 6 0#usize pr.2 we1
    (Array.repeat 6#usize aspis_core.field.QM31.ZERO)) fun fr =>
  .done (finalSumcheckChecksTail p final_message pr.1 geometry hook fr.1)

theorem evalProgram_finalSumcheckChecksProg
    (p : verifier.Prepared) (final_message : Slice U8)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (geometry : verifier.QueryGeometry) (certificate : Slice U8)
    (hook : verifier.candidate.one_tx.Hook) (H : Hash) :
    evalProgram H (finalSumcheckChecksProg p final_message claim rhs2 geometry certificate hook) =
      verifier.candidate.one_tx.final_sumcheck_checks Asm.oracleDigest
        p final_message claim rhs2 geometry certificate H hook := by
  unfold finalSumcheckChecksProg verifier.candidate.one_tx.final_sumcheck_checks
    verifier.candidate.one_tx.final_rounds transcript.Transcript.resume
  simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, Aeneas.Std.lift,
    bind_tc_eq, std_bind_assoc, bind_ok]
  congr 1; funext a
  change (evalProgram H (scalarKProg p.state verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice a)) >>= _) =
    (transcript.Transcript.scalar_k Asm.oracleDigest (liftTr p.state H)
      verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice a) >>= _)
  rw [evalProgram_scalarKProg]
  cases hsk : evalProgram H (scalarKProg p.state verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice a)) with
  | ret pr =>
    simp only [resMap_ok, liftTrPair, bind_tc_eq, bind_ok]
    congr 1; funext we
    congr 1; funext we1
    rw [evalProgram_finalRoundsLoopProg certificate H 6 0#usize pr.2 we1 _ (by simp)]
    cases hfr : evalProgram H (finalRoundsLoopProg certificate 6 0#usize pr.2 we1 _) with
    | ret fr =>
      simp only [resMap_ok, liftTrPair, bind_tc_eq, bind_ok, evalProgram]
      unfold finalSumcheckChecksTail
      rfl
    | vis e k' =>
      obtain ⟨err, herr⟩ := result_vis_eq_fail e k'; rw [herr]
      simp [resMap, bind_tc_eq, bind_fail]
    | div =>
      simp [resMap, bind_tc_eq, bind_div]
  | vis e k' =>
    obtain ⟨err, herr⟩ := result_vis_eq_fail e k'; rw [herr]
    simp [resMap, bind_tc_eq, bind_fail]
  | div =>
    simp [resMap, bind_tc_eq, bind_div]

theorem queries_finalSumcheckChecksProg_le
    (p : verifier.Prepared) (final_message : Slice U8)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (geometry : verifier.QueryGeometry) (certificate : Slice U8)
    (hook : verifier.candidate.one_tx.Hook) (H : Hash) :
    queries H (finalSumcheckChecksProg p final_message claim rhs2 geometry certificate hook) ≤ 21 := by
  unfold finalSumcheckChecksProg
  refine queries_progBindConstRes_le H _ _ fun a _ => ?_
  refine queries_progBindRes_le_of H _ _ (B1 := 3) (B2 := 18) (by omega)
    (by rw [queries_scalarKProg]) (fun pr _ => ?_)
  refine queries_progBindConstRes_le H _ _ fun we _ => ?_
  refine queries_progBindConstRes_le H _ _ fun we1 _ => ?_
  refine queries_progBindRes_le_of H _ _ (B1 := 18) (B2 := 0) (by omega)
    (queries_finalRoundsLoopProg_le certificate H 6 0#usize pr.2 we1 _ (by simp))
    (fun _ _ => by simp [queries])

theorem progAllQueries_finalSumcheckChecksProg
    (p : verifier.Prepared) (final_message : Slice U8)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (geometry : verifier.QueryGeometry) (certificate : Slice U8)
    (hook : verifier.candidate.one_tx.Hook) (H : Hash) :
    progAllQueries H isFinalSumcheckQuery
      (finalSumcheckChecksProg p final_message claim rhs2 geometry certificate hook) := by
  unfold finalSumcheckChecksProg
  refine progAllQueries_progBindConstRes H _ _ _ fun a _ => ?_
  have hrc : 33 ≤ verifier.candidate.one_tx.ROW_CLAIMS.val ∧
      verifier.candidate.one_tx.ROW_CLAIMS.val ≤ 39 := by
    unfold verifier.candidate.one_tx.ROW_CLAIMS; decide
  have hslen : (Array.to_slice a).val.length = 64 := by
    simp [Array.to_slice, a.property]
  refine progAllQueries_progBindRes H _ _ _
    (progAllQueries_scalarKProg p.state _ (Array.to_slice a) H hrc hslen) fun pr _ => ?_
  refine progAllQueries_progBindConstRes H _ _ _ fun we _ => ?_
  refine progAllQueries_progBindConstRes H _ _ _ fun we1 _ => ?_
  refine progAllQueries_progBindRes H _ _ _
    (progAllQueries_finalRoundsLoopProg certificate H 6 0#usize pr.2 we1 _ (by simp))
    (fun _ _ => trivial)

/-! ### Key Lockstep Theorem: `finalRoundsLoopProg` Replays `finalSumcheckRoundsLoop1Prog` Exactly -/

/-- **Certificate write-back & lockstep coincidence** for the 6 final-sumcheck rounds (rows `34..39`):
whenever `finalSumcheckRoundsLoop1Prog` succeeds with `cert_out` and `cert_slice.val = cert_out.val`,
`finalRoundsLoopProg` reads the exact same 64-byte slice `certificate[64*b .. 64*(b+1)]` at every
round `b`, decodes `(some s0_b, some c2_b)` via `wideExact_from_le_bytes_of_to_le_bytes` (never
returning `none`), and emits the **exact same** 18-entry `progReadPairs` (same bytes, same order,
same answers). -/
theorem final_rounds_loop_coincidence
    (H : Hash) (i : U32) (cert_slice : Slice U8) :
    ∀ (rem : Nat) (s : Usize)
      (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (t : TrData)
      (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
      (out cert_out : alloc.vec.Vec U8)
      (current : aspis_core.field.wide_exact.WideExact)
      (r_arr : Array aspis_core.field.QM31 6#usize),
      s.val + rem = 6 →
      f.val.length ≤ 64 →
      out.val.length = 64 * s.val →
      evalProgram H (finalSumcheckRoundsLoop1Prog i rem s f t u out) = ok cert_out →
      cert_slice.val = cert_out.val →
      progReadPairs H (finalRoundsLoopProg cert_slice rem s t current r_arr) =
      progReadPairs H (finalSumcheckRoundsLoop1Prog i rem s f t u out) := by
  intro rem
  induction rem with
  | zero =>
    intro s f t u out cert_out current r_arr _ _ _ _ _
    rfl
  | succ m ih =>
    intro s f t u out cert_out current r_arr hs hflen hout_len hev hcert_eq
    unfold finalSumcheckRoundsLoop1Prog at hev ⊢
    -- Step-by-step peel pack's round `s`
    have hev0 := hev
    simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hev0
    obtain ⟨n, hn, hev1⟩ := res_bind_eq_ok hev0
    obtain ⟨st, hst, hev2⟩ := res_bind_eq_ok hev1
    obtain ⟨we, hwe, hev3⟩ := res_bind_eq_ok hev2
    obtain ⟨we1, hwe1, hev4⟩ := res_bind_eq_ok hev3
    obtain ⟨we2, hwe2, hev5⟩ := res_bind_eq_ok hev4
    obtain ⟨c2, hc2, hev6⟩ := res_bind_eq_ok hev5
    obtain ⟨a, ha, hev7⟩ := res_bind_eq_ok hev6
    obtain ⟨out1, hout1, hev8⟩ := res_bind_eq_ok hev7
    obtain ⟨a1, ha1, hev9⟩ := res_bind_eq_ok hev8
    obtain ⟨out2, hout2, hev10⟩ := res_bind_eq_ok hev9
    obtain ⟨s5, hs5, hev11⟩ := res_bind_eq_ok hev10
    obtain ⟨rt, hrt, hev12⟩ := res_bind_eq_ok hev11
    obtain ⟨nf1, hnf1, hev13⟩ := res_bind_eq_ok hev12
    obtain ⟨nu1, hnu1, hev14⟩ := res_bind_eq_ok hev13
    -- Arithmetic facts for `n`, `lo`, `hi`, `s'`
    have hn_val : n.val = f.val.length / 2 := by
      change UScalar.div (alloc.vec.Vec.len f) 2#usize = ok n at hn
      unfold UScalar.div at hn
      split at hn
      · have hneq := res_ok_inj hn; subst hneq
        have h2v : (2#usize : Usize).val = 2 := by decide
        have hfv : (alloc.vec.Vec.len f).val = f.val.length := by simp [alloc.vec.Vec.len]
        have hdiv : ∀ (x y : Usize), (⟨x.bv.udiv y.bv⟩ : Usize).val = x.val / y.val :=
          fun x y => BitVec.toNat_udiv
        rw [hdiv, hfv, h2v]
      · have hne := congrArg Result.match hn; simp [Result.match.fail, Result.match.ok] at hne
    have hs'v : (Std.Usize.wrapping_add s 1#usize).val = s.val + 1 := by
      rw [pv_usize_wrapping_add_val platformWord_holds s 1#usize (by simp; omega)]; simp
    obtain ⟨hlo_val, hhi_val⟩ := usize_mul_64_vals s (by omega)
    -- Canonicality of `st.1` and `c2`
    have hst1_canon : WideExactCanonical st.1 := by
      rcases st with ⟨s0', s1', s2'⟩
      exact final_sumcheck_rounds_loop1_loop0_canonical f u n (by omega) n.val 0#usize
        aspis_core.field.wide_exact.WideExact.ZERO
        aspis_core.field.wide_exact.WideExact.ZERO
        aspis_core.field.wide_exact.WideExact.ZERO
        s0' s1' s2' (by simp) wideExact_zero_canonical hst
    have hc2_canon : WideExactCanonical c2 := wideExact_mul_m31_canonical we2 i hc2
    -- Byte layout of `out2` and `s5`
    have hout1_val : out1.val = out.val ++ a.val := by
      simpa [Array.to_slice] using vec_extend_from_slice_val out (Array.to_slice a) out1 hout1
    have hout2_val : out2.val = out.val ++ a.val ++ a1.val := by
      simpa [Array.to_slice, hout1_val] using vec_extend_from_slice_val out1 (Array.to_slice a1) out2 hout2
    have ha_len : a.val.length = 32 := a.property
    have ha1_len : a1.val.length = 32 := a1.property
    have hout2_len : out2.val.length = 64 * (s.val + 1) := by
      rw [hout2_val, List.length_append, List.length_append, hout_len, ha_len, ha1_len]; omega
    have hs5_val : s5.val = a.val ++ a1.val := by
      obtain ⟨_, _, hval⟩ := vec_index_range_val out2 s5 _ _ hs5
      rw [hval, hlo_val, hhi_val, List.slice, hout2_val, List.append_assoc,
        show 64 * s.val = out.val.length by omega, List.drop_left,
        show out.val.length + 64 - out.val.length = (a.val ++ a1.val).length by
          rw [List.length_append, ha_len, ha1_len]; omega,
        List.take_length]
    -- Prefix preservation into `cert_out` and `cert_slice`
    obtain ⟨hcert_ge, hcert_take⟩ :=
      finalSumcheckRoundsLoop1Prog_prefix i H m _ nf1 rt.2 nu1 out2 cert_out hev14
    -- Now evaluate `cert_slice[lo..hi]` on verifier's side
    have hlo_hi_bounds : (Std.Usize.wrapping_mul 64#usize s).val ≤
        (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 64#usize s) 64#usize).val ∧
        (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 64#usize s) 64#usize).val ≤ cert_slice.val.length := by
      rw [hcert_eq]; omega
    obtain ⟨bytes, hbytes_ok, hbytes_val⟩ :=
      slice_index_range_ok_of_bounds cert_slice
        (Std.Usize.wrapping_mul 64#usize s)
        (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 64#usize s) 64#usize)
        hlo_hi_bounds.1 hlo_hi_bounds.2
    have hbytes_eq_s5 : bytes = s5 := by
      rw [Slice.eq_iff]
      rw [hbytes_val, hcert_eq, hlo_val, hhi_val, hs5_val]
      simp only [List.slice]
      rw [← List.drop_take,
        show 64 * s.val + 64 = out2.val.length by omega,
        hcert_take, hout2_val, List.append_assoc,
        show 64 * s.val = out.val.length by omega, List.drop_left]
    subst hbytes_eq_s5
    -- `bytes[..32]` decodes to `some st.1`, `bytes[32..]` decodes to `some c2`
    have h32v : (32#usize : Usize).val = 32 := by decide
    have hbytes_len : bytes.val.length = 64 := by
      rw [hs5_val, List.length_append, ha_len, ha1_len]
    have htake_eq : ∀ (l1 l2 : List U8) (k : Nat), l1.length = k → (l1 ++ l2).take k = l1 :=
      fun l1 l2 k h => by subst h; exact List.take_left
    have hdrop_eq : ∀ (l1 l2 : List U8) (k : Nat), l1.length = k → (l1 ++ l2).drop k = l2 :=
      fun l1 l2 k h => by subst h; exact List.drop_left
    have hs0_ok :
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          bytes { «end» := 32#usize } = ok (Array.to_slice a) := by
      have hcond : (32#usize : Usize).val ≤ bytes.length := by
        simp [Slice.length, hbytes_len, h32v]
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
        hcond, ↓reduceIte]
      congr 1; rw [Slice.eq_iff]
      have hl : (Slice.from (List.slice 0 (32#usize : Usize).val bytes.val)
          (core.slice.index.SliceIndexRangeToUsizeSlice.get._proof_2 { «end» := 32#usize } bytes)).val =
          bytes.val.take 32 := by simp [List.slice, h32v]
      have hr : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
      rw [hl, hr, hs5_val]
      exact htake_eq a.val a1.val 32 ha_len
    have hs1_ok :
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
          bytes { start := 32#usize } = ok (Array.to_slice a1) := by
      have hcond : (32#usize : Usize).val ≤ bytes.length := by
        simp [Slice.length, hbytes_len, h32v]
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        hcond, ↓reduceIte]
      congr 1; rw [Slice.eq_iff]
      have hl : (bytes.drop 32#usize).val = bytes.val.drop 32 := by simp [Slice.drop, h32v]
      have hr : (Array.to_slice a1).val = a1.val := by simp [Array.to_slice]
      rw [hl, hr, hs5_val]
      exact hdrop_eq a.val a1.val 32 ha_len
    have ho1 : aspis_core.field.wide_exact.WideExact.from_le_bytes (Array.to_slice a) = ok (some st.1) :=
      wideExact_from_le_bytes_of_to_le_bytes hst1_canon ha (by simp [Array.to_slice])
    have ho2 : aspis_core.field.wide_exact.WideExact.from_le_bytes (Array.to_slice a1) = ok (some c2) :=
      wideExact_from_le_bytes_of_to_le_bytes hc2_canon ha1 (by simp [Array.to_slice])
    -- Totality of verifier's pure post-challenge updates in round `s`
    obtain ⟨r1, hr1⟩ := array_update_ok_of_lt r_arr s rt.1 (by simp; omega)
    obtain ⟨vw, hvw⟩ := wideExact_sub_total current st.1
    obtain ⟨vw1, hvw1⟩ := wideExact_sub_total vw st.1
    obtain ⟨vc1, hvc1⟩ := wideExact_sub_total vw1 c2
    obtain ⟨vq1, hvq1⟩ := array_index_usize_ok_of_lt r1 s (by simp; omega)
    obtain ⟨vw2, hvw2⟩ := wideExact_mul_qm31_total c2 vq1
    obtain ⟨vw3, hvw3⟩ := wideExact_add_total vc1 vw2
    obtain ⟨vw4, hvw4⟩ := wideExact_mul_qm31_total vw3 vq1
    obtain ⟨current1, hcur1⟩ := wideExact_add_total st.1 vw4
    -- Bound on `nf1.val.length` for recursive call
    have hnf1_len : nf1.val.length ≤ 64 := by
      have := final_sumcheck_rounds_loop1_loop1_len f n rt.1 (by omega) n.val
        (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n) nf1 0#usize
        (by simp) (by simp [alloc.vec.Vec.with_capacity]) hnf1
      omega
    -- Rewrite both sides' `progReadPairs` and close with IH!
    unfold finalRoundsLoopProg
    rw [progReadPairs_progBindConstRes_ok H _ _ hbytes_ok,
        progReadPairs_progBindConstRes_ok H _ _ hs0_ok,
        progReadPairs_progBindConstRes_ok H _ _ ho1,
        progReadPairs_progBindConstRes_ok H _ _ hs1_ok,
        progReadPairs_progBindConstRes_ok H _ _ ho2,
        progReadPairs_progBindRes_ok H _ _ hrt,
        progReadPairs_progBindConstRes_ok H _ _ hr1,
        progReadPairs_progBindConstRes_ok H _ _ hvw,
        progReadPairs_progBindConstRes_ok H _ _ hvw1,
        progReadPairs_progBindConstRes_ok H _ _ hvc1,
        progReadPairs_progBindConstRes_ok H _ _ hvq1,
        progReadPairs_progBindConstRes_ok H _ _ hvw2,
        progReadPairs_progBindConstRes_ok H _ _ hvw3,
        progReadPairs_progBindConstRes_ok H _ _ hvw4,
        progReadPairs_progBindConstRes_ok H _ _ hcur1]
    rw [progReadPairs_progBindConstRes_ok H _ _ hn,
        progReadPairs_progBindConstRes_ok H _ _ hst,
        progReadPairs_progBindConstRes_ok H _ _ hwe,
        progReadPairs_progBindConstRes_ok H _ _ hwe1,
        progReadPairs_progBindConstRes_ok H _ _ hwe2,
        progReadPairs_progBindConstRes_ok H _ _ hc2,
        progReadPairs_progBindConstRes_ok H _ _ ha,
        progReadPairs_progBindConstRes_ok H _ _ hout1,
        progReadPairs_progBindConstRes_ok H _ _ ha1,
        progReadPairs_progBindConstRes_ok H _ _ hout2,
        progReadPairs_progBindConstRes_ok H _ _ hs5,
        progReadPairs_progBindRes_ok H _ _ hrt,
        progReadPairs_progBindConstRes_ok H _ _ hnf1,
        progReadPairs_progBindConstRes_ok H _ _ hnu1]
    congr 1
    exact ih (Std.Usize.wrapping_add s 1#usize) nf1 rt.2 nu1 out2 cert_out current1 r1
      (by omega) hnf1_len (by rw [hs'v]; exact hout2_len) hev14 hcert_eq

/-- **Full final-sumcheck coincidence (all 21 queries: row 33 + rows 34..39)**:
whenever `finalSumcheckRoundsProg` succeeds with `cert_out` (on `f.val.length ≤ 64`) and
`cert_slice.val = cert_out.val`, `finalSumcheckChecksProg` makes the **exact same** 21-query
`progReadPairs` (same bytes, same order, same answers). -/
theorem final_sumcheck_checks_coincidence
    (H : Hash) (p : verifier.Prepared) (final_message : Slice U8)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31)
    (geometry : verifier.QueryGeometry) (cert_slice : Slice U8)
    (hook : verifier.candidate.one_tx.Hook) (cert_out : alloc.vec.Vec U8)
    (hflen : f.val.length ≤ 64)
    (hev : evalProgram H (finalSumcheckRoundsProg p claim rhs2 f relation query) = ok cert_out)
    (hcert_eq : cert_slice.val = cert_out.val) :
    progReadPairs H (finalSumcheckChecksProg p final_message claim rhs2 geometry cert_slice hook) =
    progReadPairs H (finalSumcheckRoundsProg p claim rhs2 f relation query) := by
  unfold finalSumcheckRoundsProg at hev ⊢
  have hev0 := hev
  simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hev0
  obtain ⟨cb, hcb, hev1⟩ := res_bind_eq_ok hev0
  obtain ⟨pr, hpr, hev2⟩ := res_bind_eq_ok hev1
  obtain ⟨u1, hu1, hev3⟩ := res_bind_eq_ok hev2
  obtain ⟨we, hwe⟩ := wideExact_mul_qm31_total rhs2 pr.1
  obtain ⟨we1, hwe1⟩ := wideExact_add_total claim we
  unfold finalSumcheckChecksProg
  rw [progReadPairs_progBindConstRes_ok H _ _ hcb,
      progReadPairs_progBindRes_ok H _ _ hpr,
      progReadPairs_progBindConstRes_ok H _ _ hwe,
      progReadPairs_progBindConstRes_ok H _ _ hwe1]
  rw [progReadPairs_progBindConstRes_ok H _ _ hcb,
      progReadPairs_progBindRes_ok H _ _ hpr,
      progReadPairs_progBindConstRes_ok H _ _ hu1]
  -- `progBindRes (finalRoundsLoopProg ...) (.done ...)` has the exact same `progReadPairs` as `finalRoundsLoopProg ...`
  have htail_pairs :
      progReadPairs H (progBindRes
        (finalRoundsLoopProg cert_slice 6 0#usize pr.2 we1 (Array.repeat 6#usize aspis_core.field.QM31.ZERO))
        (fun fr => .done (finalSumcheckChecksTail p final_message pr.1 geometry hook fr.1))) =
      progReadPairs H (finalRoundsLoopProg cert_slice 6 0#usize pr.2 we1
        (Array.repeat 6#usize aspis_core.field.QM31.ZERO)) := by
    unfold progBindRes
    rw [progReadPairs_progBind]
    cases evalProgram H (finalRoundsLoopProg cert_slice 6 0#usize pr.2 we1 _) with
    | ret fr => simp [Result.match.ok, progReadPairs]
    | vis e k' =>
      obtain ⟨err, herr⟩ := result_vis_eq_fail e k'; rw [herr]
      simp [Result.match.fail, progReadPairs]
    | div => simp [Result.match.div, progReadPairs]
  rw [htail_pairs]
  congr 1
  exact final_rounds_loop_coincidence H (Std.U32.wrapping_shl 1#u32 30#u32) cert_slice 6 0#usize f pr.2 u1
    (alloc.vec.Vec.new U8) cert_out we1 (Array.repeat 6#usize aspis_core.field.QM31.ZERO)
    (by simp) hflen (by simp [alloc.vec.Vec.new]) hev3 hcert_eq

/-! ## 6. Concrete Top-Level Programs: `mergedMerkleProg`, `packProg`, `verifyProg`, `postRetryProg` -/

/-- Canonical oracle program for `one_tx.merged_merkle` (`≤ 1,254` queries, all `isMerkleQuery`). -/
def mergedMerkleProg (proof : Slice U8) (p : verifier.Prepared)
    (folded_root : Array U8 32#usize) :
    Program Bytes State (Result (core.result.Result Unit verifier.Error)) :=
  Classical.choose ((obiRes_iff_obi _ 1254 _).1 (merged_merkle_obi platformWord_holds proof p folded_root))

theorem evalProgram_mergedMerkleProg (proof : Slice U8) (p : verifier.Prepared)
    (folded_root : Array U8 32#usize) (H : Hash) :
    evalProgram H (mergedMerkleProg proof p folded_root) =
      verifier.candidate.one_tx.merged_merkle Asm.oracleDigest proof p folded_root H :=
  (Classical.choose_spec ((obiRes_iff_obi _ 1254 _).1
    (merged_merkle_obi platformWord_holds proof p folded_root))).1 H

theorem queries_mergedMerkleProg_le (proof : Slice U8) (p : verifier.Prepared)
    (folded_root : Array U8 32#usize) (H : Hash) :
    queries H (mergedMerkleProg proof p folded_root) ≤ 1254 :=
  (Classical.choose_spec ((obiRes_iff_obi _ 1254 _).1
    (merged_merkle_obi platformWord_holds proof p folded_root))).2.1 H

theorem progAllQueries_mergedMerkleProg (proof : Slice U8) (p : verifier.Prepared)
    (folded_root : Array U8 32#usize) (H : Hash) :
    progAllQueries H isMerkleQuery (mergedMerkleProg proof p folded_root) :=
  (Classical.choose_spec ((obiRes_iff_obi _ 1254 _).1
    (merged_merkle_obi platformWord_holds proof p folded_root))).2.2 H

/-- Pure post-`prepare_packed` body of `one_tx.final_sumcheck_vectors` (0 oracle queries). -/
def finalSumcheckVectorsPost (proof : Slice U8)
    (r2 : core.result.Result verifier.Prepared verifier.Error)
    (g1 : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    Result (core.result.Result (verifier.Prepared ×
      aspis_core.field.wide_exact.WideExact ×
      aspis_core.field.wide_exact.WideExact ×
      (alloc.vec.Vec aspis_core.field.wide_exact.WideExact) ×
      (alloc.vec.Vec aspis_core.field.wide_exact.WideExact) ×
      (alloc.vec.Vec aspis_core.field.QM31)) verifier.Error) := do
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← verifier.QueryGeometry.for_range val.queries 0#usize compact.QUERIES
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← compact.OFF_OPENINGS
      let i1 ← compact.OFF_NODES
      let openings ←
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
          { start := i, «end» := i1 }
      let r4 ←
        verifier.candidate.one_tx.fold_sums openings val.queries
          val.rho val.alpha g1 val1 verifier.candidate.one_tx.Hook.NONE
      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf4 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r5 ← verifier.candidate.one_tx.relation_view proof
        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf5 with
        | core.ops.control_flow.ControlFlow.Continue v =>
          let we ← Array.index_usize val.alpha 0#usize
          let r6 ← verifier.finish_relation_round v.round0 we val.claim 0#usize
          let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf6 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let we1 ← Array.index_usize val.alpha 1#usize
            let r7 ← verifier.finish_relation_round v.round1 we1 val3 1#usize
            let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf7 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let r8 ← weights.Weights.new val.variant val.semantic_alpha val.z
              let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf8 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let kp ← weights.powers 7#usize val.kappa
                let f := alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact 64#usize
                let f1 ← verifier.candidate.one_tx.final_sumcheck_vectors_loop0 v.final_message f 0#usize
                let relation := alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact 64#usize
                let relation1 ← verifier.candidate.one_tx.final_sumcheck_vectors_loop1 val.alpha val5 kp relation 0#usize
                let r9 ← verifier.Accumulator.new transport.Variant.S2
                let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf9 with
                | core.ops.control_flow.ControlFlow.Continue val6 =>
                  let s := alloc.vec.Vec.deref val6.weights
                  let r10 ← verifier.BatchedWeights.new s
                  let cf10 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf10 with
                  | core.ops.control_flow.ControlFlow.Continue val7 =>
                    let (a, val8) ← verifier.candidate.one_tx.accumulate_weights val val6 val1 val7
                    let (s1, deref_mut_back) ← Aeneas.Std.lift (alloc.vec.Vec.deref_mut a.weights)
                    let s2 ← verifier.BatchedWeights.finish val8 s1
                    let v1 := deref_mut_back s2
                    ok (core.result.Result.Ok (val, val4, val2.rhs2, f1, relation1, v1))
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      _ (core.convert.FromSame verifier.Error) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    _ (core.convert.FromSame verifier.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  _ (core.convert.FromSame verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                _ (core.convert.FromSame verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              _ (core.convert.FromSame verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            _ (core.convert.FromSame verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          _ (core.convert.FromSame verifier.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        _ (core.convert.FromSame verifier.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      _ (core.convert.FromSame verifier.Error) residual

/-- Explicit oracle program for `one_tx.pack` (`≤ 136` queries: `≤ 115` prepare + `≤ 21` final sumcheck). -/
def packProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    Program Bytes State (Result (core.result.Result (alloc.vec.Vec U8) verifier.Error)) :=
  progBindConstRes (verifier.candidate.parse_shape proof) fun r =>
  progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r) fun cf =>
  match cf with
  | core.ops.control_flow.ControlFlow.Break residual =>
    .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual)
  | core.ops.control_flow.ControlFlow.Continue _ =>
    progBindConstRes (verifier.candidate.canonical_scan proof) fun r1 =>
    progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r1) fun cf1 =>
    match cf1 with
    | core.ops.control_flow.ControlFlow.Break residual =>
      .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual)
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let g := Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO
      progBindRes (preparePackedProg pub proof verifier.candidate.one_tx.Hook.NONE g) fun pr2 =>
      progBindConstRes (finalSumcheckVectorsPost proof pr2.1 pr2.2) fun rvec =>
      progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch rvec) fun cfvec =>
      match cfvec with
      | core.ops.control_flow.ControlFlow.Break residual =>
        .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual)
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (p, claim, rhs2, f, relation, query) := val
        progBindRes (finalSumcheckRoundsProg p claim rhs2 f
          (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query)) fun cert =>
        .done (verifier.candidate.one_tx.pack_nodes proof p.queries (alloc.vec.Vec.deref cert))

theorem evalProgram_packProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    evalProgram H (packProg pub proof) =
      verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H := by
  have hfsv : verifier.candidate.one_tx.final_sumcheck_vectors Asm.oracleDigest pub proof H =
      (do
        let r ← verifier.candidate.parse_shape proof
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            _ (core.convert.FromSame verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r1 ← verifier.candidate.canonical_scan proof
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              _ (core.convert.FromSame verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let g := Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO
            let (r2, g1) ← verifier.candidate.one_tx.prepare_packed Asm.oracleDigest pub proof H
              verifier.candidate.one_tx.Hook.NONE g
            finalSumcheckVectorsPost proof r2 g1) := by
    unfold verifier.candidate.one_tx.final_sumcheck_vectors finalSumcheckVectorsPost
    congr 1; funext r; congr 1; funext cf; cases cf with
    | Break _ => rfl
    | Continue _ =>
      dsimp only
      congr 1; funext r1; congr 1; funext cf1; cases cf1 with
      | Break _ => rfl
      | Continue _ =>
        dsimp only
        congr 1
  unfold packProg verifier.candidate.one_tx.pack
  rw [hfsv]
  simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
  congr 1; funext r
  congr 1; funext cf
  cases cf with
  | Break residual =>
    cases residual with
    | Ok inv => cases inv
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.result.Result.Insts.CoreOpsTry.branch, evalProgram, bind_tc_eq, bind_ok]
  | Continue _ =>
    dsimp only
    simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
    congr 1; funext r1
    congr 1; funext cf1
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok inv => cases inv
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.result.Result.Insts.CoreOpsTry.branch, evalProgram, bind_tc_eq, bind_ok]
    | Continue _ =>
      dsimp only
      simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
      rw [evalProgram_preparePackedProg]
      congr 1; funext pr2
      rcases pr2 with ⟨r2, g1⟩
      dsimp only
      congr 1; funext rvec
      congr 1; funext cfvec
      cases cfvec with
      | Break _ => rfl
      | Continue val =>
        rcases val with ⟨p, claim, rhs2, f, relation, query⟩
        dsimp only
        simp only [evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
        rw [evalProgram_finalSumcheckRoundsProg]
        rfl

theorem queries_packProg_le
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    queries H (packProg pub proof) ≤ 136 := by
  unfold packProg
  refine queries_progBindConstRes_le H _ _ fun r _ => ?_
  refine queries_progBindConstRes_le H _ _ fun cf _ => ?_
  cases cf with
  | Break _ => simp [queries]
  | Continue _ =>
    refine queries_progBindConstRes_le H _ _ fun r1 _ => ?_
    refine queries_progBindConstRes_le H _ _ fun cf1 _ => ?_
    cases cf1 with
    | Break _ => simp [queries]
    | Continue _ =>
      refine queries_progBindRes_le_of H _ _ (B1 := 115) (B2 := 21) (by omega)
        (queries_preparePackedProg_le pub proof _ _ H) (fun pr2 _ => ?_)
      refine queries_progBindConstRes_le H _ _ fun rvec _ => ?_
      refine queries_progBindConstRes_le H _ _ fun cfvec _ => ?_
      cases cfvec with
      | Break _ => simp [queries]
      | Continue val =>
        rcases val with ⟨p, claim, rhs2, f, relation, query⟩
        refine queries_progBindRes_le_of H _ _ (B1 := 21) (B2 := 0) (by omega)
          (queries_finalSumcheckRoundsProg_le p claim rhs2 f _ _ H)
          (fun _ _ => by simp [queries])

theorem progAllQueries_packProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    progAllQueries H (PackQueryClass pub proof) (packProg pub proof) := by
  unfold packProg
  refine progAllQueries_progBindConstRes H _ _ _ fun r _ => ?_
  refine progAllQueries_progBindConstRes H _ _ _ fun cf _ => ?_
  cases cf with
  | Break _ => trivial
  | Continue _ =>
    refine progAllQueries_progBindConstRes H _ _ _ fun r1 _ => ?_
    refine progAllQueries_progBindConstRes H _ _ _ fun cf1 _ => ?_
    cases cf1 with
    | Break _ => trivial
    | Continue _ =>
      refine progAllQueries_progBindRes H _ _ _
        (progAllQueries_mono H (fun _ h => isPrepareQuery_to_packClass h) _
          (progAllQueries_preparePackedProg pub proof _ _ H))
        fun pr2 _ => ?_
      refine progAllQueries_progBindConstRes H _ _ _ fun rvec _ => ?_
      refine progAllQueries_progBindConstRes H _ _ _ fun cfvec _ => ?_
      cases cfvec with
      | Break _ => trivial
      | Continue val =>
        rcases val with ⟨p, claim, rhs2, f, relation, query⟩
        refine progAllQueries_progBindRes H _ _ _
          (progAllQueries_mono H (fun _ h => isFinalSumcheckQuery_to_packClass h) _
            (progAllQueries_finalSumcheckRoundsProg p claim rhs2 f _ _ H))
          (fun _ _ => trivial)

theorem progCountQueries_packProg_D_le
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    progCountQueries H isClassD (packProg pub proof) ≤ 7 := by
  unfold packProg
  refine progCountQueries_progBindConstRes_le H _ _ _ fun r _ => ?_
  refine progCountQueries_progBindConstRes_le H _ _ _ fun cf _ => ?_
  cases cf with
  | Break _ => simp [progCountQueries]
  | Continue _ =>
    refine progCountQueries_progBindConstRes_le H _ _ _ fun r1 _ => ?_
    refine progCountQueries_progBindConstRes_le H _ _ _ fun cf1 _ => ?_
    cases cf1 with
    | Break _ => simp [progCountQueries]
    | Continue _ =>
      refine progCountQueries_progBindRes_le_of H isClassD _ _ (c1 := 0) (c2 := 7) (by omega)
        (by rw [progCountQueries_preparePackedProg_D_zero]) (fun pr2 _ => ?_)
      refine progCountQueries_progBindConstRes_le H _ _ _ fun rvec _ => ?_
      refine progCountQueries_progBindConstRes_le H _ _ _ fun cfvec _ => ?_
      cases cfvec with
      | Break _ => simp [progCountQueries]
      | Continue val =>
        rcases val with ⟨p, claim, rhs2, f, relation, query⟩
        refine progCountQueries_progBindRes_le_of H isClassD _ _ (c1 := 7) (c2 := 0) (by omega)
          (progCountQueries_finalSumcheckRoundsProg_D_le p claim rhs2 f _ _ H)
          (fun _ _ => by simp [progCountQueries])

/-- Explicit oracle program for `one_tx.verify_unobserved` (`≤ 1,390` queries:
`≤ 115` prepare + `≤ 21` final sumcheck + `≤ 1,254` strictly trailing Merkle). -/
def verifyProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    Program Bytes State (Result (core.result.Result Unit verifier.Error)) :=
  let hook := verifier.candidate.one_tx.Hook.NONE
  progBindConstRes (verifier.candidate.one_tx.parse_packed_shape proof) fun r =>
  progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r) fun cf =>
  match cf with
  | core.ops.control_flow.ControlFlow.Break residual =>
    .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame verifier.Error) residual)
  | core.ops.control_flow.ControlFlow.Continue _ =>
    progBindConstRes (verifier.candidate.canonical_scan proof) fun r1 =>
    progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r1) fun cf1 =>
    match cf1 with
    | core.ops.control_flow.ControlFlow.Break residual =>
      .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame verifier.Error) residual)
    | core.ops.control_flow.ControlFlow.Continue _ =>
      progBindConstRes (verifier.candidate.one_tx.Hook.note hook verifier.Phase.Parsed) fun _ =>
      let g := Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO
      progBindRes (preparePackedProg pub proof hook g) fun pr2 =>
      progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch pr2.1) fun cf2 =>
      match cf2 with
      | core.ops.control_flow.ControlFlow.Break residual =>
        .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame verifier.Error) residual)
      | core.ops.control_flow.ControlFlow.Continue val =>
        progBindConstRes (verifier.candidate.one_tx.Hook.note hook verifier.Phase.Prepare) fun _ =>
        progBindConstRes (verifier.QueryGeometry.for_range val.queries 0#usize compact.QUERIES) fun r3 =>
        progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r3) fun cf3 =>
        match cf3 with
        | core.ops.control_flow.ControlFlow.Break residual =>
          .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame verifier.Error) residual)
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          progBindConstRes compact.OFF_OPENINGS fun i =>
          progBindConstRes compact.OFF_NODES fun i1 =>
          progBindConstRes (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
            proof { start := i, «end» := i1 }) fun openings =>
          progBindConstRes (verifier.candidate.one_tx.fold_sums openings val.queries
            val.rho val.alpha pr2.2 val1 hook) fun r4 =>
          progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r4) fun cf4 =>
          match cf4 with
          | core.ops.control_flow.ControlFlow.Break residual =>
            .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame verifier.Error) residual)
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            progBindConstRes (core.cmp.PartialEq.ne.trait_default
              aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
              val2.lhs1 val2.rhs1) fun b =>
            if b then .done (ok (core.result.Result.Err verifier.Error.Query))
            else
              progBindConstRes (verifier.candidate.one_tx.relation_view proof) fun r5 =>
              progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r5) fun cf5 =>
              match cf5 with
              | core.ops.control_flow.ControlFlow.Break residual =>
                .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame verifier.Error) residual)
              | core.ops.control_flow.ControlFlow.Continue v =>
                progBindConstRes (Array.index_usize val.alpha 0#usize) fun we =>
                progBindConstRes (verifier.finish_relation_round v.round0 we val.claim 0#usize) fun r6 =>
                progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r6) fun cf6 =>
                match cf6 with
                | core.ops.control_flow.ControlFlow.Break residual =>
                  .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame verifier.Error) residual)
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  progBindConstRes (Array.index_usize val.alpha 1#usize) fun we1 =>
                  progBindConstRes (verifier.finish_relation_round v.round1 we1 val3 1#usize) fun r7 =>
                  progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r7) fun cf7 =>
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame verifier.Error) residual)
                  | core.ops.control_flow.ControlFlow.Continue val4 =>
                    progBindConstRes (verifier.candidate.one_tx.Hook.note hook
                      (verifier.Phase.QueryPart 5#usize 0#u8)) fun _ =>
                    progBindConstRes verifier.candidate.one_tx.format.OFF_CERTIFICATE fun i2 =>
                    progBindConstRes (core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) proof { start := i2 }) fun s =>
                    progBindRes (finalSumcheckChecksProg val v.final_message val4 val2.rhs2 val1 s hook) fun r8 =>
                    progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r8) fun cf8 =>
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Unit (core.convert.FromSame verifier.Error) residual)
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      progBindConstRes (verifier.candidate.one_tx.Hook.note hook verifier.Phase.Final) fun _ =>
                      progBindConstRes compact.OFF_FOLDED_ROOT fun i3 =>
                      progBindConstRes compact.OFF_ROUND1 fun i4 =>
                      progBindConstRes (core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
                        { start := i3, «end» := i4 }) fun s1 =>
                      progBindConstRes (core.array.TryFromArrayCopySlice.try_from 32#usize
                        core.marker.CopyU8 s1) fun r9 =>
                      progBindConstRes (core.result.Result.unwrap core.fmt.DebugTryFromSliceError r9) fun folded_root =>
                      progBindRes (mergedMerkleProg proof val folded_root) fun r10 =>
                      progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r10) fun cf9 =>
                      match cf9 with
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          Unit (core.convert.FromSame verifier.Error) residual)
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        .done (do
                          verifier.candidate.one_tx.Hook.note hook (verifier.Phase.Merkle 0#usize)
                          ok (core.result.Result.Ok ()))

theorem evalProgram_verifyProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    evalProgram H (verifyProg pub proof) =
      verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub proof H := by
  unfold verifyProg verifier.candidate.one_tx.verify_unobserved verifier.candidate.one_tx.verify_hooked
  simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
  congr 1; funext r; congr 1; funext cf; cases cf with
  | Break _ => rfl
  | Continue _ =>
    dsimp only; simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
    congr 1; funext r1; congr 1; funext cf1; cases cf1 with
    | Break _ => rfl
    | Continue _ =>
      dsimp only; simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
      congr 1; funext _
      rw [evalProgram_preparePackedProg]
      congr 1; funext pr2; rcases pr2 with ⟨r2, g1⟩; dsimp only
      congr 1; funext cf2; cases cf2 with
      | Break _ => rfl
      | Continue val =>
        dsimp only; simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
        congr 1; funext _; congr 1; funext r3; congr 1; funext cf3; cases cf3 with
        | Break _ => rfl
        | Continue val1 =>
          dsimp only; simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
          congr 1; funext i; congr 1; funext i1; congr 1; funext openings
          congr 1; funext r4; congr 1; funext cf4; cases cf4 with
          | Break _ => rfl
          | Continue val2 =>
            dsimp only; simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
            congr 1; funext b; cases b with
            | true => rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, evalProgram_progBindConstRes,
                evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
              congr 1; funext r5; congr 1; funext cf5; cases cf5 with
              | Break _ => rfl
              | Continue v =>
                dsimp only; simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
                congr 1; funext we; congr 1; funext r6; congr 1; funext cf6; cases cf6 with
                | Break _ => rfl
                | Continue val3 =>
                  dsimp only; simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
                  congr 1; funext we1; congr 1; funext r7; congr 1; funext cf7; cases cf7 with
                  | Break _ => rfl
                  | Continue val4 =>
                    dsimp only; simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
                    congr 1; funext _; congr 1; funext i2; congr 1; funext s
                    rw [evalProgram_finalSumcheckChecksProg]
                    congr 1; funext r8; congr 1; funext cf8; cases cf8 with
                    | Break _ => rfl
                    | Continue _ =>
                      dsimp only; simp only [evalProgram_progBindConstRes, evalProgram_progBindRes, bind_tc_eq, std_bind_assoc]
                      congr 1; funext _; congr 1; funext i3; congr 1; funext i4
                      congr 1; funext s1; congr 1; funext r9; congr 1; funext folded_root
                      rw [evalProgram_mergedMerkleProg]
                      congr 1; funext r10; congr 1; funext cf9; cases cf9 <;> rfl

theorem queries_verifyProg_le
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    queries H (verifyProg pub proof) ≤ 1390 := by
  unfold verifyProg
  refine queries_progBindConstRes_le H _ _ fun r _ => ?_
  refine queries_progBindConstRes_le H _ _ fun cf _ => ?_
  cases cf with
  | Break _ => simp [queries]
  | Continue _ =>
    refine queries_progBindConstRes_le H _ _ fun r1 _ => ?_
    refine queries_progBindConstRes_le H _ _ fun cf1 _ => ?_
    cases cf1 with
    | Break _ => simp [queries]
    | Continue _ =>
      refine queries_progBindConstRes_le H _ _ fun _ _ => ?_
      refine queries_progBindRes_le_of H _ _ (B1 := 115) (B2 := 1275) (by omega)
        (queries_preparePackedProg_le pub proof _ _ H) (fun pr2 _ => ?_)
      refine queries_progBindConstRes_le H _ _ fun cf2 _ => ?_
      cases cf2 with
      | Break _ => simp [queries]
      | Continue val =>
        refine queries_progBindConstRes_le H _ _ fun _ _ => ?_
        refine queries_progBindConstRes_le H _ _ fun r3 _ => ?_
        refine queries_progBindConstRes_le H _ _ fun cf3 _ => ?_
        cases cf3 with
        | Break _ => simp [queries]
        | Continue val1 =>
          repeat (refine queries_progBindConstRes_le H _ _ fun _ _ => ?_)
          rename_i cf4 _
          cases cf4 with
          | Break _ => simp [queries]
          | Continue val2 =>
            refine queries_progBindConstRes_le H _ _ fun b _ => ?_
            cases b with
            | true => simp [queries]
            | false =>
              refine queries_progBindConstRes_le H _ _ fun r5 _ => ?_
              refine queries_progBindConstRes_le H _ _ fun cf5 _ => ?_
              cases cf5 with
              | Break _ => simp [queries]
              | Continue v =>
                repeat (refine queries_progBindConstRes_le H _ _ fun _ _ => ?_)
                rename_i cf6 _
                cases cf6 with
                | Break _ => simp [queries]
                | Continue val3 =>
                  repeat (refine queries_progBindConstRes_le H _ _ fun _ _ => ?_)
                  rename_i cf7 _
                  cases cf7 with
                  | Break _ => simp [queries]
                  | Continue val4 =>
                    repeat (refine queries_progBindConstRes_le H _ _ fun _ _ => ?_)
                    refine queries_progBindRes_le_of H _ _ (B1 := 21) (B2 := 1254) (by omega)
                      (queries_finalSumcheckChecksProg_le val v.final_message val4 val2.rhs2 val1 _ _ H)
                      (fun r8 _ => ?_)
                    refine queries_progBindConstRes_le H _ _ fun cf8 _ => ?_
                    cases cf8 with
                    | Break _ => simp [queries]
                    | Continue _ =>
                      repeat (refine queries_progBindConstRes_le H _ _ fun _ _ => ?_)
                      refine queries_progBindRes_le_of H _ _ (B1 := 1254) (B2 := 0) (by omega)
                        (queries_mergedMerkleProg_le proof val _ H)
                        (fun r10 _ => ?_)
                      refine queries_progBindConstRes_le H _ _ fun cf9 _ => ?_
                      cases cf9 <;> simp [queries]

theorem progAllQueries_verifyProg
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    progAllQueries H (PostQueryClass pub proof) (verifyProg pub proof) := by
  unfold verifyProg
  refine progAllQueries_progBindConstRes H _ _ _ fun r _ => ?_
  refine progAllQueries_progBindConstRes H _ _ _ fun cf _ => ?_
  cases cf with
  | Break _ => trivial
  | Continue _ =>
    refine progAllQueries_progBindConstRes H _ _ _ fun r1 _ => ?_
    refine progAllQueries_progBindConstRes H _ _ _ fun cf1 _ => ?_
    cases cf1 with
    | Break _ => trivial
    | Continue _ =>
      refine progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_
      refine progAllQueries_progBindRes H _ _ _
        (progAllQueries_mono H (fun _ h => packQueryClass_to_postQueryClass (isPrepareQuery_to_packClass h)) _
          (progAllQueries_preparePackedProg pub proof _ _ H))
        fun pr2 _ => ?_
      refine progAllQueries_progBindConstRes H _ _ _ fun cf2 _ => ?_
      cases cf2 with
      | Break _ => trivial
      | Continue val =>
        repeat (refine progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_)
        rename_i cf3 _
        cases cf3 with
        | Break _ => trivial
        | Continue val1 =>
          repeat (refine progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_)
          rename_i cf4 _
          cases cf4 with
          | Break _ => trivial
          | Continue val2 =>
            refine progAllQueries_progBindConstRes H _ _ _ fun b _ => ?_
            cases b with
            | true => trivial
            | false =>
              refine progAllQueries_progBindConstRes H _ _ _ fun r5 _ => ?_
              refine progAllQueries_progBindConstRes H _ _ _ fun cf5 _ => ?_
              cases cf5 with
              | Break _ => trivial
              | Continue v =>
                repeat (refine progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_)
                rename_i cf6 _
                cases cf6 with
                | Break _ => trivial
                | Continue val3 =>
                  repeat (refine progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_)
                  rename_i cf7 _
                  cases cf7 with
                  | Break _ => trivial
                  | Continue val4 =>
                    repeat (refine progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_)
                    refine progAllQueries_progBindRes H _ _ _
                      (progAllQueries_mono H
                        (fun _ h => packQueryClass_to_postQueryClass (isFinalSumcheckQuery_to_packClass h)) _
                        (progAllQueries_finalSumcheckChecksProg val v.final_message val4 val2.rhs2 val1 _ _ H))
                      fun r8 _ => ?_
                    refine progAllQueries_progBindConstRes H _ _ _ fun cf8 _ => ?_
                    cases cf8 with
                    | Break _ => trivial
                    | Continue _ =>
                      repeat (refine progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_)
                      refine progAllQueries_progBindRes H _ _ _
                        (progAllQueries_mono H (fun _ h => isMerkleQuery_to_postClass h) _
                          (progAllQueries_mergedMerkleProg proof val _ H))
                        fun r10 _ => ?_
                      refine progAllQueries_progBindConstRes H _ _ _ fun cf9 _ => ?_
                      cases cf9 <;> trivial


end PTOP.R2L.Fix32Core
end
