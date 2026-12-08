import PvFinalPackCore
import PvFinalArith

/-!
# PvFinalPackVerify — Emitted `client-quick` `one_tx::verify_unobserved` & `pubFinishBytesWith` Query Bound (`≤ 1,526`)

Proves DIRECTLY on the Aeneas-emitted `client-quick` functions (`ProverAspis/Funs.lean`)
that:
1. `verifier.candidate.one_tx.final_sumcheck_checks`: `≤ 21` oracle queries
   (`resume` 0 + `scalar_k` 3 + `final_rounds` 6 × 3).
2. `verifier.candidate.batch_leaf` / `private_leaf_hash_with_digest`: `≤ 1` oracle query.
3. `multiproof.merged_level` for `n.val ≤ 22`: `≤ n.val ≤ 22` oracle queries AND whenever
   it returns `some (w, at)`, `w.val ≤ n.val ≤ 22`.
4. `multiproof.verify_counting_merged`: `≤ 9 × 2 × 22 = 396` oracle queries.
5. `verifier.candidate.one_tx.merged_tree`: `≤ 22 + 396 = 418` oracle queries.
6. `verifier.candidate.one_tx.merged_merkle`: `≤ 3 × 418 = 1,254` oracle queries.
7. `verifier.candidate.one_tx.verify_unobserved`: `115 + 21 + 1,254 = ≤ 1,390` oracle queries.
8. `FixQuick.pubFinishBytesWith Asm.oracleDigest` (`one_tx::pack` + `one_tx::verify_unobserved` +
   `PROOF_BYTES` + 688-byte `frame_for_publication`): `136 + 1,390 = ≤ 1,526` oracle queries.
9. Extracts `pubPostProcessProg : Program Bytes State (Reply Wire)` matching
   `FixQuick.pubPostProcessWith Asm.oracleDigest H pub afterstate coreReply` on every oracle `H`
   with `queries H (pubPostProcessProg ...) ≤ pubFinishQueries = 1526`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PvFinal

open Aeneas Aeneas.Std Result ProverAspis Classical
open HonestCall ManySpend.FiniteTree ManySpend.TraceFold
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.R2L PTOP.R2L.Asm
open PTOP.R2L.FixQuick

/-! ## 1. Loop, Arithmetic, and Postcondition Helpers -/

theorem loop_step_6_std {α β γ δ ε ζ η : Type}
    (f : α → β → γ → δ → ε → ζ → Result (ControlFlow (α × β × γ × δ × ε × ζ) η))
    (a : α) (b : β) (c : γ) (d : δ) (e : ε) (g : ζ) :
    loop (fun (x1, x2, x3, x4, x5, x6) => f x1 x2 x3 x4 x5 x6) (a, b, c, d, e, g) =
      Aeneas.Std.bind (f a b c d e g) (fun cf => match cf with
        | .cont (a', b', c', d', e', g') =>
            loop (fun (x1, x2, x3, x4, x5, x6) => f x1 x2 x3 x4 x5 x6) (a', b', c', d', e', g')
        | .done r => ok r) := by
  rw [loop]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

theorem loop_step_7_std {α β γ δ ε ζ η θ : Type}
    (f : α → β → γ → δ → ε → ζ → η → Result (ControlFlow (α × β × γ × δ × ε × ζ × η) θ))
    (a : α) (b : β) (c : γ) (d : δ) (e : ε) (g : ζ) (h : η) :
    loop (fun (x1, x2, x3, x4, x5, x6, x7) => f x1 x2 x3 x4 x5 x6 x7) (a, b, c, d, e, g, h) =
      Aeneas.Std.bind (f a b c d e g h) (fun cf => match cf with
        | .cont (a', b', c', d', e', g', h') =>
            loop (fun (x1, x2, x3, x4, x5, x6, x7) => f x1 x2 x3 x4 x5 x6 x7) (a', b', c', d', e', g', h')
        | .done r => ok r) := by
  rw [loop]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

theorem res_lift_eq_ok {α : Type} {x a : α} (h : Aeneas.Std.lift x = ok a) : a = x :=
  (res_ok_inj h).symm

theorem res_bind_ok_right {α : Type} (r : Result α) : Aeneas.Std.bind r ok = r := by
  cases r with
  | ret a => simp
  | vis i k => obtain ⟨e, he⟩ := result_vis_eq_fail i k; rw [he]; simp
  | div => simp

theorem obRes_bind_id_sub_post {α₁ α₂ β₂ : Type}
    {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result α₁} {k : α₁ → Hash → Result β₂} {B1 B : Nat} {P : α₁ → Prop}
    (hf : OracleBoundedRes (idLift α₁) f B1)
    (hpost : ∀ H a, f H = ok a → P a)
    (hle : B1 ≤ B)
    (hk : ∀ a, P a → OracleBoundedRes lift2 (fun H => k a H) (B - B1)) :
    OracleBoundedRes lift2 (fun H => Aeneas.Std.bind (f H) (fun x => k x H)) B := by
  rcases (obRes_iff_ob f B1).mp hf with ⟨pf, hfev, hfq⟩
  have hkAll : ∀ a : α₁, ∃ g : Hash → Result α₂,
      OracleBounded g (B - B1) ∧
      (P a → ∀ H, k a H = resMap (fun y => lift2 y H) (g H)) := by
    intro a
    by_cases ha : P a
    · rcases hk a ha with ⟨g, hg, hgeq⟩
      exact ⟨g, hg, fun _ => hgeq⟩
    · exact ⟨fun _ => Result.div, ob_mono (ob_const Result.div) (Nat.zero_le _), fun h => False.elim (ha h)⟩
  choose gk hgk hkeq using hkAll
  choose pk hkev hkq using hgk
  refine ⟨fun H => Aeneas.Std.bind (f H) (fun a => gk a H), ?_, ?_⟩
  · refine ⟨progBind pf (fun r => match r.match with
      | .ok a => pk a
      | .vis i _ => match i with | .fail e => .done (Result.fail e)
      | .div => .done Result.div), ?_, ?_⟩
    · intro H
      rw [evalProgram_progBind, hfev H]
      cases h : f H with
      | ret a =>
        dsimp only; rw [h]
        simp only [Result.match.ok, bind_ok]
        exact hkev a H
      | vis i k' =>
        dsimp only; rw [h]
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'
        rw [he]; simp only [Result.match.fail, evalProgram, bind_fail]
      | div =>
        dsimp only; rw [h]
        simp only [Result.match.div, evalProgram, bind_div]
    · intro H
      rw [queries_progBind, hfev H]
      have h1 := hfq H
      cases h : f H with
      | ret a =>
        simp only [Result.match.ok]
        have h2 := hkq a H; omega
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'
        rw [he]; simp only [Result.match.fail, queries]; omega
      | div =>
        simp only [Result.match.div, queries]; omega
  · intro H
    dsimp only
    cases h : f H with
    | ret a =>
      have hpa : P a := hpost H a h
      simp only [bind_ok]
      exact hkeq a hpa H
    | vis i k' =>
      obtain ⟨e, he⟩ := result_vis_eq_fail i k'
      rw [he]; simp [resMap]
    | div =>
      simp [resMap]

theorem pv_i32_wrapping_add_one_val (a : I32) (hlo : 0 ≤ a.val) (hhi : a.val < 100) :
    (Std.I32.wrapping_add a 1#i32).val = a.val + 1 := by
  have h1 : (1#i32).val = 1 := by decide
  rw [Std.I32.wrapping_add, IScalar.wrapping_add]
  simp only [IScalar.val, IScalarTy.numBits]
  have ha : a.bv.toInt = a.val := rfl
  have hbv1 : (1#i32).bv.toInt = 1 := h1
  rw [BitVec.toInt_add, ha, hbv1]
  rw [Int.bmod]
  omega

theorem pv_slice_iter_next_ge {T : Type} (it : core.slice.iter.Iter T)
    (hge : it.slice.len.val ≤ it.i) :
    core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  have hnot : ¬ (it.i < (it.slice.len : Nat)) := by
    change ¬ (it.i < it.slice.len.val); omega
  rw [dif_neg hnot]

theorem pv_slice_iter_next_lt {T : Type} (it : core.slice.iter.Iter T)
    (hlt : it.i < it.slice.len.val) :
    ∃ x : T, core.slice.iter.IteratorSliceIter.next it =
      ok (some x, { it with i := it.i + 1 }) := by
  have hlt' : it.i < (it.slice.len : Nat) := hlt
  refine ⟨it.slice[it.i]'(by simpa [Slice.len] using hlt), ?_⟩
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_pos hlt']
  rfl

/-! ## 2. `final_rounds_loop` (`≤ 3 * rem`), `final_rounds` (`≤ 18`), `final_sumcheck_checks` (`≤ 21`) -/

abbrev FinalRoundsOut :=
  core.result.Result (aspis_core.field.wide_exact.WideExact × Array aspis_core.field.QM31 6#usize) verifier.Error

theorem final_rounds_loop_body_none {H : Type} (dg : aspis_core.digest.Digest32 H)
    (cert : Slice U8) (s : Usize) (hs : 6 ≤ s.val)
    (t : transcript.Transcript H)
    (current : aspis_core.field.wide_exact.WideExact)
    (r : Array aspis_core.field.QM31 6#usize) :
    verifier.candidate.one_tx.final_rounds_loop.body dg cert { start := s, «end» := 6#usize } t current r =
      ok (ControlFlow.done (core.result.Result.Ok (current, r), t)) := by
  unfold verifier.candidate.one_tx.final_rounds_loop.body
  rw [pv_range_next_ge s 6#usize (by simp; omega), bind_ok]
  rfl

theorem final_rounds_loop_body_some {H : Type} (dg : aspis_core.digest.Digest32 H)
    (cert : Slice U8) (s s' : Usize)
    (hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := 6#usize } =
      ok (some s, { start := s', «end» := 6#usize }))
    (t : transcript.Transcript H)
    (current : aspis_core.field.wide_exact.WideExact)
    (r : Array aspis_core.field.QM31 6#usize) :
    verifier.candidate.one_tx.final_rounds_loop.body dg cert { start := s, «end» := 6#usize } t current r =
      (do
        let i ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i1 ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i2 ← Aeneas.Std.lift (Std.Usize.wrapping_add i1 64#usize)
        let bytes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) cert
          { start := i, «end» := i2 }
        let s0 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
          { «end» := 32#usize }
        let o1 ← aspis_core.field.wide_exact.WideExact.from_le_bytes s0
        match o1 with
        | none => ok (ControlFlow.done (core.result.Result.Err verifier.Error.Parse, t))
        | some v =>
          let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes
            { start := 32#usize }
          let o2 ← aspis_core.field.wide_exact.WideExact.from_le_bytes s1
          match o2 with
          | none => ok (ControlFlow.done (core.result.Result.Err verifier.Error.Parse, t))
          | some v1 =>
            let i3 ← Aeneas.Std.lift (UScalar.cast .U8 s)
            let i4 ← Aeneas.Std.lift (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND i3)
            let qt ← transcript.Transcript.scalar_k dg t i4 bytes
            let r1 ← Array.update r s qt.1
            let we ← aspis_core.field.wide_exact.WideExact.sub current v
            let we1 ← aspis_core.field.wide_exact.WideExact.sub we v
            let c1 ← aspis_core.field.wide_exact.WideExact.sub we1 v1
            let q1 ← Array.index_usize r1 s
            let we2 ← aspis_core.field.wide_exact.WideExact.mul_qm31 v1 q1
            let we3 ← aspis_core.field.wide_exact.WideExact.add c1 we2
            let we4 ← aspis_core.field.wide_exact.WideExact.mul_qm31 we3 q1
            let current1 ← aspis_core.field.wide_exact.WideExact.add v we4
            ok (ControlFlow.cont ({ start := s', «end» := 6#usize }, qt.2, current1, r1))) := by
  unfold verifier.candidate.one_tx.final_rounds_loop.body
  rw [hnext, bind_ok]
  refine res_bind_congr_ok' _ fun i _ => ?_
  refine res_bind_congr_ok' _ fun i1 _ => ?_
  refine res_bind_congr_ok' _ fun i2 _ => ?_
  refine res_bind_congr_ok' _ fun bytes _ => ?_
  refine res_bind_congr_ok' _ fun s0 _ => ?_
  refine res_bind_congr_ok' _ fun o1 _ => ?_
  cases o1 with
  | none => rfl
  | some v =>
    refine res_bind_congr_ok' _ fun s1 _ => ?_
    refine res_bind_congr_ok' _ fun o2 _ => ?_
    cases o2 with
    | none => rfl
    | some v1 =>
      refine res_bind_congr_ok' _ fun i3 _ => ?_
      refine res_bind_congr_ok' _ fun i4 _ => ?_
      refine res_bind_congr_ok' _ fun qt _ => ?_
      rcases qt with ⟨q, t1⟩
      rfl

theorem final_rounds_loop_ob (platform : I1.PlatformWord64) (cert : Slice U8) :
    ∀ (rem : Nat) (s : Usize) (t : TrData)
      (current : aspis_core.field.wide_exact.WideExact)
      (r : Array aspis_core.field.QM31 6#usize),
      s.val + rem = 6 →
      OracleBoundedRes (liftTrPair FinalRoundsOut)
        (fun H => verifier.candidate.one_tx.final_rounds_loop Asm.oracleDigest
          { start := s, «end» := 6#usize } (liftTr t H) cert current r) (3 * rem) := by
  intro rem
  induction rem with
  | zero =>
    intro s t current r hs
    refine obRes_congr (fun H => ?_)
      (obRes_mono (obRes_ok_lift (liftTrPair FinalRoundsOut) (core.result.Result.Ok (current, r), t)) (Nat.zero_le _))
    unfold verifier.candidate.one_tx.final_rounds_loop
    rw [loop_step_4, final_rounds_loop_body_none Asm.oracleDigest cert s (by omega), bind_ok]
    rfl
  | succ m ih =>
    intro s t current r hs
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 6#usize (by simp; omega) (by simp)
    refine obRes_congr (fun H => ?_) (?_ : OracleBoundedRes (liftTrPair FinalRoundsOut)
      (fun H => do
        let i ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i1 ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i2 ← Aeneas.Std.lift (Std.Usize.wrapping_add i1 64#usize)
        let bytes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) cert
          { start := i, «end» := i2 }
        let s0 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
          { «end» := 32#usize }
        let o1 ← aspis_core.field.wide_exact.WideExact.from_le_bytes s0
        match o1 with
        | none => ok (core.result.Result.Err verifier.Error.Parse, liftTr t H)
        | some v =>
          let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes
            { start := 32#usize }
          let o2 ← aspis_core.field.wide_exact.WideExact.from_le_bytes s1
          match o2 with
          | none => ok (core.result.Result.Err verifier.Error.Parse, liftTr t H)
          | some v1 =>
            let i3 ← Aeneas.Std.lift (UScalar.cast .U8 s)
            let i4 ← Aeneas.Std.lift (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND i3)
            let qt ← transcript.Transcript.scalar_k Asm.oracleDigest (liftTr t H) i4 bytes
            let r1 ← Array.update r s qt.1
            let we ← aspis_core.field.wide_exact.WideExact.sub current v
            let we1 ← aspis_core.field.wide_exact.WideExact.sub we v
            let c1 ← aspis_core.field.wide_exact.WideExact.sub we1 v1
            let q1 ← Array.index_usize r1 s
            let we2 ← aspis_core.field.wide_exact.WideExact.mul_qm31 v1 q1
            let we3 ← aspis_core.field.wide_exact.WideExact.add c1 we2
            let we4 ← aspis_core.field.wide_exact.WideExact.mul_qm31 we3 q1
            let current1 ← aspis_core.field.wide_exact.WideExact.add v we4
            verifier.candidate.one_tx.final_rounds_loop Asm.oracleDigest
              { start := s', «end» := 6#usize } qt.2 cert current1 r1) (3 * (m + 1)))
    · unfold verifier.candidate.one_tx.final_rounds_loop
      rw [loop_step_4, final_rounds_loop_body_some Asm.oracleDigest cert s s' hnext]
      simp only [std_bind_assoc]
      repeat (apply res_bind_congr_ok'; intro _ _)
      rename_i o1 _
      cases o1 with
      | none => rw [bind_ok]
      | some v =>
        simp only [std_bind_assoc]
        apply res_bind_congr_ok'; intro _ _
        apply res_bind_congr_ok'; intro o2 _
        cases o2 with
        | none => rw [bind_ok]
        | some v1 =>
          simp only [std_bind_assoc, bind_ok]
    · repeat (apply obRes_bind_const; intro _)
      rename_i o1
      cases o1 with
      | none =>
        exact obRes_mono (obRes_ok_lift (liftTrPair FinalRoundsOut) (core.result.Result.Err verifier.Error.Parse, t)) (Nat.zero_le _)
      | some v =>
        apply obRes_bind_const; intro _
        apply obRes_bind_const; intro o2
        cases o2 with
        | none =>
          exact obRes_mono (obRes_ok_lift (liftTrPair FinalRoundsOut) (core.result.Result.Err verifier.Error.Parse, t)) (Nat.zero_le _)
        | some v1 =>
          apply obRes_bind_const; intro _
          apply obRes_bind_const; intro _
          refine obRes_bind_sub (transcript_scalar_k_ob t _ _) (by omega) fun p => ?_
          rcases p with ⟨q, t1⟩; dsimp only [liftTrPair]
          repeat (apply obRes_bind_const; intro _)
          exact obRes_mono (ih s' t1 _ _ (by omega)) (by omega)

theorem final_rounds_ob (platform : I1.PlatformWord64)
    (t : TrData) (cert : Slice U8) (start : aspis_core.field.wide_exact.WideExact) :
    OracleBoundedRes (liftTrPair FinalRoundsOut)
      (fun H => verifier.candidate.one_tx.final_rounds Asm.oracleDigest (liftTr t H) cert start) 18 := by
  unfold verifier.candidate.one_tx.final_rounds
  dsimp +zeta +zetaHave only
  exact obRes_mono (final_rounds_loop_ob platform cert 6 0#usize t start _ (by simp)) (by decide)

theorem final_sumcheck_checks_ob (platform : I1.PlatformWord64)
    (p : verifier.Prepared) (final_message : Slice U8)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (geom : verifier.QueryGeometry) (cert : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    OracleBoundedRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.final_sumcheck_checks Asm.oracleDigest
        p final_message claim rhs2 geom cert H hook) 21 := by
  unfold verifier.candidate.one_tx.final_sumcheck_checks
  refine obRes_bind_sub (transcript_resume_ob p.state) (by decide) fun t => ?_
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro s
  refine obRes_bind_sub (transcript_scalar_k_ob t verifier.candidate.one_tx.ROW_CLAIMS s) (by decide) fun p1 => ?_
  rcases p1 with ⟨lambda, t1⟩; dsimp only [liftTrPair]
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro we1
  refine obRes_bind_sub (final_rounds_ob platform t1 cert we1) (by decide) fun p2 => ?_
  rcases p2 with ⟨r, t2⟩; dsimp only [liftTrPair]
  apply obRes_bind_const; intro cf
  cases cf with
  | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
  | Continue _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)

/-! ## 3. `private_leaf_hash_with_digest` (`≤ 1`) and `batch_leaf` (`≤ 1`) -/

theorem private_leaf_hash_with_digest_ob
    (tree_tag : U8) (value : Slice U8) (salt : Array U8 32#usize) :
    OracleBoundedRes (idLift (Array U8 32#usize))
      (fun H => aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
        Asm.oracleDigest H tree_tag value salt) 1 := by
  unfold aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro s2
  exact obRes_digest s2

theorem batch_leaf_ob (tree : Usize) (q : Slice U8) :
    OracleBoundedRes (idLift (Array U8 32#usize))
      (fun H => verifier.candidate.batch_leaf Asm.oracleDigest H tree q) 1 := by
  unfold verifier.candidate.batch_leaf
  rcases tree.val with _ | _ | _
  all_goals
    repeat (apply obRes_bind_const; intro _)
    exact obRes_digest _

/-! ## 4. `multiproof.merged_level`: Query Bound (`≤ n.val`) and Width Invariant (`w' ≤ n.val`) -/

abbrev MergedLevelOut :=
  Option (Usize × Usize) × Array U32 22#usize × Array (Array U8 32#usize) 22#usize

theorem merged_level_body_ge {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (tag sep : Array U8 1#usize)
    (idx : Array U32 22#usize) (nxt : Array (Array U8 32#usize) 22#usize)
    (at_ w i : Usize) (index : U32) (hge : ¬ (i < n)) :
    multiproof.merged_level_loop.body dg hash cur n slot tag sep idx nxt at_ w i index =
      ok (ControlFlow.done (some (w, at_), idx, nxt)) := by
  unfold multiproof.merged_level_loop.body
  rw [if_neg hge]

/-- Pure width invariant for `multiproof.merged_level_loop`: for `n.val ≤ 22` and
`w.val + (n.val - i.val) ≤ 22`, whenever the loop returns `ok (some (w', at'), idx', nxt')`,
we have `w'.val ≤ w.val + (n.val - i.val)`. -/
theorem merged_level_loop_w_le (platform : I1.PlatformWord64)
    (H : Hash) (cur : Array (Array U8 32#usize) 22#usize) (n : Usize) (hn : n.val ≤ 22)
    (slot : Slice U8) (tag sep : Array U8 1#usize) :
    ∀ (rem : Nat) (idx : Array U32 22#usize) (nxt : Array (Array U8 32#usize) 22#usize)
      (at_ w i : Usize) (index : U32) (w' at' : Usize)
      (idx' : Array U32 22#usize) (nxt' : Array (Array U8 32#usize) 22#usize),
      n.val - i.val ≤ rem →
      w.val + (n.val - i.val) ≤ 22 →
      multiproof.merged_level_loop Asm.oracleDigest H idx cur nxt n slot at_ tag sep w i index =
        ok (some (w', at'), idx', nxt') →
      w'.val ≤ w.val + (n.val - i.val) := by
  intro rem
  induction rem with
  | zero =>
    intro idx nxt at_ w i index w' at' idx' nxt' hrem hw hloop
    have hge : ¬ (i < n) := by
      intro hlt
      have : i.val < n.val := hlt
      omega
    unfold multiproof.merged_level_loop at hloop
    rw [loop_step_6_std, merged_level_body_ge Asm.oracleDigest H cur n slot tag sep idx nxt at_ w i index hge, bind_ok] at hloop
    have hinj := res_ok_inj hloop
    have hopt := (Prod.mk.inj hinj).1
    have hpair := Option.some.inj hopt
    have hweq : w' = w := (Prod.mk.inj hpair).1.symm
    subst hweq
    omega
  | succ m ih =>
    intro idx nxt at_ w i index w' at' idx' nxt' hrem hw hloop
    by_cases hlt : i < n
    · have hiv : i.val < n.val := hlt
      have hi1_val : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        pv_usize_wrapping_add_val platform i 1#usize (by simp; omega)
      have hi2_val : (Std.Usize.wrapping_add i 2#usize).val = i.val + 2 :=
        pv_usize_wrapping_add_val platform i 2#usize (by simp; omega)
      have hw1_val : (Std.Usize.wrapping_add w 1#usize).val = w.val + 1 :=
        pv_usize_wrapping_add_val platform w 1#usize (by simp; omega)
      unfold multiproof.merged_level_loop at hloop
      rw [loop_step_6_std] at hloop
      obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hloop
      unfold multiproof.merged_level_loop.body at hbody
      rw [if_pos hlt] at hbody
      obtain ⟨i1, hi1eq, h1⟩ := res_bind_eq_ok hbody
      obtain ⟨next, _, h2⟩ := res_bind_eq_ok h1
      obtain ⟨parent, _, h3⟩ := res_bind_eq_ok h2
      have hi1_def : i1 = Std.Usize.wrapping_add i 1#usize := res_lift_eq_ok hi1eq
      subst hi1_def
      by_cases hlt1 : Std.Usize.wrapping_add i 1#usize < n
      · rw [if_pos hlt1] at h3
        obtain ⟨i2, _, h4⟩ := res_bind_eq_ok h3
        by_cases heq : next = i2
        · rw [if_pos heq] at h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨i4, hi4eq, h4⟩ := res_bind_eq_ok h4
          obtain ⟨index1, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨a4, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨w1, hw1eq, h4⟩ := res_bind_eq_ok h4
          have hi4_def : i4 = Std.Usize.wrapping_add i 2#usize := res_lift_eq_ok hi4eq
          have hw1_def : w1 = Std.Usize.wrapping_add w 1#usize := res_lift_eq_ok hw1eq
          subst hi4_def; subst hw1_def
          have hcf : cf = ControlFlow.cont (a4, _, at_, Std.Usize.wrapping_add w 1#usize, Std.Usize.wrapping_add i 2#usize, index1) :=
            (res_ok_inj h4).symm
          rw [hcf] at hcont
          have hstep := ih a4 _ at_ (Std.Usize.wrapping_add w 1#usize) (Std.Usize.wrapping_add i 2#usize) index1
            w' at' idx' nxt' (by omega) (by omega) hcont
          omega
        · rw [if_neg heq] at h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨o, _, h4⟩ := res_bind_eq_ok h4
          cases o with
          | none =>
            have hcf : cf = ControlFlow.done (none, idx, nxt) := (res_ok_inj h4).symm
            rw [hcf] at hcont
            have := (Prod.mk.inj (res_ok_inj hcont)).1
            cases this
          | some sibling =>
            obtain ⟨at1, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨nxt1, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨i5, hi5eq, h4⟩ := res_bind_eq_ok h4
            obtain ⟨a4, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨w1, hw1eq, h4⟩ := res_bind_eq_ok h4
            have hi5_def : i5 = Std.Usize.wrapping_add i 1#usize := res_lift_eq_ok hi5eq
            have hw1_def : w1 = Std.Usize.wrapping_add w 1#usize := res_lift_eq_ok hw1eq
            subst hi5_def; subst hw1_def
            have hcf : cf = ControlFlow.cont (a4, nxt1, at1, Std.Usize.wrapping_add w 1#usize, Std.Usize.wrapping_add i 1#usize, next) :=
              (res_ok_inj h4).symm
            rw [hcf] at hcont
            have hstep := ih a4 nxt1 at1 (Std.Usize.wrapping_add w 1#usize) (Std.Usize.wrapping_add i 1#usize) next
              w' at' idx' nxt' (by omega) (by omega) hcont
            omega
      · rw [if_neg hlt1] at h3
        obtain ⟨_, _, h4⟩ := res_bind_eq_ok h3
        obtain ⟨o, _, h4⟩ := res_bind_eq_ok h4
        cases o with
        | none =>
          have hcf : cf = ControlFlow.done (none, idx, nxt) := (res_ok_inj h4).symm
          rw [hcf] at hcont
          have := (Prod.mk.inj (res_ok_inj hcont)).1
          cases this
        | some sibling =>
          obtain ⟨at1, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨nxt1, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨i4, hi4eq, h4⟩ := res_bind_eq_ok h4
          obtain ⟨a4, _, h4⟩ := res_bind_eq_ok h4
          obtain ⟨w1, hw1eq, h4⟩ := res_bind_eq_ok h4
          have hi4_def : i4 = Std.Usize.wrapping_add i 1#usize := res_lift_eq_ok hi4eq
          have hw1_def : w1 = Std.Usize.wrapping_add w 1#usize := res_lift_eq_ok hw1eq
          subst hi4_def; subst hw1_def
          have hcf : cf = ControlFlow.cont (a4, nxt1, at1, Std.Usize.wrapping_add w 1#usize, Std.Usize.wrapping_add i 1#usize, next) :=
            (res_ok_inj h4).symm
          rw [hcf] at hcont
          have hstep := ih a4 nxt1 at1 (Std.Usize.wrapping_add w 1#usize) (Std.Usize.wrapping_add i 1#usize) next
            w' at' idx' nxt' (by omega) (by omega) hcont
          omega
    · unfold multiproof.merged_level_loop at hloop
      rw [loop_step_6_std, merged_level_body_ge Asm.oracleDigest H cur n slot tag sep idx nxt at_ w i index hlt, bind_ok] at hloop
      have hinj := res_ok_inj hloop
      have hweq : w' = w := (Prod.mk.inj (Option.some.inj (Prod.mk.inj hinj).1)).1.symm
      subst hweq
      omega

theorem merged_level_w_le (platform : I1.PlatformWord64)
    (H : Hash) (idx : Array U32 22#usize)
    (cur nxt : Array (Array U8 32#usize) 22#usize) (n : Usize) (hn : n.val ≤ 22)
    (slot : Slice U8) (at_ : Usize)
    (res : MergedLevelOut)
    (hok : multiproof.merged_level Asm.oracleDigest H idx cur nxt n slot at_ = ok res) :
    ∀ w' at', res.1 = some (w', at') → w'.val ≤ n.val := by
  rcases res with ⟨o, idx', nxt'⟩
  intro w' at' ho
  dsimp only at ho
  subst ho
  unfold multiproof.merged_level at hok
  obtain ⟨index, _, hloop⟩ := res_bind_eq_ok hok
  have h0 := merged_level_loop_w_le platform H cur n hn slot
    (Array.make 1#usize [multiproof.BINARY_NODE_TAG])
    (Array.make 1#usize [multiproof.BINARY_NODE_SEP])
    n.val idx nxt at_ 0#usize 0#usize index w' at' idx' nxt'
    (by simp) (by simp; omega) hloop
  simpa using h0

/-- Query bound for `multiproof.merged_level_loop`: at most `rem` queries whenever
`n.val ≤ 22` and `n.val - i.val ≤ rem`. -/
theorem merged_level_loop_ob (platform : I1.PlatformWord64)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize) (hn : n.val ≤ 22)
    (slot : Slice U8) (tag sep : Array U8 1#usize) :
    ∀ (rem : Nat) (idx : Array U32 22#usize) (nxt : Array (Array U8 32#usize) 22#usize)
      (at_ w i : Usize) (index : U32),
      n.val - i.val ≤ rem →
      OracleBoundedRes (idLift MergedLevelOut)
        (fun H => multiproof.merged_level_loop Asm.oracleDigest H idx cur nxt n slot at_ tag sep w i index)
        rem := by
  intro rem
  induction rem with
  | zero =>
    intro idx nxt at_ w i index hrem
    have hge : ¬ (i < n) := by
      intro hlt; have : i.val < n.val := hlt; omega
    refine obRes_congr (fun H => ?_) (obRes_const (ok (some (w, at_), idx, nxt)))
    unfold multiproof.merged_level_loop
    rw [loop_step_6_std, merged_level_body_ge Asm.oracleDigest H cur n slot tag sep idx nxt at_ w i index hge, bind_ok]
  | succ m ih =>
    intro idx nxt at_ w i index hrem
    by_cases hlt : i < n
    · have hiv : i.val < n.val := hlt
      have hi1_val : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        pv_usize_wrapping_add_val platform i 1#usize (by simp; omega)
      have hi2_val : (Std.Usize.wrapping_add i 2#usize).val = i.val + 2 :=
        pv_usize_wrapping_add_val platform i 2#usize (by simp; omega)
      -- First prove the single body step is bounded by 1 query AND preserves `i'.val ≥ i.val + 1`
      have hbody_ob :
          OracleBoundedRes (idLift (ControlFlow (Array U32 22#usize × Array (Array U8 32#usize) 22#usize ×
              Usize × Usize × Usize × U32) MergedLevelOut))
            (fun H => multiproof.merged_level_loop.body Asm.oracleDigest H cur n slot tag sep idx nxt at_ w i index) 1 := by
        unfold multiproof.merged_level_loop.body
        apply obRes_ite
        · intro _
          apply obRes_bind_const; intro i1
          apply obRes_bind_const; intro next
          apply obRes_bind_const; intro parent
          apply obRes_ite <;> intro _
          · apply obRes_bind_const; intro i2
            apply obRes_ite <;> intro _
            · repeat (apply obRes_bind_const; intro _)
              refine obRes_bind_id_sub (obRes_digest_into _ _) (by decide) fun a3 => ?_
              exact obRes_const _
            · apply obRes_bind_const; intro _
              apply obRes_bind_const; intro o
              cases o with
              | none => exact obRes_mono (obRes_const _) (Nat.zero_le _)
              | some sibling =>
                apply obRes_bind_const; intro at1
                apply obRes_bind_const; intro i4
                refine obRes_bind_id_sub (B1 := 1) (?_ : OracleBoundedRes (idLift _) _ 1) (by decide) fun nxt1 => ?_
                · apply obRes_ite <;> intro _
                  · repeat (apply obRes_bind_const; intro _)
                    refine obRes_bind_id_sub (obRes_digest_into _ _) (by decide) fun a2 => ?_
                    exact obRes_const _
                  · repeat (apply obRes_bind_const; intro _)
                    refine obRes_bind_id_sub (obRes_digest_into _ _) (by decide) fun a2 => ?_
                    exact obRes_const _
                · exact obRes_const _
          · apply obRes_bind_const; intro _
            apply obRes_bind_const; intro o
            cases o with
            | none => exact obRes_mono (obRes_const _) (Nat.zero_le _)
            | some sibling =>
              apply obRes_bind_const; intro at1
              apply obRes_bind_const; intro i3
              refine obRes_bind_id_sub (B1 := 1) (?_ : OracleBoundedRes (idLift _) _ 1) (by decide) fun nxt1 => ?_
              · apply obRes_ite <;> intro _
                · repeat (apply obRes_bind_const; intro _)
                  refine obRes_bind_id_sub (obRes_digest_into _ _) (by decide) fun a2 => ?_
                  exact obRes_const _
                · repeat (apply obRes_bind_const; intro _)
                  refine obRes_bind_id_sub (obRes_digest_into _ _) (by decide) fun a2 => ?_
                  exact obRes_const _
              · exact obRes_const _
        · intro hnot; exact False.elim (hnot hlt)
      have hbody_post : ∀ H cf,
          multiproof.merged_level_loop.body Asm.oracleDigest H cur n slot tag sep idx nxt at_ w i index = ok cf →
          match cf with
          | .done _ => True
          | .cont (_, _, _, _, i', _) => n.val - i'.val ≤ m := by
        intro H cf hbody
        unfold multiproof.merged_level_loop.body at hbody
        rw [if_pos hlt] at hbody
        obtain ⟨i1, hi1eq, h1⟩ := res_bind_eq_ok hbody
        obtain ⟨next, _, h2⟩ := res_bind_eq_ok h1
        obtain ⟨parent, _, h3⟩ := res_bind_eq_ok h2
        have hi1_def : i1 = Std.Usize.wrapping_add i 1#usize := res_lift_eq_ok hi1eq
        subst hi1_def
        by_cases hlt1 : Std.Usize.wrapping_add i 1#usize < n
        · rw [if_pos hlt1] at h3
          obtain ⟨i2, _, h4⟩ := res_bind_eq_ok h3
          by_cases heq : next = i2
          · rw [if_pos heq] at h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨i4, hi4eq, h4⟩ := res_bind_eq_ok h4
            obtain ⟨index1, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨a4, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨w1, _, h4⟩ := res_bind_eq_ok h4
            have hi4_def : i4 = Std.Usize.wrapping_add i 2#usize := res_lift_eq_ok hi4eq
            subst hi4_def
            have hcf := (res_ok_inj h4).symm
            rw [hcf]; dsimp only; omega
          · rw [if_neg heq] at h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨o, _, h4⟩ := res_bind_eq_ok h4
            cases o with
            | none => rw [(res_ok_inj h4).symm]; trivial
            | some sibling =>
              obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
              obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
              obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
              obtain ⟨i5, hi5eq, h4⟩ := res_bind_eq_ok h4
              obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
              obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
              have hi5_def : i5 = Std.Usize.wrapping_add i 1#usize := res_lift_eq_ok hi5eq
              subst hi5_def
              rw [(res_ok_inj h4).symm]; dsimp only; omega
        · rw [if_neg hlt1] at h3
          obtain ⟨_, _, h4⟩ := res_bind_eq_ok h3
          obtain ⟨o, _, h4⟩ := res_bind_eq_ok h4
          cases o with
          | none => rw [(res_ok_inj h4).symm]; trivial
          | some sibling =>
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨i4, hi4eq, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            obtain ⟨_, _, h4⟩ := res_bind_eq_ok h4
            have hi4_def : i4 = Std.Usize.wrapping_add i 1#usize := res_lift_eq_ok hi4eq
            subst hi4_def
            rw [(res_ok_inj h4).symm]; dsimp only; omega
      refine obRes_congr (fun H => by
        unfold multiproof.merged_level_loop; rw [loop_step_6_std]) ?_
      refine obRes_bind_id_sub_post hbody_ob hbody_post (by omega) fun cf hcf => ?_
      cases cf with
      | done r => exact obRes_mono (obRes_const (ok r)) (Nat.zero_le _)
      | cont tup =>
        rcases tup with ⟨idx1, nxt1, at1, w1, i1, index1⟩
        exact obRes_mono (ih idx1 nxt1 at1 w1 i1 index1 hcf) (by omega)
    · refine obRes_congr (fun H => ?_) (obRes_mono (obRes_const (ok (some (w, at_), idx, nxt))) (Nat.zero_le _))
      unfold multiproof.merged_level_loop
      rw [loop_step_6_std, merged_level_body_ge Asm.oracleDigest H cur n slot tag sep idx nxt at_ w i index hlt, bind_ok]

theorem merged_level_ob (platform : I1.PlatformWord64)
    (idx : Array U32 22#usize) (cur nxt : Array (Array U8 32#usize) 22#usize)
    (n : Usize) (hn : n.val ≤ 22) (slot : Slice U8) (at_ : Usize) :
    OracleBoundedRes (idLift MergedLevelOut)
      (fun H => multiproof.merged_level Asm.oracleDigest H idx cur nxt n slot at_) 22 := by
  unfold multiproof.merged_level
  apply obRes_bind_const; intro index
  exact obRes_mono (merged_level_loop_ob platform cur n hn slot _ _ 22 idx nxt at_ 0#usize 0#usize index (by simp; omega)) (Nat.le_refl _)

/-! ## 5. `verify_counting_merged` (`≤ 396`), `merged_tree` (`≤ 418`), `merged_merkle` (`≤ 1,254`) -/

abbrev VerifyMergedLoopOut :=
  Array U32 22#usize × Array (Array U8 32#usize) 22#usize × Usize × Usize × Bool

theorem verify_counting_merged_loop_ob (platform : I1.PlatformWord64) (slot : Slice U8) :
    ∀ (rem : Nat) (idx : Array U32 22#usize) (val : Array (Array U8 32#usize) 22#usize)
      (n : Usize) (other : Array (Array U8 32#usize) 22#usize)
      (at_ : Usize) (short : Bool) (pair : I32),
      0 ≤ pair.val →
      pair.val + (rem : Int) = 9 →
      n.val ≤ 22 →
      OracleBoundedRes (idLift VerifyMergedLoopOut)
        (fun H => multiproof.verify_counting_merged_loop Asm.oracleDigest H idx val n slot other at_ short pair)
        (44 * rem) := by
  intro rem
  induction rem with
  | zero =>
    intro idx val n other at_ short pair hlo hsum hn
    have hge : ¬ (pair < 9#i32) := by
      intro hlt
      have h1 : pair.val < (9#i32).val := hlt
      have h9 : (9#i32).val = 9 := by decide
      omega
    refine obRes_congr (fun H => ?_) (obRes_const (ok (idx, val, n, at_, short)))
    unfold multiproof.verify_counting_merged_loop
    rw [loop_step_7_std]
    unfold multiproof.verify_counting_merged_loop.body
    rw [if_neg hge, bind_ok]
  | succ m ih =>
    intro idx val n other at_ short pair hlo hsum hn
    have h9 : (9#i32).val = 9 := by decide
    have hlt : pair < 9#i32 := by
      show pair.val < (9#i32).val; omega
    have hpair1_val : (Std.I32.wrapping_add pair 1#i32).val = pair.val + 1 :=
      pv_i32_wrapping_add_one_val pair hlo (by omega)
    have hbody_ob :
        OracleBoundedRes (idLift (ControlFlow (Array U32 22#usize × Array (Array U8 32#usize) 22#usize ×
            Usize × Array (Array U8 32#usize) 22#usize × Usize × Bool × I32) VerifyMergedLoopOut))
          (fun H => multiproof.verify_counting_merged_loop.body Asm.oracleDigest H slot idx val n other at_ short pair) 44 := by
      unfold multiproof.verify_counting_merged_loop.body
      apply obRes_ite
      · intro _
        apply obRes_ite
        · intro _; exact obRes_mono (obRes_const _) (Nat.zero_le _)
        · intro _
          refine obRes_bind_id_sub_post (merged_level_ob platform idx val other n hn slot at_)
            (merged_level_w_le platform · idx val other n hn slot at_) (by decide) fun res1 hres1 => ?_
          rcases res1 with ⟨o, idx1, other1⟩
          refine obRes_bind_id_sub (B1 := 22) (?_ : OracleBoundedRes (idLift _) _ 22) (by decide) fun res2 => ?_
          · cases o with
            | none => exact obRes_mono (obRes_const _) (Nat.zero_le _)
            | some p =>
              rcases p with ⟨w, a⟩
              have hw : w.val ≤ 22 := (hres1 w a rfl).trans hn
              refine obRes_bind_id_sub (merged_level_ob platform idx1 other1 val w hw slot a) (by decide) fun res3 => ?_
              exact obRes_const _
          · exact obRes_const _
      · intro hnot; exact False.elim (hnot hlt)
    have hbody_post : ∀ H cf,
        multiproof.verify_counting_merged_loop.body Asm.oracleDigest H slot idx val n other at_ short pair = ok cf →
        match cf with
        | .done _ => True
        | .cont (_, _, n', _, _, _, pair') => pair' = Std.I32.wrapping_add pair 1#i32 ∧ n'.val ≤ 22 := by
      intro H cf hbody
      unfold multiproof.verify_counting_merged_loop.body at hbody
      rw [if_pos hlt] at hbody
      cases short with
      | true =>
        rw [if_pos rfl] at hbody
        rw [(res_ok_inj hbody).symm]; trivial
      | false =>
        rw [if_neg Bool.false_ne_true] at hbody
        obtain ⟨⟨o, idx1, other1⟩, hml1, h1⟩ := res_bind_eq_ok hbody
        have hw1 := merged_level_w_le platform H idx val other n hn slot at_ (o, idx1, other1) hml1
        obtain ⟨⟨idx2, val1, n1, at1, short1⟩, hmid, h2⟩ := res_bind_eq_ok h1
        have hn1 : n1.val ≤ 22 := by
          cases o with
          | none =>
            have hinj := res_ok_inj hmid
            have hneq : n1 = n := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hinj).2).2).1.symm
            rw [hneq]; exact hn
          | some p =>
            rcases p with ⟨w, a⟩
            have hw : w.val ≤ 22 := (hw1 w a rfl).trans hn
            obtain ⟨⟨o1, idx3, val2⟩, hml2, h3⟩ := res_bind_eq_ok hmid
            have hw2 := merged_level_w_le platform H idx1 other1 val w hw slot a (o1, idx3, val2) hml2
            obtain ⟨⟨i_out, i1_out, b_out⟩, ho1, h4⟩ := res_bind_eq_ok h3
            have hneq : n1 = i_out := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (res_ok_inj h4)).2).2).1.symm
            rw [hneq]
            cases o1 with
            | none =>
              have := (Prod.mk.inj (res_ok_inj ho1)).1.symm
              rw [this]; exact hn
            | some p1 =>
              rcases p1 with ⟨w2, a2⟩
              have := (Prod.mk.inj (res_ok_inj ho1)).1.symm
              rw [this]
              exact (hw2 w2 a2 rfl).trans hw
        obtain ⟨pair1, hp1, h3⟩ := res_bind_eq_ok h2
        have hp1_eq : pair1 = Std.I32.wrapping_add pair 1#i32 := res_lift_eq_ok hp1
        rw [(res_ok_inj h3).symm]
        exact ⟨hp1_eq, hn1⟩
    refine obRes_congr (fun H => by
      unfold multiproof.verify_counting_merged_loop; rw [loop_step_7_std]) ?_
    refine obRes_bind_id_sub_post hbody_ob hbody_post (by omega) fun cf hcf => ?_
    cases cf with
    | done r => exact obRes_mono (obRes_const (ok r)) (Nat.zero_le _)
    | cont tup =>
      rcases tup with ⟨idx1, val1, n1, other1, at1, short1, pair1⟩
      rcases hcf with ⟨hp1, hn1⟩
      subst hp1
      exact obRes_mono (ih idx1 val1 n1 other1 at1 short1 (Std.I32.wrapping_add pair 1#i32)
        (by omega) (by omega) hn1) (by omega)

theorem verify_counting_merged_ob (platform : I1.PlatformWord64)
    (root : Array U8 32#usize) (idx : Array U32 22#usize)
    (val : Array (Array U8 32#usize) 22#usize) (n : Usize) (slot : Slice U8) :
    OracleBoundedRes (idLift (multiproof.Counted × Array U32 22#usize × Array (Array U8 32#usize) 22#usize))
      (fun H => multiproof.verify_counting_merged Asm.oracleDigest H root idx val n slot) 396 := by
  unfold multiproof.verify_counting_merged
  apply obRes_ite
  · intro _; exact obRes_mono (obRes_const _) (Nat.zero_le _)
  · intro _
    apply obRes_ite
    · intro _; exact obRes_mono (obRes_const _) (Nat.zero_le _)
    · intro hle
      have hn : n.val ≤ 22 := by
        have hmax : multiproof.MAX_MERGED.val = 22 := by unfold multiproof.MAX_MERGED; simp
        have hnotgt : ¬ (multiproof.MAX_MERGED.val < n.val) := hle
        omega
      apply obRes_bind_const; intro _
      apply obRes_bind_const; intro b
      apply obRes_ite
      · intro _
        dsimp +zeta +zetaHave only
        refine obRes_bind_id_sub (verify_counting_merged_loop_ob platform slot 9 idx val n _ 0#usize false 0#i32
          (by decide) (by decide) hn) (by decide) fun res => ?_
        exact obRes_const _
      · intro _; exact obRes_mono (obRes_const _) (Nat.zero_le _)

theorem merged_tree_loop_body_none {H : Type} (dg : aspis_core.digest.Digest32 H)
    (proof : Slice U8) (root : Array U8 32#usize) (tree : Usize) (hash : H)
    (iter : core.slice.iter.Iter U64) (hge : iter.slice.len.val ≤ iter.i)
    (idx : Array U32 22#usize) (val : Array (Array U8 32#usize) 22#usize) (d : Usize) :
    verifier.candidate.one_tx.merged_tree_loop.body dg proof root tree hash iter idx val d =
      (do
        let i ← verifier.candidate.one_tx.format.slot_offset tree
        let i1 ← Aeneas.Std.lift (Std.Usize.wrapping_add tree 1#usize)
        let i2 ← verifier.candidate.one_tx.format.slot_offset i1
        let nodes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
          { start := i, «end» := i2 }
        let cv ← multiproof.verify_counting_merged dg hash root idx val d nodes
        let r ← verifier.candidate.merkle_verdict cv.1 nodes
        ok (ControlFlow.done r)) := by
  unfold verifier.candidate.one_tx.merged_tree_loop.body
  rw [pv_slice_iter_next_ge iter hge, bind_ok]
  refine res_bind_congr_ok' _ fun _ _ => ?_
  refine res_bind_congr_ok' _ fun _ _ => ?_
  refine res_bind_congr_ok' _ fun _ _ => ?_
  refine res_bind_congr_ok' _ fun _ _ => ?_
  refine res_bind_congr_ok' _ fun cv _ => ?_
  rcases cv with ⟨c0, _, _⟩
  rfl

theorem merged_tree_loop_ob (platform : I1.PlatformWord64)
    (proof : Slice U8) (root : Array U8 32#usize) (tree : Usize) :
    ∀ (rem : Nat) (iter : core.slice.iter.Iter U64)
      (idx : Array U32 22#usize) (val : Array (Array U8 32#usize) 22#usize) (d : Usize),
      iter.slice.len.val - iter.i ≤ rem →
      OracleBoundedRes (idLift (core.result.Result Unit verifier.Error))
        (fun H => verifier.candidate.one_tx.merged_tree_loop Asm.oracleDigest iter proof root tree H idx val d)
        (rem + 396) := by
  intro rem
  induction rem with
  | zero =>
    intro iter idx val d hrem
    have hge : iter.slice.len.val ≤ iter.i := by omega
    have hbase : OracleBoundedRes (idLift (core.result.Result Unit verifier.Error))
        (fun H => do
          let i ← verifier.candidate.one_tx.format.slot_offset tree
          let i1 ← Aeneas.Std.lift (Std.Usize.wrapping_add tree 1#usize)
          let i2 ← verifier.candidate.one_tx.format.slot_offset i1
          let nodes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
            { start := i, «end» := i2 }
          let cv ← multiproof.verify_counting_merged Asm.oracleDigest H root idx val d nodes
          verifier.candidate.merkle_verdict cv.1 nodes) 396 := by
      apply obRes_bind_const; intro _
      apply obRes_bind_const; intro _
      apply obRes_bind_const; intro _
      apply obRes_bind_const; intro nodes
      refine obRes_bind_id_sub (verify_counting_merged_ob platform root idx val d nodes) (by decide) fun res => ?_
      exact obRes_const _
    refine obRes_congr (fun H => ?_) (obRes_mono hbase (by omega))
    unfold verifier.candidate.one_tx.merged_tree_loop
    rw [loop_step_4, merged_tree_loop_body_none Asm.oracleDigest proof root tree H iter hge idx val d]
    simp only [std_bind_assoc, bind_ok, res_bind_ok_right]
  | succ m ih =>
    intro iter idx val d hrem
    by_cases hlt : iter.i < iter.slice.len.val
    · obtain ⟨key, hnext⟩ := pv_slice_iter_next_lt iter hlt
      let iter1 : core.slice.iter.Iter U64 := { iter with i := iter.i + 1 }
      have hbody_ob :
          OracleBoundedRes (idLift (ControlFlow (core.slice.iter.Iter U64 × Array U32 22#usize ×
              Array (Array U8 32#usize) 22#usize × Usize) (core.result.Result Unit verifier.Error)))
            (fun H => verifier.candidate.one_tx.merged_tree_loop.body Asm.oracleDigest proof root tree H iter idx val d) 1 := by
        refine obRes_congr (fun H => by
          unfold verifier.candidate.one_tx.merged_tree_loop.body
          rw [hnext, bind_ok]) ?_
        apply obRes_bind_const; intro _
        apply obRes_bind_const; intro _
        apply obRes_bind_const; intro _
        apply obRes_bind_const; intro _
        apply obRes_bind_const; intro s
        refine obRes_bind_id_sub (batch_leaf_ob tree s) (by decide) fun leaf => ?_
        exact obRes_const _
      have hbody_post : ∀ H cf,
          verifier.candidate.one_tx.merged_tree_loop.body Asm.oracleDigest proof root tree H iter idx val d = ok cf →
          match cf with
          | .done _ => True
          | .cont (iter', _, _, _) => iter' = iter1 := by
        intro H cf hbody
        unfold verifier.candidate.one_tx.merged_tree_loop.body at hbody
        rw [hnext, bind_ok] at hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨index, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        by_cases hd : d > 0#usize
        · rw [if_pos hd] at hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨i4, _, hbody⟩ := res_bind_eq_ok hbody
          by_cases heq : i4 = index
          · rw [if_pos heq] at hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨b, _, hbody⟩ := res_bind_eq_ok hbody
            cases b with
            | true => rw [if_pos rfl] at hbody; rw [(res_ok_inj hbody).symm]; trivial
            | false => rw [if_neg Bool.false_ne_true] at hbody; rw [(res_ok_inj hbody).symm]
          · rw [if_neg heq] at hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            rw [(res_ok_inj hbody).symm]
        · rw [if_neg hd] at hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          rw [(res_ok_inj hbody).symm]
      refine obRes_congr (fun H => by
        unfold verifier.candidate.one_tx.merged_tree_loop; rw [loop_step_4]) ?_
      refine obRes_bind_id_sub_post hbody_ob hbody_post (by omega) fun cf hcf => ?_
      cases cf with
      | done r => exact obRes_mono (obRes_const (ok r)) (Nat.zero_le _)
      | cont tup =>
        rcases tup with ⟨iter', idx', val', d'⟩
        subst hcf
        exact obRes_mono (ih iter1 idx' val' d' (by dsimp [iter1]; omega)) (by omega)
    · have hge : iter.slice.len.val ≤ iter.i := by omega
      exact obRes_mono (ih iter idx val d (by omega)) (by omega)

theorem merged_tree_ob (platform : I1.PlatformWord64)
    (proof : Slice U8) (keys : Array U64 22#usize) (root : Array U8 32#usize) (tree : Usize) :
    OracleBoundedRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.merged_tree Asm.oracleDigest proof keys root tree H) 418 := by
  unfold verifier.candidate.one_tx.merged_tree
  dsimp +zeta +zetaHave only
  unfold SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  have hlen : (Slice.from keys.val (by scalar_tac)).len.val = 22 := by
    have hkv : keys.val.length = 22 := by simp
    simp [Slice.len, hkv]
  exact obRes_mono (merged_tree_loop_ob platform proof root tree 22
    ⟨Slice.from keys.val (by scalar_tac), 0⟩ _ _ 0#usize (by simp [hlen])) (by decide)

theorem merged_merkle_ob (platform : I1.PlatformWord64)
    (proof : Slice U8) (p : verifier.Prepared) (folded_root : Array U8 32#usize) :
    OracleBoundedRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.merged_merkle Asm.oracleDigest proof p folded_root H) 1254 := by
  unfold verifier.candidate.one_tx.merged_merkle
  apply obRes_bind_const; intro keys
  apply obRes_bind_const; intro a
  refine obRes_bind_id_sub (merged_tree_ob platform proof keys a 0#usize) (by decide) fun r => ?_
  apply obRes_bind_const; intro cf
  cases cf with
  | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
  | Continue _ =>
    apply obRes_bind_const; intro a1
    refine obRes_bind_id_sub (merged_tree_ob platform proof keys a1 1#usize) (by decide) fun r1 => ?_
    apply obRes_bind_const; intro cf1
    cases cf1 with
    | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
    | Continue _ =>
      apply obRes_bind_const; intro keys1
      exact obRes_mono (merged_tree_ob platform proof keys1 folded_root 2#usize) (by decide)

/-! ## 6. `one_tx::verify_unobserved` (`≤ 1,390`) and `pubFinishBytesWith` (`≤ 1,526`) -/

theorem verify_hooked_ob (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    OracleBoundedRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.verify_hooked Asm.oracleDigest pub proof H hook) 1390 := by
  unfold verifier.candidate.one_tx.verify_hooked
  apply obRes_bind_const; intro r
  apply obRes_bind_const; intro cf
  cases cf with
  | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
  | Continue _ =>
    apply obRes_bind_const; intro r1
    apply obRes_bind_const; intro cf1
    cases cf1 with
    | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
    | Continue _ =>
      apply obRes_bind_const; intro _
      dsimp +zeta +zetaHave only
      refine obRes_bind_id_sub (prepare_packed_ob platform pub proof hook _) (by decide) fun pr2 => ?_
      rcases pr2 with ⟨r2, g1⟩
      apply obRes_bind_const; intro cf2
      cases cf2 with
      | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
      | Continue val =>
        apply obRes_bind_const; intro _
        apply obRes_bind_const; intro r3
        apply obRes_bind_const; intro cf3
        cases cf3 with
        | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
        | Continue val1 =>
          apply obRes_bind_const; intro _
          apply obRes_bind_const; intro _
          apply obRes_bind_const; intro openings
          apply obRes_bind_const; intro r4
          apply obRes_bind_const; intro cf4
          cases cf4 with
          | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
          | Continue val2 =>
            apply obRes_bind_const; intro b
            apply obRes_ite
            · intro _; exact obRes_mono (obRes_const _) (Nat.zero_le _)
            · intro _
              apply obRes_bind_const; intro r5
              apply obRes_bind_const; intro cf5
              cases cf5 with
              | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
              | Continue v =>
                apply obRes_bind_const; intro _
                apply obRes_bind_const; intro r6
                apply obRes_bind_const; intro cf6
                cases cf6 with
                | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
                | Continue val3 =>
                  apply obRes_bind_const; intro _
                  apply obRes_bind_const; intro r7
                  apply obRes_bind_const; intro cf7
                  cases cf7 with
                  | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
                  | Continue val4 =>
                    apply obRes_bind_const; intro _
                    apply obRes_bind_const; intro _
                    apply obRes_bind_const; intro s
                    refine obRes_bind_id_sub (final_sumcheck_checks_ob platform val v.final_message val4 val2.rhs2 val1 s hook)
                      (by decide) fun r8 => ?_
                    apply obRes_bind_const; intro cf8
                    cases cf8 with
                    | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
                    | Continue _ =>
                      apply obRes_bind_const; intro _
                      apply obRes_bind_const; intro _
                      apply obRes_bind_const; intro _
                      apply obRes_bind_const; intro _
                      apply obRes_bind_const; intro _
                      apply obRes_bind_const; intro folded_root
                      refine obRes_bind_id_sub (merged_merkle_ob platform proof val folded_root)
                        (by decide) fun r10 => ?_
                      exact obRes_const _

/-- Direct theorem on the emitted `client-quick` `verifier.candidate.one_tx.verify_unobserved`:
at most `1,390` oracle queries on every `(pub, proof)` and every oracle `H`. -/
theorem one_tx_verify_unobserved_oracleBounded (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBounded (fun H => verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub proof H) 1390 := by
  rw [← obRes_iff_ob]
  unfold verifier.candidate.one_tx.verify_unobserved
  exact verify_hooked_ob platform pub proof verifier.candidate.one_tx.Hook.NONE

/-- Direct theorem on the emitted `client-quick` `pubFinishBytesWith` (`one_tx::pack` +
`one_tx::verify_unobserved` + `PROOF_BYTES` + 688-byte `frame_for_publication`):
at most `pubFinishQueries = 1,526` oracle queries on every input and every oracle `H`. -/
theorem pubFinishBytes_oracleBounded (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (rawProof : Slice U8) :
    OracleBounded
      (fun H => pubFinishBytesWith Asm.oracleDigest H pub afterstate rawProof)
      pubFinishQueries := by
  rw [← obRes_iff_ob]
  unfold pubFinishBytesWith
  refine obRes_bind_id_sub ((obRes_iff_ob _ _).mpr (one_tx_pack_oracleBounded platform pub rawProof))
    (by decide) fun r => ?_
  cases r with
  | Err e => exact obRes_mono (obRes_const _) (Nat.zero_le _)
  | Ok body =>
    refine obRes_bind_id_sub
      ((obRes_iff_ob _ _).mpr (one_tx_verify_unobserved_oracleBounded platform pub (alloc.vec.Vec.deref body)))
      (by decide) fun r1 => ?_
    exact obRes_const _

/-- Direct query bound for `FixQuick.pubPostProcessWith Asm.oracleDigest`: at most `1,526`
oracle queries on every `(pub, afterstate, coreReply)` and every oracle `H`. -/
theorem pubPostProcess_oracleBounded (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (coreReply : Reply ManySpend.AttSampler.Wire) :
    OracleBounded
      (fun H => pubPostProcessWith Asm.oracleDigest H pub afterstate coreReply)
      pubFinishQueries := by
  cases coreReply with
  | none => exact ob_mono (ob_const none) (Nat.zero_le _)
  | some wk =>
    rcases wk with ⟨⟨x, rawBytes, key⟩, k⟩
    dsimp only [pubPostProcessWith]
    cases bytesToSlice rawBytes with
    | none => exact ob_mono (ob_const none) (Nat.zero_le _)
    | some rawSlice =>
      exact ob_map
        (fun r => (PTOP.R2L.Asm2.extractOk r (fun res => match res with
          | .Ok framed => (some (⟨x, PTOP.R2L.Asm2.vecToBytes framed, key⟩, k) : Reply ManySpend.AttSampler.Wire)
          | .Err _ => none) none : Reply ManySpend.AttSampler.Wire))
        (pubFinishBytes_oracleBounded platform pub afterstate rawSlice)

/-- Extracted `Program Bytes State (Reply Wire)` implementing the emitted `client-quick`
`pubPostProcessWith Asm.oracleDigest` (`one_tx::pack` + `one_tx::verify_unobserved` +
`PROOF_BYTES` + 688-byte `frame_for_publication`), making `≤ 1,526` oracle queries. -/
noncomputable def pubPostProcessProg (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (coreReply : Reply ManySpend.AttSampler.Wire) :
    Program Bytes State (Reply ManySpend.AttSampler.Wire) :=
  Classical.choose (pubPostProcess_oracleBounded platform pub afterstate coreReply)

theorem evalProgram_pubPostProcessProg (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (coreReply : Reply ManySpend.AttSampler.Wire) (H : Hash) :
    evalProgram H (pubPostProcessProg platform pub afterstate coreReply) =
      pubPostProcessWith Asm.oracleDigest H pub afterstate coreReply :=
  (Classical.choose_spec (pubPostProcess_oracleBounded platform pub afterstate coreReply)).1 H

theorem queries_pubPostProcessProg_le (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (coreReply : Reply ManySpend.AttSampler.Wire) (H : Hash) :
    queries H (pubPostProcessProg platform pub afterstate coreReply) ≤ pubFinishQueries :=
  (Classical.choose_spec (pubPostProcess_oracleBounded platform pub afterstate coreReply)).2 H

end PvFinal
