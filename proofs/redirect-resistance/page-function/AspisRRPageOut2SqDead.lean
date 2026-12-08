import AspisRRPageOut2QClass
import AspisRRBlitzLevelWeight

/-!
# AspisRRPageOut2SqDead — Unconditional Deadness of All 188 Squeeze/Advance Queries (`kLive`: 338 → 150)

Every duplex squeeze (`qChallengeInput st = bytes st ++ [0x01]`, 33 bytes) and duplex advance
(`qAdvanceInput st = bytes st ++ [0x02]`, 33 bytes) in `one_tx::pack` (94/136) and
`one_tx::verify_unobserved` (94/1,390) is unconditionally `DeadAddr NodeDec`, via
`AspisRows40.Starts.aspis_squeeze` and `AspisRows40.Starts.aspis_advance`.

This eliminates all 188 `Sq+Adv` queries (160 in rows 0..32 AND 28 in rows 33..39)
unconditionally on every input, lowering the unconditional non-dead count of `one_tx::pack + one_tx::verify_unobserved`
from `338` to `150` (`42` in `pack` + `108` in `verify_unobserved` = `35 + 7 + 66`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut2SqDead

open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L PTOP.R2L.Asm PTOP.R2L.Glue PTOP.R2L.FixQuick PTOP.R2L.Fix32Core
open AspisV8R19.SourceDuplexStep (State bytes)
open AspisRR.RealNativeDead (DeadAddr nodeDec_none_iff)
open AspisRR.RoundKSW4 (NodeDec)
open AspisRRPageOut2QClass (QBytes Hash isNonDead)
open ManySpend.TraceFold (evalProgram)
open ManySpend.FiniteTree (queries)
open core.ops.control_flow (ControlFlow)

/-! ## 1. Unconditional Deadness of `qChallengeInput` and `qAdvanceInput` -/

theorem qChallengeInput_dead (st : State) : DeadAddr NodeDec (qChallengeInput st) := fun T => by
  rw [nodeDec_none_iff]
  unfold AspisRows40.FinalStarts.decFinal
  have h : qChallengeInput st =
      (FS2.Duplex.squeezeA AspisR1.SelectedTranscriptParams.params st).toBytes := by
    rw [FS2.Duplex.squeezeA, FS2.Duplex.Addr.toBytes_ofBytes]
    rfl
  rw [h]
  exact AspisRows40.Starts.aspis_squeeze _ _ _

theorem qAdvanceInput_dead (st : State) : DeadAddr NodeDec (qAdvanceInput st) := fun T => by
  rw [nodeDec_none_iff]
  unfold AspisRows40.FinalStarts.decFinal
  have h : qAdvanceInput st =
      (FS2.Duplex.advanceA AspisR1.SelectedTranscriptParams.params st).toBytes := by
    rw [FS2.Duplex.advanceA, FS2.Duplex.Addr.toBytes_ofBytes]
    rfl
  rw [h]
  exact AspisRows40.Starts.aspis_advance _ _ _

/-! ## 2. Local `OracleBoundedInCountRes` Combinators (with `P := fun _ => True`, `C := isNonDead`) -/

private abbrev AnyQ : QBytes → Prop := fun _ => True

private theorem obicRes_congr {α β : Type} {liftVal : α → Hash → β}
    {f g : Hash → Result β} {B c : Nat} {P C : QBytes → Prop}
    (hfg : ∀ H, f H = g H) (hg : OracleBoundedInCountRes liftVal g B P C c) :
    OracleBoundedInCountRes liftVal f B P C c := by
  rcases hg with ⟨r, hr, heq⟩
  exact ⟨r, hr, fun H => (hfg H).trans (heq H)⟩

private theorem obiRes_to_obicRes_le {α β : Type} {liftVal : α → Hash → β}
    {f : Hash → Result β} {B : Nat} {P C : QBytes → Prop}
    (hf : OracleBoundedInRes liftVal f B P) :
    OracleBoundedInCountRes liftVal f B AnyQ C B := by
  rcases hf with ⟨g, hg, heq⟩
  exact ⟨g, obic_mono (obi_to_obic_le hg) (le_refl _) (fun _ _ => trivial) (fun _ h => h) (le_refl _), heq⟩

private theorem obicRes_ok_lift {α β : Type} (liftVal : α → Hash → β) (a : α) :
    OracleBoundedInCountRes liftVal (fun H => ok (liftVal a H)) 0 AnyQ isNonDead 0 :=
  ⟨fun _ => ok a, obic_const (ok a) AnyQ isNonDead, fun _ => by simp [resMap]⟩

private theorem obicRes_bind_const {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {r : Result α₁} {k : α₁ → Hash → Result β₂} {B c : Nat}
    (hk : ∀ a, OracleBoundedInCountRes lift2 (fun H => k a H) B AnyQ isNonDead c) :
    OracleBoundedInCountRes lift2 (fun H => r >>= fun a => k a H) B AnyQ isNonDead c := by
  have h := obicRes_bind (lift1 := idLift α₁) (obicRes_const r AnyQ isNonDead) hk
  simpa only [Nat.zero_add] using h

private theorem obicRes_bind_sub {α₁ β₁ α₂ β₂ : Type}
    {lift1 : α₁ → Hash → β₁} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result β₁} {k : β₁ → Hash → Result β₂}
    {B1 B c1 c : Nat}
    (hf : OracleBoundedInCountRes lift1 f B1 AnyQ isNonDead c1)
    (hB : B1 ≤ B) (hc : c1 ≤ c)
    (hk : ∀ a, OracleBoundedInCountRes lift2 (fun H => k (lift1 a H) H) (B - B1) AnyQ isNonDead (c - c1)) :
    OracleBoundedInCountRes lift2 (fun H => f H >>= fun b => k b H) B AnyQ isNonDead c := by
  have h := obicRes_bind hf hk
  rw [Nat.add_sub_cancel' hB, Nat.add_sub_cancel' hc] at h
  exact h

private theorem obicRes_bind_id_sub {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result α₁} {k : α₁ → Hash → Result β₂}
    {B1 B c1 c : Nat}
    (hf : OracleBoundedInCountRes (idLift α₁) f B1 AnyQ isNonDead c1)
    (hB : B1 ≤ B) (hc : c1 ≤ c)
    (hk : ∀ a, OracleBoundedInCountRes lift2 (fun H => k a H) (B - B1) AnyQ isNonDead (c - c1)) :
    OracleBoundedInCountRes lift2 (fun H => f H >>= fun a => k a H) B AnyQ isNonDead c := by
  have h := obicRes_bind hf hk
  rw [Nat.add_sub_cancel' hB, Nat.add_sub_cancel' hc] at h
  exact h

private theorem obicRes_ite {α β : Type} {liftVal : α → Hash → β}
    {p : Prop} [Decidable p] {f g : Hash → Result β} {B c : Nat}
    (hf : p → OracleBoundedInCountRes liftVal f B AnyQ isNonDead c)
    (hg : ¬ p → OracleBoundedInCountRes liftVal g B AnyQ isNonDead c) :
    OracleBoundedInCountRes liftVal (fun H => if p then f H else g H) B AnyQ isNonDead c := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using hf hp
  · simpa only [hp, ↓reduceIte] using hg hp

private theorem flatMap_parts_2_sq (a b : Slice U8) :
    (Array.to_slice (Array.make 2#usize [a, b])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) =
    a.val.map Asm.sourceByte ++ b.val.map Asm.sourceByte := by
  simp [Array.to_slice, Array.make, List.flatMap]

private theorem flatMap_squeeze_eq_sq (a : Array U8 32#usize) :
    (Array.to_slice (Array.make 2#usize
      [Array.to_slice a, Array.to_slice (Array.make 1#usize [1#u8])])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) = qChallengeInput (toState a) := by
  rw [flatMap_parts_2_sq]
  have ha : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
  have h1 : (Array.to_slice (Array.make 1#usize [1#u8])).val.map Asm.sourceByte = [(1 : Fin 256)] := by
    simp [Array.to_slice, Array.make, Asm.sourceByte]
  rw [ha, array32_map_sourceByte_eq_bytes, h1]
  rfl

private theorem flatMap_advance_eq_sq (a : Array U8 32#usize) :
    (Array.to_slice (Array.make 2#usize
      [Array.to_slice a, Array.to_slice (Array.make 1#usize [2#u8])])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) = qAdvanceInput (toState a) := by
  rw [flatMap_parts_2_sq]
  have ha : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
  have h2 : (Array.to_slice (Array.make 1#usize [2#u8])).val.map Asm.sourceByte = [(2 : Fin 256)] := by
    simp [Array.to_slice, Array.make, Asm.sourceByte]
  rw [ha, array32_map_sourceByte_eq_bytes, h2]
  rfl

private theorem obicRes_bind_squeeze_dead {α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    (st : Array U8 32#usize) (k : Array U8 32#usize → Hash → Result β₂)
    {B c : Nat} (hB : 1 ≤ B)
    (hk : ∀ a, OracleBoundedInCountRes lift2 (fun H => k a H) (B - 1) AnyQ isNonDead c) :
    OracleBoundedInCountRes lift2
      (fun H => do
        let s ← Aeneas.Std.lift (Array.to_slice st)
        let s1 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [1#u8]))
        let s2 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s, s1]))
        let a ← Asm.oracleDigest.digest H s2
        k a H) B AnyQ isNonDead c := by
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
  simp only [← bind_tc_eq]
  have hdig : OracleBoundedInCountRes (idLift (Array U8 32#usize))
      (fun H => Asm.oracleDigest.digest H
        (Array.to_slice (Array.make 2#usize [Array.to_slice st, Array.to_slice (Array.make 1#usize [1#u8])])))
      1 AnyQ isNonDead 0 := by
    refine obicRes_digest (P := AnyQ) (C := isNonDead) _ trivial ?_
    rw [flatMap_squeeze_eq_sq]
    have hnd : ¬ isNonDead (qChallengeInput (toState st)) := fun h => h (qChallengeInput_dead (toState st))
    simp [hnd]
  exact obicRes_bind_id_sub hdig hB (Nat.zero_le c) (by simpa only [Nat.sub_zero] using hk)

private theorem obicRes_bind_advance_dead {α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    (st : Array U8 32#usize) (k : Array U8 32#usize → Hash → Result β₂)
    {B c : Nat} (hB : 1 ≤ B)
    (hk : ∀ a, OracleBoundedInCountRes lift2 (fun H => k a H) (B - 1) AnyQ isNonDead c) :
    OracleBoundedInCountRes lift2
      (fun H => do
        let s ← Aeneas.Std.lift (Array.to_slice st)
        let s1 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [2#u8]))
        let s2 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s, s1]))
        let a ← Asm.oracleDigest.digest H s2
        k a H) B AnyQ isNonDead c := by
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
  simp only [← bind_tc_eq]
  have hdig : OracleBoundedInCountRes (idLift (Array U8 32#usize))
      (fun H => Asm.oracleDigest.digest H
        (Array.to_slice (Array.make 2#usize [Array.to_slice st, Array.to_slice (Array.make 1#usize [2#u8])])))
      1 AnyQ isNonDead 0 := by
    refine obicRes_digest (P := AnyQ) (C := isNonDead) _ trivial ?_
    rw [flatMap_advance_eq_sq]
    have hnd : ¬ isNonDead (qAdvanceInput (toState st)) := fun h => h (qAdvanceInput_dead (toState st))
    simp [hnd]
  exact obicRes_bind_id_sub hdig hB (Nat.zero_le c) (by simpa only [Nat.sub_zero] using hk)

private theorem obicRes_digest_le_one (parts : Slice (Slice U8)) :
    OracleBoundedInCountRes (idLift (Array U8 32#usize))
      (fun H => Asm.oracleDigest.digest H parts) 1 AnyQ isNonDead 1 :=
  obicRes_digest (P := AnyQ) (C := isNonDead) parts trivial (by split_ifs <;> decide)

/-! ## 3. Opening Transcript (`Transcript.*`): 1 non-dead per row -/

theorem transcript_block_obic_nonDead (st : TrData) (row : U8) (payload : Slice U8) :
    OracleBoundedInCountRes (liftTrPair (Array U8 32#usize))
      (fun H => transcript.Transcript.block Asm.oracleDigest (liftTr st H) row payload) 3 AnyQ isNonDead 1 := by
  unfold transcript.Transcript.block
  refine obicRes_bind_sub (obiRes_to_obicRes_le (transcript_absorb_obi st row payload))
    (by decide) (by decide) fun st1 => ?_
  dsimp only [liftTr]
  refine obicRes_bind_squeeze_dead st1 _ (by decide) fun blk => ?_
  refine obicRes_bind_advance_dead st1 _ (by decide) fun a => ?_
  exact obicRes_ok_lift (liftTrPair (Array U8 32#usize)) (blk, a)

theorem transcript_scalar_k_obic_nonDead (st : TrData) (row : U8) (payload : Slice U8) :
    OracleBoundedInCountRes (liftTrPair aspis_core.field.QM31)
      (fun H => transcript.Transcript.scalar_k Asm.oracleDigest (liftTr st H) row payload) 3 AnyQ isNonDead 1 := by
  unfold transcript.Transcript.scalar_k
  refine obicRes_bind_sub (transcript_block_obic_nonDead st row payload) (by decide) (by decide) fun p => ?_
  rcases p with ⟨a, st1⟩; dsimp only [liftTrPair]
  apply obicRes_bind_const; intro out
  apply obicRes_bind_const; intro _
  apply obicRes_bind_const; intro _
  apply obicRes_bind_const; intro _
  exact obicRes_ok_lift (liftTrPair aspis_core.field.QM31) (out, st1)

theorem transcript_scalar_obic_nonDead (st : TrData) (row : U8) (payload : Slice U8) (nonzero : Bool) :
    OracleBoundedInCountRes (liftTrPair aspis_core.field.wide_exact.WideExact)
      (fun H => transcript.Transcript.scalar Asm.oracleDigest (liftTr st H) row payload nonzero) 3 AnyQ isNonDead 1 := by
  unfold transcript.Transcript.scalar
  refine obicRes_bind_sub (transcript_block_obic_nonDead st row payload) (by decide) (by decide) fun p => ?_
  rcases p with ⟨blk, st1⟩; dsimp only [liftTrPair]
  apply obicRes_bind_const; intro out
  apply obicRes_bind_const; intro _
  apply obicRes_bind_const; intro _
  exact obicRes_ok_lift (liftTrPair aspis_core.field.wide_exact.WideExact) (out, st1)

theorem transcript_queries_obic_nonDead (st : TrData) (row : U8) (payload : Slice U8) :
    OracleBoundedInCountRes (liftTrPair (core.result.Result (Array U32 22#usize) verifier.Error))
      (fun H => transcript.Transcript.queries Asm.oracleDigest (liftTr st H) row payload) 17 AnyQ isNonDead 1 := by
  unfold transcript.Transcript.queries
  refine obicRes_bind_sub (obiRes_to_obicRes_le (transcript_absorb_obi st row payload))
    (by decide) (by decide) fun st1 => ?_
  dsimp only [liftTr]
  repeat (
    first
    | (refine obicRes_bind_squeeze_dead _ _ (by decide) fun _ => ?_)
    | (refine obicRes_bind_advance_dead _ _ (by decide) fun _ => ?_)
    | (apply obicRes_bind_const; intro _)
    | (split)
    | (exact obicRes_mono (obicRes_ok_lift (liftTrPair _) (_, _))
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
  )

/-! ## 4. Semantic Transcript (`r1_wire.*`, `r1_semantic.*`): 28 non-dead out of 82 -/

theorem sem_sample_block_validated_obic_nonDead (s : SemData) (row : U8) (framed : Slice U8) :
    OracleBoundedInCountRes (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.sample_block_validated Asm.oracleDigest (liftSem s H) row framed)
      3 AnyQ isNonDead 1 := by
  unfold r1_wire.SemanticTranscript.sample_block_validated liftSem
  dsimp only
  apply obicRes_ite
  · intro _
    exact obicRes_mono
      (obicRes_ok_lift (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
        (core.result.Result.Err (r1_wire.Error.RowOrder s.next_row row), s))
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  · intro _
    apply obicRes_bind_const; intro _
    apply obicRes_bind_const; intro _
    apply obicRes_bind_const; intro _
    apply obicRes_bind_const; intro s2
    refine obicRes_bind_id_sub (obicRes_digest_le_one s2) (by decide) (by decide) fun absorbed => ?_
    refine obicRes_bind_squeeze_dead absorbed _ (by decide) fun blk => ?_
    refine obicRes_bind_advance_dead absorbed _ (by decide) fun a => ?_
    apply obicRes_bind_const; intro i1
    exact obicRes_ok_lift (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
      (core.result.Result.Ok blk, ⟨a, i1⟩)

theorem sem_semantic_validated_obic_nonDead (s : SemData) (rec : r1_wire.ValidatedRecord) :
    OracleBoundedInCountRes (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.semantic_validated Asm.oracleDigest (liftSem s H) rec)
      3 AnyQ isNonDead 1 := by
  unfold r1_wire.SemanticTranscript.semantic_validated
  apply obicRes_bind_const; intro row
  apply obicRes_ite
  · intro _
    exact obicRes_mono
      (obicRes_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
        (core.result.Result.Err r1_wire.Error.InvalidRow, s))
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  · intro _
    apply obicRes_bind_const; intro framed
    refine obicRes_bind_sub (sem_sample_block_validated_obic_nonDead s row framed) (by decide) (by decide) fun p => ?_
    rcases p with ⟨r, s1⟩; dsimp only [liftSemPair]
    apply obicRes_bind_const; intro cf
    cases cf with
    | Continue _ =>
      apply obicRes_bind_const; intro q
      exact obicRes_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
        (core.result.Result.Ok q, s1)
    | Break _ =>
      apply obicRes_bind_const; intro r1
      exact obicRes_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
        (r1, s1)

theorem sem_circle_validated_obic_nonDead (s : SemData) (rec : r1_wire.ValidatedRecord) :
    OracleBoundedInCountRes (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.circle_validated Asm.oracleDigest (liftSem s H) rec)
      3 AnyQ isNonDead 1 := by
  unfold r1_wire.SemanticTranscript.circle_validated
  apply obicRes_bind_const; intro row
  split
  · apply obicRes_bind_const; intro framed
    refine obicRes_bind_sub (sem_sample_block_validated_obic_nonDead s 25#u8 framed) (by decide) (by decide) fun p => ?_
    rcases p with ⟨r, s1⟩; dsimp only [liftSemPair]
    apply obicRes_bind_const; intro cf
    cases cf with
    | Continue _ =>
      apply obicRes_bind_const; intro scp
      exact obicRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (core.result.Result.Ok scp, s1)
    | Break _ =>
      apply obicRes_bind_const; intro r1
      exact obicRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (r1, s1)
  · apply obicRes_bind_const; intro framed
    refine obicRes_bind_sub (sem_sample_block_validated_obic_nonDead s 26#u8 framed) (by decide) (by decide) fun p => ?_
    rcases p with ⟨r, s1⟩; dsimp only [liftSemPair]
    apply obicRes_bind_const; intro cf
    cases cf with
    | Continue _ =>
      apply obicRes_bind_const; intro scp
      exact obicRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (core.result.Result.Ok scp, s1)
    | Break _ =>
      apply obicRes_bind_const; intro r1
      exact obicRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (r1, s1)
  · exact obicRes_mono
      (obicRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (core.result.Result.Err r1_wire.Error.InvalidRow, s))
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)

theorem r1_wire_begin_obic_nonDead (pref : r1_wire.Prefix) (s : SemData) :
    OracleBoundedInCountRes (liftSemPair (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error))
      (fun H => r1_wire.begin Asm.oracleDigest pref (liftSem s H)) 45 AnyQ isNonDead 15 := by
  unfold r1_wire.begin
  repeat (
    first
    | (apply obicRes_bind_const; intro _)
    | (refine obicRes_bind_sub (sem_semantic_validated_obic_nonDead _ _) (by decide) (by decide) fun p => ?_;
       rcases p with ⟨_, _⟩; dsimp only [liftSemPair])
    | (split)
    | (exact obicRes_mono (obicRes_ok_lift (liftSemPair _) (_, _))
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
  )

theorem r1_semantic_round_obic_nonDead (pref : r1_wire.Prefix) (s : SemData)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : Usize)
    (round_checks : Array (Array aspis_core.field.QM31 3#usize) 10#usize) :
    OracleBoundedInCountRes liftRoundsRes
      (fun H => r1_semantic.semantic_round Asm.oracleDigest pref (liftSem s H) alpha running round round_checks)
      3 AnyQ isNonDead 1 := by
  unfold r1_semantic.semantic_round
  repeat (
    first
    | (apply obicRes_bind_const; intro _)
    | (refine obicRes_bind_sub (sem_semantic_validated_obic_nonDead _ _) (by decide) (by decide) fun p => ?_;
       rcases p with ⟨_, _⟩; dsimp only [liftSemPair])
    | (apply obicRes_ite <;> intro _)
    | (split)
    | (rename_i residual;
       obtain ⟨e, he⟩ := from_residual_never
         (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
           r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
         residual;
       refine obicRes_congr (fun _ => he) ?_;
       exact obicRes_mono (obicRes_ok_lift liftRoundsRes (core.result.Result.Err e))
         (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
    | (exact obicRes_mono (obicRes_ok_lift liftRoundsRes (core.result.Result.Err _))
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
    | (exact obicRes_mono (obicRes_ok_lift liftRoundsRes (core.result.Result.Ok (_, _, _, _)))
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
  )

theorem r1_semantic_rounds_obic_nonDead (pref : r1_wire.Prefix) (s : SemData) :
    OracleBoundedInCountRes liftRoundsRes
      (fun H => r1_semantic.semantic_rounds Asm.oracleDigest pref (liftSem s H)) 30 AnyQ isNonDead 10 := by
  unfold r1_semantic.semantic_rounds
  apply obicRes_bind_const; intro r
  apply obicRes_bind_const; intro cf
  cases cf with
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never
      (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
        r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
      residual
    refine obicRes_congr (fun _ => he) ?_
    exact obicRes_mono (obicRes_ok_lift liftRoundsRes (core.result.Result.Err e))
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Continue vr =>
    apply obicRes_bind_const; intro r1
    apply obicRes_bind_const; intro cf1
    cases cf1 with
    | Break residual =>
      obtain ⟨e, he⟩ := from_residual_never
        (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
          r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
        residual
      refine obicRes_congr (fun _ => he) ?_
      exact obicRes_mono (obicRes_ok_lift liftRoundsRes (core.result.Result.Err e))
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
    | Continue val =>
      apply obicRes_bind_const; intro running
      dsimp +zeta +zetaHave only
      have handle : ∀ {B c : Nat} (s0 : SemData) (al : Array aspis_core.field.QM31 10#usize)
          (run : aspis_core.field.QM31) (rnd : Usize)
          (rc : Array (Array aspis_core.field.QM31 3#usize) 10#usize)
          (k : Hash → core.result.Result (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
            r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) r1_wire.Error →
            Result (core.result.Result (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
              r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) r1_wire.Error)),
          3 ≤ B → 1 ≤ c →
          (∀ r, OracleBoundedInCountRes liftRoundsRes (fun H => k H (liftRoundsRes r H)) (B - 3) AnyQ isNonDead (c - 1)) →
          OracleBoundedInCountRes liftRoundsRes
            (fun H => r1_semantic.semantic_round Asm.oracleDigest pref (liftSem s0 H) al run rnd rc >>= fun r => k H r)
            B AnyQ isNonDead c :=
        fun s0 al run rnd rc k hB hc hk => obicRes_bind_sub (r1_semantic_round_obic_nonDead pref s0 al run rnd rc) hB hc hk
      have errClose : ∀ {B c : Nat} (e : r1_wire.Error),
          OracleBoundedInCountRes liftRoundsRes
            (fun _ => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (T := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
                r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
              (core.convert.FromSame r1_wire.Error) (core.result.Result.Err e)) B AnyQ isNonDead c := fun e => by
        obtain ⟨e', he'⟩ := from_residual_never
          (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
            r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
          (core.result.Result.Err e)
        exact obicRes_congr (fun _ => he') (obicRes_mono (obicRes_ok_lift liftRoundsRes (core.result.Result.Err e'))
          (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
      refine handle s _ running 0#usize _ _ (by decide) (by decide) fun r => ?_
      rcases r with ⟨_, _, _, _⟩ | e
      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        refine handle _ _ _ 1#usize _ _ (by decide) (by decide) fun r => ?_
        rcases r with ⟨_, _, _, _⟩ | e
        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          refine handle _ _ _ 2#usize _ _ (by decide) (by decide) fun r => ?_
          rcases r with ⟨_, _, _, _⟩ | e
          · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            refine handle _ _ _ 3#usize _ _ (by decide) (by decide) fun r => ?_
            rcases r with ⟨_, _, _, _⟩ | e
            · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              refine handle _ _ _ 4#usize _ _ (by decide) (by decide) fun r => ?_
              rcases r with ⟨_, _, _, _⟩ | e
              · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                refine handle _ _ _ 5#usize _ _ (by decide) (by decide) fun r => ?_
                rcases r with ⟨_, _, _, _⟩ | e
                · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                  refine handle _ _ _ 6#usize _ _ (by decide) (by decide) fun r => ?_
                  rcases r with ⟨_, _, _, _⟩ | e
                  · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                    refine handle _ _ _ 7#usize _ _ (by decide) (by decide) fun r => ?_
                    rcases r with ⟨_, _, _, _⟩ | e
                    · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      refine handle _ _ _ 8#usize _ _ (by decide) (by decide) fun r => ?_
                      rcases r with ⟨_, _, _, _⟩ | e
                      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                        refine handle _ _ _ 9#usize _ _ (by decide) (by decide) fun r => ?_
                        rcases r with ⟨r10, a10, s10, rc10⟩ | e
                        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                          exact obicRes_mono (obicRes_ok_lift liftRoundsRes (core.result.Result.Ok (r10, a10, s10, rc10)))
                            (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
                        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact errClose e
                      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact errClose e
                    · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact errClose e
                  · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact errClose e
                · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact errClose e
              · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact errClose e
            · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact errClose e
          · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact errClose e
        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact errClose e
      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact errClose e

private theorem sem_state_obic (s : SemData) :
    OracleBoundedInCountRes (idLift (Array U8 32#usize))
      (fun H => r1_wire.SemanticTranscript.impl.state Asm.oracleDigest (liftSem s H)) 0 AnyQ isNonDead 0 := by
  unfold r1_wire.SemanticTranscript.impl.state liftSem
  exact obicRes_const (ok s.state) AnyQ isNonDead

theorem r1_semantic_verify_finish_obic_nonDead
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (pref : r1_wire.Prefix) (s : SemData)
    (ch : aspis_core.state_only_prefix.r0.Challenges) :
    OracleBoundedInCountRes liftVerRes
      (fun H => r1_semantic.verify_finish_unobserved Asm.oracleDigest pub pref (liftSem s H) ch)
      36 AnyQ isNonDead 12 := by
  unfold r1_semantic.verify_finish_unobserved
  refine obicRes_bind_sub (r1_semantic_rounds_obic_nonDead pref s) (by decide) (by decide) fun r => ?_
  cases r with
  | Err e =>
    simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    obtain ⟨e', he'⟩ := from_residual_never (α := r1_semantic.Verified Hash) (core.result.Result.Err e)
    refine obicRes_congr (fun _ => he') ?_
    exact obicRes_mono (obicRes_ok_lift liftVerRes (core.result.Result.Err e'))
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Ok tup =>
    rcases tup with ⟨running, alpha, st1, round_checks⟩
    simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    simp only [← bind_tc_eq]
    repeat (
      first
      | (apply obicRes_bind_const; intro _)
      | (refine obicRes_bind_id_sub (sem_state_obic _) (by decide) (by decide) fun _ => ?_)
      | (refine obicRes_bind_sub (sem_circle_validated_obic_nonDead _ _) (by decide) (by decide) fun p => ?_;
         rcases p with ⟨_, _⟩; dsimp only [liftSemPair])
      | (apply obicRes_ite <;> intro _)
      | (split)
      | (rename_i residual;
         obtain ⟨e, he⟩ := from_residual_never (α := r1_semantic.Verified Hash) residual;
         refine obicRes_congr (fun _ => he) ?_;
         exact obicRes_mono (obicRes_ok_lift liftVerRes (core.result.Result.Err e))
           (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
      | (exact obicRes_mono (obicRes_ok_lift liftVerRes (core.result.Result.Err _))
          (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
      | (exact obicRes_mono (obicRes_ok_lift liftVerRes (core.result.Result.Ok {
            roots := _, challenges := _, alpha := _, claims := _, extra := _,
            before_z1 := _, state_before_z0 := _, z := _,
            transcript := { state := _, hash := (), next_row := _ },
            round_checks := _, terminal := _, masked_terminal := _ }))
          (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
    )

theorem r1_semantic_verify_unobserved_obic_nonDead
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (semBytes : Slice U8) :
    OracleBoundedInCountRes liftVerRes
      (fun H => r1_semantic.verify_unobserved Asm.oracleDigest pub semBytes H) 82 AnyQ isNonDead 28 := by
  unfold r1_semantic.verify_unobserved
  apply obicRes_bind_const; intro _
  apply obicRes_bind_const; intro cf
  cases cf with
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never (α := r1_semantic.Verified Hash) residual
    refine obicRes_congr (fun _ => he) ?_
    exact obicRes_mono (obicRes_ok_lift liftVerRes (core.result.Result.Err e))
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Continue pref =>
    refine obicRes_bind_sub (obiRes_to_obicRes_le (r1_semantic_public_transcript_obi pub pref.c1_root))
      (by decide) (by decide) fun r1 => ?_
    cases r1 with
    | Err e =>
      simp only [liftSemRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
      obtain ⟨e', he'⟩ := from_residual_never (α := r1_semantic.Verified Hash) (core.result.Result.Err e)
      refine obicRes_congr (fun _ => he') ?_
      exact obicRes_mono (obicRes_ok_lift liftVerRes (core.result.Result.Err e'))
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
    | Ok st0 =>
      simp only [liftSemRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
      simp only [← bind_tc_eq]
      refine obicRes_bind_sub (r1_wire_begin_obic_nonDead pref st0) (by decide) (by decide) fun p => ?_
      rcases p with ⟨r2, st1⟩; dsimp only [liftSemPair]
      apply obicRes_bind_const; intro cf2
      cases cf2 with
      | Break residual =>
        obtain ⟨e, he⟩ := from_residual_never (α := r1_semantic.Verified Hash) residual
        refine obicRes_congr (fun _ => he) ?_
        exact obicRes_mono (obicRes_ok_lift liftVerRes (core.result.Result.Err e))
          (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
      | Continue ch =>
        exact r1_semantic_verify_finish_obic_nonDead pub pref st1 ch

/-! ## 5. `second_alpha`, `Prepared.new` (7/33), `prepare_packed` (35/115), `one_tx::pack` (42/136) -/

theorem second_alpha_obic_nonDead (st : TrData) (v : verifier.View) :
    OracleBoundedInCountRes (liftTrPair aspis_core.field.wide_exact.WideExact)
      (fun H => verifier.second_alpha Asm.oracleDigest (liftTr st H) v) 3 AnyQ isNonDead 1 := by
  unfold verifier.second_alpha
  apply obicRes_bind_const; intro i
  apply obicRes_ite
  · intro _
    apply obicRes_bind_const; intro _
    apply obicRes_bind_const; intro _
    apply obicRes_bind_const; intro _
    apply obicRes_bind_const; intro _
    apply obicRes_bind_const; intro _
    exact transcript_scalar_obic_nonDead st 30#u8 _ false
  · intro _
    exact obicRes_mono
      (obicRes_ok_lift (liftTrPair _) (aspis_core.field.wide_exact.WideExact.ZERO, st))
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)

theorem prepared_new_obic_nonDead (platform : I1.PlatformWord64)
    (v : VerData) (vw : verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    OracleBoundedInCountRes (idLift ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize))
      (fun H => verifier.Prepared.new Asm.oracleDigest (liftVer v H) vw H g) 33 AnyQ isNonDead 7 := by
  unfold verifier.Prepared.new
  simp only [sem_state_liftVer, bind_ok]
  refine obicRes_bind_sub (obiRes_to_obicRes_le (transcript_new_obi v.transcript.state vw.variant))
    (by decide) (by decide) fun t => ?_
  refine obicRes_bind_sub (transcript_scalar_obic_nonDead t 27#u8 vw.y1 true)
    (by decide) (by decide) fun p1 => ?_
  rcases p1 with ⟨gamma, t1⟩; dsimp only [liftTrPair]
  apply obicRes_bind_const; intro _
  apply obicRes_bind_const; intro s
  refine obicRes_bind_sub (transcript_scalar_obic_nonDead t1 28#u8 s false)
    (by decide) (by decide) fun p2 => ?_
  rcases p2 with ⟨kappa, t2⟩; dsimp only [liftTrPair]
  refine obicRes_bind_sub (transcript_scalar_obic_nonDead t2 29#u8 vw.round0 false)
    (by decide) (by decide) fun p3 => ?_
  rcases p3 with ⟨alpha0, t3⟩; dsimp only [liftTrPair]
  refine obicRes_bind_sub (second_alpha_obic_nonDead t3 vw)
    (by decide) (by decide) fun p4 => ?_
  rcases p4 with ⟨we, t4⟩; dsimp only [liftTrPair]
  apply obicRes_bind_const; intro i
  apply obicRes_ite <;> intro _
  · refine obicRes_bind_sub (transcript_queries_obic_nonDead t4 31#u8 vw.final_message)
      (by decide) (by decide) fun p5 => ?_
    rcases p5 with ⟨r, t5⟩; dsimp only [liftTrPair]
    apply obicRes_bind_const; intro cf
    cases cf with
    | Break _ =>
      exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
    | Continue _ =>
      apply obicRes_bind_const; intro i1
      apply obicRes_bind_const; intro s1
      refine obicRes_bind_sub (transcript_scalar_k_obic_nonDead t5 i1 s1)
        (by decide) (by decide) fun p6 => ?_
      rcases p6 with ⟨rho, t6⟩; dsimp only [liftTrPair]
      apply obicRes_bind_const; intro g1
      have hr : ∀ H, (liftVer v H).roots = v.roots := fun _ => rfl
      have ha : ∀ H, (liftVer v H).alpha = v.alpha := fun _ => rfl
      have hz : ∀ H, (liftVer v H).z = v.z := fun _ => rfl
      have hs6 : ∀ H, (liftTr t6 H).state = t6 := fun _ => rfl
      refine obicRes_congr (fun H => by
        rw [prepared_claim_indep platform v vw.y1 vw.inactive g1 kappa H, hr H, ha H, hz H, hs6 H]) ?_
      exact obicRes_const _ AnyQ isNonDead
  · refine obicRes_bind_sub (transcript_queries_obic_nonDead t4 30#u8 vw.final_message)
      (by decide) (by decide) fun p5 => ?_
    rcases p5 with ⟨r, t5⟩; dsimp only [liftTrPair]
    apply obicRes_bind_const; intro cf
    cases cf with
    | Break _ =>
      exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
    | Continue _ =>
      apply obicRes_bind_const; intro i1
      apply obicRes_bind_const; intro s1
      refine obicRes_bind_sub (transcript_scalar_k_obic_nonDead t5 i1 s1)
        (by decide) (by decide) fun p6 => ?_
      rcases p6 with ⟨rho, t6⟩; dsimp only [liftTrPair]
      apply obicRes_bind_const; intro g1
      have hr : ∀ H, (liftVer v H).roots = v.roots := fun _ => rfl
      have ha : ∀ H, (liftVer v H).alpha = v.alpha := fun _ => rfl
      have hz : ∀ H, (liftVer v H).z = v.z := fun _ => rfl
      have hs6 : ∀ H, (liftTr t6 H).state = t6 := fun _ => rfl
      refine obicRes_congr (fun H => by
        rw [prepared_claim_indep platform v vw.y1 vw.inactive g1 kappa H, hr H, ha H, hz H, hs6 H]) ?_
      exact obicRes_const _ AnyQ isNonDead

theorem prepare_packed_obic_nonDead (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    OracleBoundedInCountRes (idLift ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize))
      (fun H => verifier.candidate.one_tx.prepare_packed Asm.oracleDigest pub proof H hook g)
      115 AnyQ isNonDead 35 := by
  unfold verifier.candidate.one_tx.prepare_packed
  repeat (
    first
    | (apply obicRes_bind_const; intro _)
    | (split)
    | (exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
    | (refine obicRes_bind_sub (r1_semantic_verify_unobserved_obic_nonDead pub _) (by decide) (by decide) fun r5 => ?_;
       cases r5 with
       | Err e =>
         simp only [liftVerRes, core.result.Result.map_err,
           verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError,
           verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
           core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
           core.convert.FromSame, bind_tc_eq, bind_ok]
         exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
           (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
       | Ok val2 =>
         simp only [liftVerRes, core.result.Result.map_err,
           core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
         simp only [← bind_tc_eq]
         apply obicRes_bind_const; intro _
         exact prepared_new_obic_nonDead platform val2 _ g)
  )

theorem final_sumcheck_vectors_obic_nonDead (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBoundedInCountRes (idLift (core.result.Result
        (verifier.Prepared × aspis_core.field.wide_exact.WideExact ×
          aspis_core.field.wide_exact.WideExact ×
          alloc.vec.Vec aspis_core.field.wide_exact.WideExact ×
          alloc.vec.Vec aspis_core.field.wide_exact.WideExact ×
          alloc.vec.Vec aspis_core.field.QM31) verifier.Error))
      (fun H => verifier.candidate.one_tx.final_sumcheck_vectors Asm.oracleDigest pub proof H)
      115 AnyQ isNonDead 35 := by
  unfold verifier.candidate.one_tx.final_sumcheck_vectors
  apply obicRes_bind_const; intro r
  apply obicRes_bind_const; intro cf
  cases cf with
  | Break _ =>
    exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Continue _ =>
    apply obicRes_bind_const; intro r1
    apply obicRes_bind_const; intro cf1
    cases cf1 with
    | Break _ =>
      exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
    | Continue _ =>
      dsimp +zeta +zetaHave only
      refine obicRes_bind_id_sub (prepare_packed_obic_nonDead platform pub proof _ _)
        (by decide) (by decide) fun _ => ?_
      exact obicRes_const _ AnyQ isNonDead

theorem final_sumcheck_rounds_loop1_obic_nonDead (platform : I1.PlatformWord64)
    (i : U32) :
    ∀ (rem : Nat) (s : Usize)
      (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
      (t : TrData)
      (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
      (out : alloc.vec.Vec U8),
      s.val + rem = 6 →
      OracleBoundedInCountRes (idLift (alloc.vec.Vec U8))
        (fun H => verifier.candidate.one_tx.final_sumcheck_rounds_loop1 Asm.oracleDigest
          { start := s, «end» := 6#usize } f (liftTr t H) u i out) (3 * rem) AnyQ isNonDead rem := by
  intro rem
  induction rem with
  | zero =>
    intro s f t u out hs
    refine obicRes_congr (fun H => ?_)
      (obicRes_mono (obicRes_const (ok out) AnyQ isNonDead)
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1
    rw [loop_step_5, final_sumcheck_rounds_loop1_body_none Asm.oracleDigest i s (by omega), bind_ok]
  | succ m ih =>
    intro s f t u out hs
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 6#usize (by simp; omega) (by simp)
    refine obicRes_congr (fun H => ?_) (?_ : OracleBoundedInCountRes (idLift (alloc.vec.Vec U8))
      (fun H => do
        let n ← alloc.vec.Vec.len f / 2#usize
        let st ←
          verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0
            { start := 0#usize, «end» := n } f u
            aspis_core.field.wide_exact.WideExact.ZERO
            aspis_core.field.wide_exact.WideExact.ZERO
            aspis_core.field.wide_exact.WideExact.ZERO
        let we ← aspis_core.field.wide_exact.WideExact.sub st.2.2 st.2.1
        let we1 ← aspis_core.field.wide_exact.WideExact.sub we st.2.1
        let we2 ← aspis_core.field.wide_exact.WideExact.add we1 st.1
        let c2 ← aspis_core.field.wide_exact.WideExact.mul_m31 we2 i
        let a ← aspis_core.field.wide_exact.WideExact.to_le_bytes st.1
        let s3 ← Aeneas.Std.lift (Array.to_slice a)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
        let a1 ← aspis_core.field.wide_exact.WideExact.to_le_bytes c2
        let s4 ← Aeneas.Std.lift (Array.to_slice a1)
        let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s4
        let i2 ← Aeneas.Std.lift (UScalar.cast .U8 s)
        let i3 ← Aeneas.Std.lift (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND i2)
        let i4 ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i5 ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i6 ← Aeneas.Std.lift (Std.Usize.wrapping_add i5 64#usize)
        let s5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) out2
          { start := i4, «end» := i6 }
        let rt ← transcript.Transcript.scalar_k Asm.oracleDigest (liftTr t H) i3 s5
        let next_f1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 f n rt.1
          (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n) 0#usize
        let next_u1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop2 u n rt.1
          (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n) 0#usize
        verifier.candidate.one_tx.final_sumcheck_rounds_loop1 Asm.oracleDigest
          { start := s', «end» := 6#usize } next_f1 rt.2 next_u1 i out2) (3 * (m + 1)) AnyQ isNonDead (m + 1))
    · unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1
      rw [loop_step_5, final_sumcheck_rounds_loop1_body_some Asm.oracleDigest i s s' hnext]
      simp only [bind_tc_eq, std_bind_assoc, bind_ok]
    · repeat (apply obicRes_bind_const; intro _)
      refine obicRes_bind_sub (transcript_scalar_k_obic_nonDead t _ _) (by omega) (by omega) fun p => ?_
      rcases p with ⟨r_chal, t1⟩; dsimp only [liftTrPair]
      apply obicRes_bind_const; intro f1
      apply obicRes_bind_const; intro u1
      exact obicRes_mono (ih s' f1 t1 u1 _ (by omega))
        (by omega) (fun _ h => h) (fun _ h => h) (by omega)

theorem final_sumcheck_rounds_obic_nonDead (platform : I1.PlatformWord64)
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31) :
    OracleBoundedInCountRes (idLift (alloc.vec.Vec U8))
      (fun H => verifier.candidate.one_tx.final_sumcheck_rounds Asm.oracleDigest
        p claim rhs2 f relation query H) 21 AnyQ isNonDead 7 := by
  unfold verifier.candidate.one_tx.final_sumcheck_rounds
  refine obicRes_bind_sub (obiRes_to_obicRes_le (transcript_resume_obi p.state AnyQ))
    (by decide) (by decide) fun t => ?_
  apply obicRes_bind_const; intro cb
  apply obicRes_bind_const; intro s
  refine obicRes_bind_sub (transcript_scalar_k_obic_nonDead t verifier.candidate.one_tx.ROW_CLAIMS s)
    (by decide) (by decide) fun pr => ?_
  rcases pr with ⟨lambda, t1⟩; dsimp only [liftTrPair]
  try dsimp +zeta +zetaHave only
  apply obicRes_bind_const; intro u1
  apply obicRes_bind_const; intro i
  exact obicRes_mono
    (final_sumcheck_rounds_loop1_obic_nonDead platform i 6 0#usize f t1 u1 (alloc.vec.Vec.new U8) (by simp))
    (by decide) (fun _ h => h) (fun _ h => h) (by decide)

theorem one_tx_pack_obic_nonDead_42
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBoundedInCount
      (fun H => verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H)
      136 AnyQ isNonDead 42 := by
  rw [← obicRes_iff_obic]
  unfold ProverAspis.verifier.candidate.one_tx.pack
  refine obicRes_bind_id_sub (final_sumcheck_vectors_obic_nonDead platformWord_holds pub proof)
    (by decide) (by decide) fun r => ?_
  apply obicRes_bind_const; intro cf
  cases cf with
  | Break _ =>
    exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Continue val =>
    rcases val with ⟨p, claim, rhs2, f, relation, query⟩
    refine obicRes_bind_id_sub
      (final_sumcheck_rounds_obic_nonDead platformWord_holds p claim rhs2 f
        (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query))
      (by decide) (by decide) fun _ => ?_
    exact obicRes_const _ AnyQ isNonDead

/-! ## 6. `final_sumcheck_checks` (7/21), `verify_hooked` (108/1,390), `one_tx::pack + one_tx::verify_unobserved` (150/1,526) -/

theorem final_rounds_loop_obic_nonDead (platform : I1.PlatformWord64) (cert : Slice U8) :
    ∀ (rem : Nat) (s : Usize) (t : TrData)
      (current : aspis_core.field.wide_exact.WideExact)
      (r : Array aspis_core.field.QM31 6#usize),
      s.val + rem = 6 →
      OracleBoundedInCountRes (liftTrPair FinalRoundsOut)
        (fun H => verifier.candidate.one_tx.final_rounds_loop Asm.oracleDigest
          { start := s, «end» := 6#usize } (liftTr t H) cert current r) (3 * rem) AnyQ isNonDead rem := by
  intro rem
  induction rem with
  | zero =>
    intro s t current r hs
    refine obicRes_congr (fun H => ?_)
      (obicRes_mono (obicRes_ok_lift (liftTrPair FinalRoundsOut) (core.result.Result.Ok (current, r), t))
        (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _))
    unfold verifier.candidate.one_tx.final_rounds_loop
    rw [loop_step_4, final_rounds_loop_body_none Asm.oracleDigest cert s (by omega), bind_ok]
    rfl
  | succ m ih =>
    intro s t current r hs
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 6#usize (by simp; omega) (by simp)
    refine obicRes_congr (fun H => ?_) (?_ : OracleBoundedInCountRes (liftTrPair FinalRoundsOut)
      (fun H => do
        let i ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i1 ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i2 ← Aeneas.Std.lift (Std.Usize.wrapping_add i1 64#usize)
        let bslice ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) cert
          { start := i, «end» := i2 }
        let s0 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bslice
          { «end» := 32#usize }
        let o1 ← aspis_core.field.wide_exact.WideExact.from_le_bytes s0
        match o1 with
        | none => ok (core.result.Result.Err verifier.Error.Parse, liftTr t H)
        | some v =>
          let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bslice
            { start := 32#usize }
          let o2 ← aspis_core.field.wide_exact.WideExact.from_le_bytes s1
          match o2 with
          | none => ok (core.result.Result.Err verifier.Error.Parse, liftTr t H)
          | some v1 =>
            let i3 ← Aeneas.Std.lift (UScalar.cast .U8 s)
            let i4 ← Aeneas.Std.lift (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND i3)
            let qt ← transcript.Transcript.scalar_k Asm.oracleDigest (liftTr t H) i4 bslice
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
              { start := s', «end» := 6#usize } qt.2 cert current1 r1) (3 * (m + 1)) AnyQ isNonDead (m + 1))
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
    · apply obicRes_bind_const; intro _
      apply obicRes_bind_const; intro _
      apply obicRes_bind_const; intro _
      apply obicRes_bind_const; intro bslice
      apply obicRes_bind_const; intro _
      apply obicRes_bind_const; intro o1
      cases o1 with
      | none =>
        exact obicRes_mono (obicRes_ok_lift (liftTrPair FinalRoundsOut) (core.result.Result.Err verifier.Error.Parse, t))
          (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
      | some v =>
        apply obicRes_bind_const; intro _
        apply obicRes_bind_const; intro o2
        cases o2 with
        | none =>
          exact obicRes_mono (obicRes_ok_lift (liftTrPair FinalRoundsOut) (core.result.Result.Err verifier.Error.Parse, t))
            (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
        | some v1 =>
          apply obicRes_bind_const; intro _
          apply obicRes_bind_const; intro i4
          refine obicRes_bind_sub (transcript_scalar_k_obic_nonDead t i4 bslice) (by omega) (by omega) fun p => ?_
          rcases p with ⟨q, t1⟩; dsimp only [liftTrPair]
          repeat (apply obicRes_bind_const; intro _)
          exact obicRes_mono (ih s' t1 _ _ (by omega))
            (by omega) (fun _ h => h) (fun _ h => h) (by omega)

theorem final_rounds_obic_nonDead (platform : I1.PlatformWord64)
    (t : TrData) (cert : Slice U8) (start : aspis_core.field.wide_exact.WideExact) :
    OracleBoundedInCountRes (liftTrPair FinalRoundsOut)
      (fun H => verifier.candidate.one_tx.final_rounds Asm.oracleDigest (liftTr t H) cert start)
      18 AnyQ isNonDead 6 := by
  unfold verifier.candidate.one_tx.final_rounds
  dsimp +zeta +zetaHave only
  exact obicRes_mono (final_rounds_loop_obic_nonDead platform cert 6 0#usize t start _ (by simp))
    (by decide) (fun _ h => h) (fun _ h => h) (by decide)

theorem final_sumcheck_checks_obic_nonDead (platform : I1.PlatformWord64)
    (p : verifier.Prepared) (final_message : Slice U8)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (geom : verifier.QueryGeometry) (cert : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.final_sumcheck_checks Asm.oracleDigest
        p final_message claim rhs2 geom cert H hook) 21 AnyQ isNonDead 7 := by
  unfold verifier.candidate.one_tx.final_sumcheck_checks
  refine obicRes_bind_sub (obiRes_to_obicRes_le (transcript_resume_obi p.state AnyQ))
    (by decide) (by decide) fun t => ?_
  apply obicRes_bind_const; intro cb
  apply obicRes_bind_const; intro s
  refine obicRes_bind_sub (transcript_scalar_k_obic_nonDead t verifier.candidate.one_tx.ROW_CLAIMS s)
    (by decide) (by decide) fun p1 => ?_
  rcases p1 with ⟨lambda, t1⟩; dsimp only [liftTrPair]
  apply obicRes_bind_const; intro _
  apply obicRes_bind_const; intro we1
  refine obicRes_bind_sub (final_rounds_obic_nonDead platform t1 cert we1)
    (by decide) (by decide) fun p2 => ?_
  rcases p2 with ⟨r, t2⟩; dsimp only [liftTrPair]
  apply obicRes_bind_const; intro cf
  cases cf with
  | Break _ =>
    exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Continue _ =>
    exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)

theorem verify_hooked_obic_nonDead_108 (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.verify_hooked Asm.oracleDigest pub proof H hook)
      1390 AnyQ isNonDead 108 := by
  unfold verifier.candidate.one_tx.verify_hooked
  apply obicRes_bind_const; intro r
  apply obicRes_bind_const; intro cf
  cases cf with
  | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Continue _ =>
    apply obicRes_bind_const; intro r1
    apply obicRes_bind_const; intro cf1
    cases cf1 with
    | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
    | Continue _ =>
      apply obicRes_bind_const; intro _
      dsimp +zeta +zetaHave only
      refine obicRes_bind_id_sub (prepare_packed_obic_nonDead platform pub proof hook _)
        (by decide) (by decide) fun pr2 => ?_
      rcases pr2 with ⟨r2, g1⟩
      apply obicRes_bind_const; intro cf2
      cases cf2 with
      | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
      | Continue val =>
        apply obicRes_bind_const; intro _
        apply obicRes_bind_const; intro r3
        apply obicRes_bind_const; intro cf3
        cases cf3 with
        | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
        | Continue val1 =>
          apply obicRes_bind_const; intro _
          apply obicRes_bind_const; intro _
          apply obicRes_bind_const; intro openings
          apply obicRes_bind_const; intro r4
          apply obicRes_bind_const; intro cf4
          cases cf4 with
          | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
          | Continue val2 =>
            apply obicRes_bind_const; intro b
            apply obicRes_ite
            · intro _; exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
            · intro _
              apply obicRes_bind_const; intro r5
              apply obicRes_bind_const; intro cf5
              cases cf5 with
              | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
              | Continue v =>
                apply obicRes_bind_const; intro _
                apply obicRes_bind_const; intro r6
                apply obicRes_bind_const; intro cf6
                cases cf6 with
                | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
                | Continue val3 =>
                  apply obicRes_bind_const; intro _
                  apply obicRes_bind_const; intro r7
                  apply obicRes_bind_const; intro cf7
                  cases cf7 with
                  | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
                  | Continue val4 =>
                    apply obicRes_bind_const; intro _
                    apply obicRes_bind_const; intro _
                    apply obicRes_bind_const; intro s
                    refine obicRes_bind_id_sub
                      (final_sumcheck_checks_obic_nonDead platform val v.final_message val4 val2.rhs2 val1 s hook)
                      (by decide) (by decide) fun r8 => ?_
                    apply obicRes_bind_const; intro cf8
                    cases cf8 with
                    | Break _ => exact obicRes_mono (obicRes_const _ AnyQ isNonDead) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
                    | Continue _ =>
                      apply obicRes_bind_const; intro _
                      apply obicRes_bind_const; intro _
                      apply obicRes_bind_const; intro _
                      apply obicRes_bind_const; intro _
                      apply obicRes_bind_const; intro _
                      apply obicRes_bind_const; intro folded_root
                      refine obicRes_bind_id_sub
                        (obicRes_mono (AspisRRPageOut2QClass.merged_merkle_obic_nonDead platform proof val folded_root)
                          (le_refl _) (fun _ _ => trivial) (fun _ h => h) (le_refl _))
                        (by decide) (by decide) fun _ => ?_
                      exact obicRes_const _ AnyQ isNonDead


end AspisRRPageOut2SqDead

#print axioms AspisRRPageOut2SqDead.qChallengeInput_dead
#print axioms AspisRRPageOut2SqDead.qAdvanceInput_dead
#print axioms AspisRRPageOut2SqDead.verify_hooked_obic_nonDead_108
