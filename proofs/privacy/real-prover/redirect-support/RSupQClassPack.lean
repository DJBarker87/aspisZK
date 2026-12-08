import RSupQClassGrammar

/-!
# RSupQClassPack — Predicate-Indexed Query Classification for Emitted `one_tx::pack` (`≤ 136`)

Family-free (imports ONLY `RSupQClassGrammar` and below).

Re-proves every per-function lemma of `Fix32ObjCorePack.lean` through `OracleBoundedInRes` with
the exact narrowest syntactic query class for each function, culminating in:
- `one_tx_pack_oracleBoundedIn_packClass`: `OracleBoundedIn (one_tx.pack ...) 136 (PackQueryClass pub proof)`
- `one_tx_pack_oracleBoundedIn_uncond`: `OracleBoundedIn (one_tx.pack ...) 136 (PostQueryClass pub proof)`
- `one_tx_pack_oracleBoundedInCount_O_zero`: `OracleBoundedInCount (one_tx.pack ...) 136 (PostQueryClass pub proof) (isClassO pub proof) 0`

Every one of the `≤ 136` queries of `one_tx::pack` is classified with 0 Class-O queries,
0 Class-N queries, and 0 Class-L queries.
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

/-! ## 1. Arithmetic & Conversion Helpers -/

theorem q_res_lift_eq_ok {α : Type} {x a : α} (h : Aeneas.Std.lift x = ok a) : a = x :=
  (res_ok_inj h).symm

private theorem try_from_u32_usize_ok_val (i : Usize) (val : U32)
    (h : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i =
      ok (core.result.Result.Ok val)) :
    val.val = i.val := by
  unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
    core.num.tryFromUScalar at h
  split at h
  · rename_i hle
    have hval : val = UScalar.cast .U32 i := by
      have h1 := res_ok_inj h
      cases h1; rfl
    subst hval
    rw [u32_cast_usize_val]
    have hlt : i.val < 2 ^ 32 := by
      have : i.val ≤ UScalar.max .U32 := hle
      scalar_tac
    exact Nat.mod_eq_of_lt hlt
  · have h1 := res_ok_inj h; cases h1

private theorem u8_cast_usize_lt_val (s : Usize) (hs : s.val < 256) :
    (UScalar.cast .U8 s).val = s.val := by
  have h1 : (UScalar.cast .U8 s).val = s.val % 256 := by
    change (BitVec.setWidth 8 s.bv).toNat = s.bv.toNat % 2 ^ 8
    exact BitVec.toNat_setWidth 8 s.bv
  rw [h1, Nat.mod_eq_of_lt hs]

private theorem u8_wrapping_add_val (a b : U8) (h : a.val + b.val < 256) :
    (Std.U8.wrapping_add a b).val = a.val + b.val := by
  have h1 : (Std.U8.wrapping_add a b).val = (a.val + b.val) % 256 := by
    exact BitVec.toNat_add a.bv b.bv
  rw [h1, Nat.mod_eq_of_lt h]

private theorem usize_wrapping_mul_64_val (platform : I1.PlatformWord64)
    (s : Usize) (hs : s.val < 6) :
    (Std.Usize.wrapping_mul 64#usize s).val = 64 * s.val := by
  have hnb : 32 ≤ UScalarTy.Usize.numBits := pv_usize_numBits platform
  have hpow : 1000 < 2 ^ UScalarTy.Usize.numBits := by
    have h32 : 1000 < 2 ^ 32 := by decide
    exact lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by decide) hnb)
  have h1 : (Std.Usize.wrapping_mul 64#usize s).val =
      ((64#usize).val * s.val) % 2 ^ UScalarTy.Usize.numBits :=
    BitVec.toNat_mul (64#usize).bv s.bv
  have h64 : (64#usize).val = 64 := by simp
  rw [h1, h64, Nat.mod_eq_of_lt (by omega)]

private theorem flatMap_parts_2 (a b : Slice U8) :
    (Array.to_slice (Array.make 2#usize [a, b])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) =
    a.val.map Asm.sourceByte ++ b.val.map Asm.sourceByte := by
  simp [Array.to_slice, Array.make]

private theorem flatMap_parts_3 (a b c : Slice U8) :
    (Array.to_slice (Array.make 3#usize [a, b, c])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) =
    a.val.map Asm.sourceByte ++ b.val.map Asm.sourceByte ++ c.val.map Asm.sourceByte := by
  simp [Array.to_slice, Array.make, List.append_assoc]

private theorem flatMap_parts_4 (a b c d : Slice U8) :
    (Array.to_slice (Array.make 4#usize [a, b, c, d])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) =
    a.val.map Asm.sourceByte ++ b.val.map Asm.sourceByte ++
      (c.val.map Asm.sourceByte ++ d.val.map Asm.sourceByte) := by
  simp [Array.to_slice, Array.make, List.append_assoc]

private theorem flatMap_parts_5 (a b c d e : Slice U8) :
    (Array.to_slice (Array.make 5#usize [a, b, c, d, e])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) =
    (a.val.map Asm.sourceByte ++ b.val.map Asm.sourceByte ++
      c.val.map Asm.sourceByte ++ d.val.map Asm.sourceByte) ++ e.val.map Asm.sourceByte := by
  simp [Array.to_slice, Array.make, List.append_assoc]

private theorem slice_arr1_map (b : U8) :
    (Array.to_slice (Array.make 1#usize [b])).val.map Asm.sourceByte = [Asm.sourceByte b] := by
  simp [Array.to_slice, Array.make]

private theorem slice_arr2_map (a b : U8) :
    (Array.to_slice (Array.make 2#usize [a, b])).val.map Asm.sourceByte =
      [Asm.sourceByte a, Asm.sourceByte b] := by
  simp [Array.to_slice, Array.make]

private theorem array_to_slice_val {T : Type} {N : Usize} (a : Array T N) :
    (Array.to_slice a).val = a.val := by
  simp [Array.to_slice]

private theorem sourceByte_zero : Asm.sourceByte 0#u8 = 0 := by decide
private theorem sourceByte_one : Asm.sourceByte 1#u8 = 1 := by decide
private theorem sourceByte_two : Asm.sourceByte 2#u8 = 2 := by decide

/-! ## 2. `Transcript` & `SemanticTranscript` Predicate-Indexed Bounds -/

/-- Exact 1-query class of `Transcript.new` (`transcript.rs:12`): opening reseed frame. -/
theorem transcript_new_obi (st : Array U8 32#usize) (variant : transport.Variant) :
    OracleBoundedInRes liftTr
      (fun H => transcript.Transcript.new Asm.oracleDigest H st variant) 1
      (fun q => ∃ tag : QByte,
        (tag = ⟨1, by decide⟩ ∨ tag = ⟨2, by decide⟩ ∨ tag = ⟨3, by decide⟩) ∧
        q = qOpeningReseedAddress tag (toState st)) := by
  unfold transcript.Transcript.new
  apply obiRes_bind_const_eq; intro domain hdom
  have hdom' := q_res_lift_eq_ok hdom
  apply obiRes_bind_const_eq; intro i htag
  apply obiRes_bind_const_eq; intro s hs
  have hs' := q_res_lift_eq_ok hs
  apply obiRes_bind_const_eq; intro s1 hs1
  have hs1' := q_res_lift_eq_ok hs1
  apply obiRes_bind_const_eq; intro s2 hs2
  have hs2' := q_res_lift_eq_ok hs2
  have hi_cases : Asm.sourceByte i = ⟨1, by decide⟩ ∨
      Asm.sourceByte i = ⟨2, by decide⟩ ∨ Asm.sourceByte i = ⟨3, by decide⟩ := by
    cases variant <;> simp [transport.Variant.tag] at htag <;> subst htag <;> decide
  have hflat : s2.val.flatMap (fun part => part.val.map Asm.sourceByte) =
      qOpeningReseedAddress (Asm.sourceByte i) (toState st) := by
    rw [hs2', flatMap_parts_3, hdom', opening_domain_map_sourceByte, hs', slice_arr1_map,
      hs1', array_to_slice_val, array32_map_sourceByte_eq_bytes]
    rfl
  refine obiRes_bind_sub (obiRes_digest s2 (by rw [hflat]; exact ⟨Asm.sourceByte i, hi_cases, rfl⟩))
    (by decide) fun a => ?_
  exact obiRes_ok_lift liftTr a _

theorem transcript_resume_obi (st : Array U8 32#usize) (P : Bytes → Prop) :
    OracleBoundedInRes liftTr
      (fun H => transcript.Transcript.resume Asm.oracleDigest H st) 0 P := by
  unfold transcript.Transcript.resume
  exact obiRes_ok_lift liftTr st P

/-- Exact 1-query class of `Transcript.absorb` (`transcript.rs:20`):
`qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte)`. -/
theorem transcript_absorb_obi (st : TrData) (row : U8) (payload : Slice U8) :
    OracleBoundedInRes liftTr
      (fun H => transcript.Transcript.absorb Asm.oracleDigest (liftTr st H) row payload) 1
      (fun q => q = qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte)) := by
  unfold transcript.Transcript.absorb liftTr
  dsimp only
  apply obiRes_bind_const_eq; intro s hs; have hs' := q_res_lift_eq_ok hs
  apply obiRes_bind_const_eq; intro i hi; have hi' := q_res_lift_eq_ok hi
  apply obiRes_bind_const_eq; intro s1 hs1; have hs1' := q_res_lift_eq_ok hs1
  apply obiRes_bind_const_eq; intro i2 hi2; have hi2' := q_res_lift_eq_ok hi2
  apply obiRes_bind_const_eq; intro a ha; have ha' := q_res_lift_eq_ok ha
  apply obiRes_bind_const_eq; intro s2 hs2; have hs2' := q_res_lift_eq_ok hs2
  apply obiRes_bind_const_eq; intro s3 hs3; have hs3' := q_res_lift_eq_ok hs3
  have hflat : s3.val.flatMap (fun part => part.val.map Asm.sourceByte) =
      qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte) := by
    rw [hs3', flatMap_parts_4, hs', array_to_slice_val, array32_map_sourceByte_eq_bytes,
      hs1', slice_arr2_map, sourceByte_zero, hi', sourceByte_wrapping_add_160,
      hs2', array_to_slice_val, ha', hi2', u32_to_le_bytes_cast_slice_len]
    rfl
  refine obiRes_bind_sub (obiRes_digest s3 hflat) (by decide) fun a1 => ?_
  exact obiRes_ok_lift liftTr a1 _

private theorem flatMap_squeeze_eq (a : Array U8 32#usize) :
    (Array.to_slice (Array.make 2#usize
      [Array.to_slice a, Array.to_slice (Array.make 1#usize [1#u8])])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) = qChallengeInput (toState a) := by
  rw [flatMap_parts_2, array_to_slice_val, array32_map_sourceByte_eq_bytes,
    slice_arr1_map, sourceByte_one]
  rfl

private theorem flatMap_advance_eq (a : Array U8 32#usize) :
    (Array.to_slice (Array.make 2#usize
      [Array.to_slice a, Array.to_slice (Array.make 1#usize [2#u8])])).val.flatMap
      (fun part => part.val.map Asm.sourceByte) = qAdvanceInput (toState a) := by
  rw [flatMap_parts_2, array_to_slice_val, array32_map_sourceByte_eq_bytes,
    slice_arr1_map, sourceByte_two]
  rfl

/-- Exact 3-query class of `Transcript.block` (`transcript.rs:22-27`):
1 absorb at `(row, payload)`, 1 squeeze (`st || 1`), 1 advance (`st || 2`). -/
theorem transcript_block_obi (st : TrData) (row : U8) (payload : Slice U8) :
    OracleBoundedInRes (liftTrPair (Array U8 32#usize))
      (fun H => transcript.Transcript.block Asm.oracleDigest (liftTr st H) row payload) 3
      (fun q =>
        q = qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte) ∨
        (∃ st' : State, q = qChallengeInput st') ∨
        (∃ st' : State, q = qAdvanceInput st')) := by
  unfold transcript.Transcript.block
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_absorb_obi st row payload) (fun _ h => Or.inl h))
    (by decide) fun st1 => ?_
  dsimp only [liftTr]
  apply obiRes_bind_const_eq; intro s hs; have hs' := q_res_lift_eq_ok hs; subst hs'
  apply obiRes_bind_const_eq; intro s1 hs1; have hs1' := q_res_lift_eq_ok hs1; subst hs1'
  apply obiRes_bind_const_eq; intro s2 hs2; have hs2' := q_res_lift_eq_ok hs2; subst hs2'
  refine obiRes_bind_sub
    (obiRes_digest _ (Or.inr (Or.inl ⟨toState st1, flatMap_squeeze_eq st1⟩)))
    (by decide) fun blk => ?_
  apply obiRes_bind_const_eq; intro s3 hs3; have hs3' := q_res_lift_eq_ok hs3; subst hs3'
  apply obiRes_bind_const_eq; intro s4 hs4; have hs4' := q_res_lift_eq_ok hs4; subst hs4'
  apply obiRes_bind_const_eq; intro s5 hs5; have hs5' := q_res_lift_eq_ok hs5; subst hs5'
  refine obiRes_bind_sub
    (obiRes_digest _ (Or.inr (Or.inr ⟨toState st1, flatMap_advance_eq st1⟩)))
    (by decide) fun a => ?_
  exact obiRes_ok_lift (liftTrPair (Array U8 32#usize)) (blk, a) _

theorem transcript_scalar_k_obi (st : TrData) (row : U8) (payload : Slice U8) :
    OracleBoundedInRes (liftTrPair aspis_core.field.QM31)
      (fun H => transcript.Transcript.scalar_k Asm.oracleDigest (liftTr st H) row payload) 3
      (fun q =>
        q = qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte) ∨
        (∃ st' : State, q = qChallengeInput st') ∨
        (∃ st' : State, q = qAdvanceInput st')) := by
  unfold transcript.Transcript.scalar_k
  refine obiRes_bind_sub (transcript_block_obi st row payload) (by decide) fun p => ?_
  rcases p with ⟨a, st1⟩
  dsimp only [liftTrPair]
  apply obiRes_bind_const; intro out
  apply obiRes_bind_const; intro _
  apply obiRes_bind_const; intro _
  apply obiRes_bind_const; intro _
  exact obiRes_ok_lift (liftTrPair aspis_core.field.QM31) (out, st1) _

theorem transcript_scalar_obi (st : TrData) (row : U8) (payload : Slice U8) (nonzero : Bool) :
    OracleBoundedInRes (liftTrPair aspis_core.field.wide_exact.WideExact)
      (fun H => transcript.Transcript.scalar Asm.oracleDigest (liftTr st H) row payload nonzero) 3
      (fun q =>
        q = qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte) ∨
        (∃ st' : State, q = qChallengeInput st') ∨
        (∃ st' : State, q = qAdvanceInput st')) := by
  unfold transcript.Transcript.scalar
  refine obiRes_bind_sub (transcript_block_obi st row payload) (by decide) fun p => ?_
  rcases p with ⟨blk, st1⟩
  dsimp only [liftTrPair]
  apply obiRes_bind_const; intro out
  apply obiRes_bind_const; intro _
  apply obiRes_bind_const; intro _
  exact obiRes_ok_lift (liftTrPair aspis_core.field.wide_exact.WideExact) (out, st1) _

private theorem obiRes_bind_squeeze_step {α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    (st : Array U8 32#usize) (k : Array U8 32#usize → Hash → Result β₂)
    {B : Nat} {P : Bytes → Prop}
    (hB : 1 ≤ B) (hP : P (qChallengeInput (toState st)))
    (hk : ∀ a, OracleBoundedInRes lift2 (fun H => k a H) (B - 1) P) :
    OracleBoundedInRes lift2
      (fun H => do
        let s ← Aeneas.Std.lift (Array.to_slice st)
        let s1 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [1#u8]))
        let s2 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s, s1]))
        let a ← Asm.oracleDigest.digest H s2
        k a H) B P := by
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
  simp only [← bind_tc_eq]
  refine obiRes_bind_id_sub (obiRes_digest _ (by rw [flatMap_squeeze_eq]; exact hP)) hB hk

private theorem obiRes_bind_advance_step {α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    (st : Array U8 32#usize) (k : Array U8 32#usize → Hash → Result β₂)
    {B : Nat} {P : Bytes → Prop}
    (hB : 1 ≤ B) (hP : P (qAdvanceInput (toState st)))
    (hk : ∀ a, OracleBoundedInRes lift2 (fun H => k a H) (B - 1) P) :
    OracleBoundedInRes lift2
      (fun H => do
        let s ← Aeneas.Std.lift (Array.to_slice st)
        let s1 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [2#u8]))
        let s2 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s, s1]))
        let a ← Asm.oracleDigest.digest H s2
        k a H) B P := by
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
  simp only [← bind_tc_eq]
  refine obiRes_bind_id_sub (obiRes_digest _ (by rw [flatMap_advance_eq]; exact hP)) hB hk

/-- Exact 17-query class of `Transcript.queries` (`transcript.rs:40-84`):
1 absorb at `(row, payload)` + 8 squeezes (`st || 1`) + 8 advances (`st || 2`). -/
theorem transcript_queries_obi (st : TrData) (row : U8) (payload : Slice U8) :
    OracleBoundedInRes (liftTrPair (core.result.Result (Array U32 22#usize) verifier.Error))
      (fun H => transcript.Transcript.queries Asm.oracleDigest (liftTr st H) row payload) 17
      (fun q =>
        q = qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte) ∨
        (∃ st' : State, q = qChallengeInput st') ∨
        (∃ st' : State, q = qAdvanceInput st')) := by
  unfold transcript.Transcript.queries
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_absorb_obi st row payload) (fun _ h => Or.inl h))
    (by decide) fun st1 => ?_
  dsimp only [liftTr]
  repeat (
    first
    | (refine obiRes_bind_squeeze_step _ _ (by decide) (Or.inr (Or.inl ⟨toState _, rfl⟩)) fun _ => ?_)
    | (refine obiRes_bind_advance_step _ _ (by decide) (Or.inr (Or.inr ⟨toState _, rfl⟩)) fun _ => ?_)
    | (apply obiRes_bind_const; intro _)
    | (split)
    | (exact obiRes_mono_B (obiRes_ok_lift (liftTrPair _) (_, _) _) (Nat.zero_le _))
  )

/-- Exact 1-query class of `SemanticTranscript.new` (`r1_wire.rs:311-318`):
`qSemanticInitAddress (pubBytes.val.map sourceByte) (toState c1Root)`. -/
theorem sem_new_obi (pubBytes : Slice U8) (c1Root : Array U8 32#usize) :
    OracleBoundedInRes liftSemRes
      (fun H => r1_wire.SemanticTranscript.new Asm.oracleDigest H pubBytes c1Root) 1
      (fun q => q = qSemanticInitAddress (pubBytes.val.map Asm.sourceByte) (toState c1Root)) := by
  unfold r1_wire.SemanticTranscript.new
  apply obiRes_bind_const_eq; intro r hr
  apply obiRes_bind_const_eq; intro r1 hr1
  apply obiRes_bind_const_eq; intro cf hcf
  cases cf with
  | Continue val =>
    have hval_ok : r = core.result.Result.Ok val := by
      cases r with
      | Ok v =>
        simp only [core.result.Result.map_err] at hr1
        have h1 := (res_ok_inj hr1).symm; subst h1
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        have h2 := res_ok_inj hcf
        cases h2; rfl
      | Err e =>
        simp only [core.result.Result.map_err] at hr1
        obtain ⟨e', he', hmap⟩ := res_bind_eq_ok hr1
        have h1 := (res_ok_inj hmap).symm; subst h1
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        have h2 := res_ok_inj hcf
        cases h2
    subst hval_ok
    have hval_eq : val.val = pubBytes.val.length := by
      have h1 := try_from_u32_usize_ok_val (Slice.len pubBytes) val hr
      simpa [Slice.len] using h1
    apply obiRes_bind_const_eq; intro s hs; have hs' := q_res_lift_eq_ok hs
    apply obiRes_bind_const_eq; intro a ha; have ha' := q_res_lift_eq_ok ha
    apply obiRes_bind_const_eq; intro s1 hs1; have hs1' := q_res_lift_eq_ok hs1
    apply obiRes_bind_const_eq; intro s2 hs2; have hs2' := q_res_lift_eq_ok hs2
    apply obiRes_bind_const_eq; intro s3 hs3; have hs3' := q_res_lift_eq_ok hs3
    have hflat : s3.val.flatMap (fun part => part.val.map Asm.sourceByte) =
        qSemanticInitAddress (pubBytes.val.map Asm.sourceByte) (toState c1Root) := by
      rw [hs3', flatMap_parts_5, r1_wire_domain_map_sourceByte, hs', slice_arr1_map, sourceByte_zero,
        hs1', array_to_slice_val, ha', u32_to_le_bytes_map_sourceByte, hval_eq,
        hs2', array_to_slice_val, array32_map_sourceByte_eq_bytes]
      simp [qSemanticInitAddress]
    refine obiRes_bind_id_sub (obiRes_digest s3 hflat) (by decide) fun a1 => ?_
    exact obiRes_ok_lift liftSemRes (core.result.Result.Ok ⟨a1, 0#u8⟩) _
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never (α := r1_wire.SemanticTranscript Hash) residual
    refine obiRes_congr (fun _ => he) ?_
    exact obiRes_mono_B (obiRes_ok_lift liftSemRes (core.result.Result.Err e) _) (Nat.zero_le _)

/-- Exact 3-query class of `SemanticTranscript.sample_block_validated` (`r1_wire.rs:326-340`):
1 semantic absorb at `(row, framed)` + 1 squeeze + 1 advance. -/
theorem sem_sample_block_validated_obi (s : SemData) (row : U8) (framed : Slice U8) :
    OracleBoundedInRes (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.sample_block_validated Asm.oracleDigest (liftSem s H) row framed) 3
      (fun q =>
        q = qSemanticAbsorbAddress (toState s.state) row.val (framed.val.map Asm.sourceByte) ∨
        (∃ st' : State, q = qChallengeInput st') ∨
        (∃ st' : State, q = qAdvanceInput st')) := by
  unfold r1_wire.SemanticTranscript.sample_block_validated liftSem
  dsimp only
  apply obiRes_ite
  · intro _
    exact obiRes_mono_B
      (obiRes_ok_lift (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
        (core.result.Result.Err (r1_wire.Error.RowOrder s.next_row row), s) _) (Nat.zero_le _)
  · intro _
    apply obiRes_bind_const_eq; intro s0 hs0; have hs0' := q_res_lift_eq_ok hs0
    apply obiRes_bind_const_eq; intro i hi; have hi' := q_res_lift_eq_ok hi
    apply obiRes_bind_const_eq; intro s1 hs1; have hs1' := q_res_lift_eq_ok hs1
    apply obiRes_bind_const_eq; intro s2 hs2; have hs2' := q_res_lift_eq_ok hs2
    have hflat : s2.val.flatMap (fun part => part.val.map Asm.sourceByte) =
        qSemanticAbsorbAddress (toState s.state) row.val (framed.val.map Asm.sourceByte) := by
      rw [hs2', flatMap_parts_3, hs0', array_to_slice_val, array32_map_sourceByte_eq_bytes,
        hs1', slice_arr2_map, sourceByte_zero, hi', sourceByte_wrapping_add_160]
      rfl
    refine obiRes_bind_id_sub (obiRes_digest s2 (Or.inl hflat)) (by decide) fun absorbed => ?_
    apply obiRes_bind_const_eq; intro s3 hs3; have hs3' := q_res_lift_eq_ok hs3; subst hs3'
    apply obiRes_bind_const_eq; intro s4 hs4; have hs4' := q_res_lift_eq_ok hs4; subst hs4'
    apply obiRes_bind_const_eq; intro s5 hs5; have hs5' := q_res_lift_eq_ok hs5; subst hs5'
    refine obiRes_bind_id_sub
      (obiRes_digest _ (Or.inr (Or.inl ⟨toState absorbed, flatMap_squeeze_eq absorbed⟩)))
      (by decide) fun blk => ?_
    apply obiRes_bind_const_eq; intro s6 hs6; have hs6' := q_res_lift_eq_ok hs6; subst hs6'
    apply obiRes_bind_const_eq; intro s7 hs7; have hs7' := q_res_lift_eq_ok hs7; subst hs7'
    apply obiRes_bind_const_eq; intro s8 hs8; have hs8' := q_res_lift_eq_ok hs8; subst hs8'
    refine obiRes_bind_id_sub
      (obiRes_digest _ (Or.inr (Or.inr ⟨toState absorbed, flatMap_advance_eq absorbed⟩)))
      (by decide) fun a => ?_
    apply obiRes_bind_const; intro i1
    exact obiRes_ok_lift (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
      (core.result.Result.Ok blk, ⟨a, i1⟩) _

/-- Semantic-step predicate (rows `0..26` semantic absorb, squeeze, or advance). -/
def isSemStepQuery (q : Bytes) : Prop :=
  (∃ (st : State) (row : Nat) (framed : Bytes),
    row ≤ 26 ∧ q = qSemanticAbsorbAddress st row framed) ∨
  (∃ st : State, q = qChallengeInput st) ∨
  (∃ st : State, q = qAdvanceInput st)

theorem isSemStepQuery_to_packClass
    {pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    {w : Slice U8} {q : Bytes} (h : isSemStepQuery q) :
    PackQueryClass pub w q := by
  rcases h with ⟨st, row, framed, hrow, rfl⟩ | ⟨st, rfl⟩ | ⟨st, rfl⟩
  · exact .coreSemanticAbsorb st row hrow framed (.prevSemanticInitOrAdvance row) rfl
  · exact .duplexSqueeze st .prevAbsorbOrQueryAdvance rfl
  · exact .duplexAdvance st .prevAbsorbOrQueryAdvance rfl

theorem sem_semantic_validated_obi (s : SemData) (rec : r1_wire.ValidatedRecord) :
    OracleBoundedInRes (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.semantic_validated Asm.oracleDigest (liftSem s H) rec) 3
      isSemStepQuery := by
  unfold r1_wire.SemanticTranscript.semantic_validated
  apply obiRes_bind_const; intro row
  apply obiRes_ite
  · intro _
    exact obiRes_mono_B
      (obiRes_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
        (core.result.Result.Err r1_wire.Error.InvalidRow, s) _) (Nat.zero_le _)
  · intro hnotgt
    have hrow26 : row.val ≤ 26 := by
      have h1 : ¬ (24 < row.val) := hnotgt
      omega
    apply obiRes_bind_const; intro framed
    refine obiRes_bind_sub
      (obiRes_mono_P (sem_sample_block_validated_obi s row framed) (fun q hq => by
        rcases hq with rfl | hsq | hadv
        · exact Or.inl ⟨toState s.state, row.val, framed.val.map Asm.sourceByte, hrow26, rfl⟩
        · exact Or.inr (Or.inl hsq)
        · exact Or.inr (Or.inr hadv)))
      (by decide) fun p => ?_
    rcases p with ⟨r, s1⟩
    dsimp only [liftSemPair]
    apply obiRes_bind_const; intro cf
    cases cf with
    | Continue val =>
      apply obiRes_bind_const; intro q
      exact obiRes_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
        (core.result.Result.Ok q, s1) _
    | Break residual =>
      apply obiRes_bind_const; intro r1
      exact obiRes_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
        (r1, s1) _

theorem sem_circle_validated_obi (s : SemData) (rec : r1_wire.ValidatedRecord) :
    OracleBoundedInRes (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.circle_validated Asm.oracleDigest (liftSem s H) rec) 3
      isSemStepQuery := by
  unfold r1_wire.SemanticTranscript.circle_validated
  apply obiRes_bind_const; intro row
  split
  · apply obiRes_bind_const; intro framed
    refine obiRes_bind_sub
      (obiRes_mono_P (sem_sample_block_validated_obi s 25#u8 framed) (fun q hq => by
        rcases hq with rfl | hsq | hadv
        · exact Or.inl ⟨toState s.state, (25#u8).val, framed.val.map Asm.sourceByte, by decide, rfl⟩
        · exact Or.inr (Or.inl hsq)
        · exact Or.inr (Or.inr hadv)))
      (by decide) fun p => ?_
    rcases p with ⟨r, s1⟩
    dsimp only [liftSemPair]
    apply obiRes_bind_const; intro cf
    cases cf with
    | Continue val =>
      apply obiRes_bind_const; intro scp
      exact obiRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (core.result.Result.Ok scp, s1) _
    | Break residual =>
      apply obiRes_bind_const; intro r1
      exact obiRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (r1, s1) _
  · apply obiRes_bind_const; intro framed
    refine obiRes_bind_sub
      (obiRes_mono_P (sem_sample_block_validated_obi s 26#u8 framed) (fun q hq => by
        rcases hq with rfl | hsq | hadv
        · exact Or.inl ⟨toState s.state, (26#u8).val, framed.val.map Asm.sourceByte, by decide, rfl⟩
        · exact Or.inr (Or.inl hsq)
        · exact Or.inr (Or.inr hadv)))
      (by decide) fun p => ?_
    rcases p with ⟨r, s1⟩
    dsimp only [liftSemPair]
    apply obiRes_bind_const; intro cf
    cases cf with
    | Continue val =>
      apply obiRes_bind_const; intro scp
      exact obiRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (core.result.Result.Ok scp, s1) _
    | Break residual =>
      apply obiRes_bind_const; intro r1
      exact obiRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (r1, s1) _
  · exact obiRes_mono_B
      (obiRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (core.result.Result.Err r1_wire.Error.InvalidRow, s) _) (Nat.zero_le _)

/-! ## 3. `r1_wire.begin` (`≤ 45`) and `r1_semantic.verify_unobserved` (`≤ 82`) -/

theorem r1_wire_begin_obi (pref : r1_wire.Prefix) (s : SemData) :
    OracleBoundedInRes (liftSemPair (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error))
      (fun H => r1_wire.begin Asm.oracleDigest pref (liftSem s H)) 45 isSemStepQuery := by
  unfold r1_wire.begin
  repeat (
    first
    | (apply obiRes_bind_const; intro _)
    | (refine obiRes_bind_sub (sem_semantic_validated_obi _ _) (by decide) fun p => ?_;
       rcases p with ⟨_, _⟩; dsimp only [liftSemPair])
    | (split)
    | (exact obiRes_mono_B (obiRes_ok_lift (liftSemPair _) (_, _) _) (Nat.zero_le _))
  )

theorem r1_semantic_round_obi (pref : r1_wire.Prefix) (s : SemData)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : Usize)
    (round_checks : Array (Array aspis_core.field.QM31 3#usize) 10#usize) :
    OracleBoundedInRes liftRoundsRes
      (fun H => r1_semantic.semantic_round Asm.oracleDigest pref (liftSem s H) alpha running round round_checks) 3
      isSemStepQuery := by
  unfold r1_semantic.semantic_round
  repeat (
    first
    | (apply obiRes_bind_const; intro _)
    | (refine obiRes_bind_sub (sem_semantic_validated_obi _ _) (by decide) fun p => ?_;
       rcases p with ⟨_, _⟩; dsimp only [liftSemPair])
    | (apply obiRes_ite <;> intro _)
    | (split)
    | (rename_i residual;
       obtain ⟨e, he⟩ := from_residual_never
         (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
           r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
         residual;
       refine obiRes_congr (fun _ => he) ?_;
       exact obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e) _) (Nat.zero_le _))
    | (exact obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err _) _) (Nat.zero_le _))
    | (exact obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Ok (_, _, _, _)) _) (Nat.zero_le _))
  )

theorem r1_semantic_rounds_obi (pref : r1_wire.Prefix) (s : SemData) :
    OracleBoundedInRes liftRoundsRes
      (fun H => r1_semantic.semantic_rounds Asm.oracleDigest pref (liftSem s H)) 30 isSemStepQuery := by
  unfold r1_semantic.semantic_rounds
  apply obiRes_bind_const; intro r
  apply obiRes_bind_const; intro cf
  cases cf with
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never
      (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
        r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
      residual
    refine obiRes_congr (fun _ => he) ?_
    exact obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e) _) (Nat.zero_le _)
  | Continue vr =>
    apply obiRes_bind_const; intro r1
    apply obiRes_bind_const; intro cf1
    cases cf1 with
    | Break residual =>
      obtain ⟨e, he⟩ := from_residual_never
        (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
          r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
        residual
      refine obiRes_congr (fun _ => he) ?_
      exact obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e) _) (Nat.zero_le _)
    | Continue val =>
      apply obiRes_bind_const; intro running
      dsimp +zeta +zetaHave only
      have handle : ∀ {B : Nat} (s0 : SemData) (al : Array aspis_core.field.QM31 10#usize)
          (run : aspis_core.field.QM31) (rnd : Usize)
          (rc : Array (Array aspis_core.field.QM31 3#usize) 10#usize)
          (k : Hash → core.result.Result (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
            r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) r1_wire.Error →
            Result (core.result.Result (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
              r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) r1_wire.Error)),
          3 ≤ B →
          (∀ r, OracleBoundedInRes liftRoundsRes (fun H => k H (liftRoundsRes r H)) (B - 3) isSemStepQuery) →
          OracleBoundedInRes liftRoundsRes
            (fun H => r1_semantic.semantic_round Asm.oracleDigest pref (liftSem s0 H) al run rnd rc >>= fun r => k H r)
            B isSemStepQuery :=
        fun s0 al run rnd rc k hB hk => obiRes_bind_sub (r1_semantic_round_obi pref s0 al run rnd rc) hB hk
      refine handle s _ running 0#usize _ _ (by decide) fun r => ?_
      rcases r with tup | e
      · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        refine handle _ _ _ 1#usize _ _ (by decide) fun r => ?_
        rcases r with tup | e
        · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          refine handle _ _ _ 2#usize _ _ (by decide) fun r => ?_
          rcases r with tup | e
          · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            refine handle _ _ _ 3#usize _ _ (by decide) fun r => ?_
            rcases r with tup | e
            · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              refine handle _ _ _ 4#usize _ _ (by decide) fun r => ?_
              rcases r with tup | e
              · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                refine handle _ _ _ 5#usize _ _ (by decide) fun r => ?_
                rcases r with tup | e
                · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                  refine handle _ _ _ 6#usize _ _ (by decide) fun r => ?_
                  rcases r with tup | e
                  · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                    refine handle _ _ _ 7#usize _ _ (by decide) fun r => ?_
                    rcases r with tup | e
                    · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      refine handle _ _ _ 8#usize _ _ (by decide) fun r => ?_
                      rcases r with tup | e
                      · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                        refine handle _ _ _ 9#usize _ _ (by decide) fun r => ?_
                        rcases r with tup | e
                        · rcases tup with ⟨r10, a10, s10, rc10⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                          exact obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Ok (r10, a10, s10, rc10)) _) (Nat.zero_le _)
                        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obiRes_congr (fun _ => he') (obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e') _) (Nat.zero_le _))
                      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obiRes_congr (fun _ => he') (obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e') _) (Nat.zero_le _))
                    · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obiRes_congr (fun _ => he') (obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e') _) (Nat.zero_le _))
                  · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obiRes_congr (fun _ => he') (obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e') _) (Nat.zero_le _))
                · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obiRes_congr (fun _ => he') (obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e') _) (Nat.zero_le _))
              · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obiRes_congr (fun _ => he') (obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e') _) (Nat.zero_le _))
            · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obiRes_congr (fun _ => he') (obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e') _) (Nat.zero_le _))
          · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obiRes_congr (fun _ => he') (obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e') _) (Nat.zero_le _))
        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obiRes_congr (fun _ => he') (obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e') _) (Nat.zero_le _))
      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obiRes_congr (fun _ => he') (obiRes_mono_B (obiRes_ok_lift liftRoundsRes (core.result.Result.Err e') _) (Nat.zero_le _))

private theorem sem_state_obi (s : SemData) (P : Bytes → Prop) :
    OracleBoundedInRes (idLift (Array U8 32#usize))
      (fun H => r1_wire.SemanticTranscript.impl.state Asm.oracleDigest (liftSem s H)) 0 P := by
  unfold r1_wire.SemanticTranscript.impl.state liftSem
  exact obiRes_const (ok s.state) P

theorem r1_semantic_verify_finish_obi
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (pref : r1_wire.Prefix) (s : SemData)
    (ch : aspis_core.state_only_prefix.r0.Challenges) :
    OracleBoundedInRes liftVerRes
      (fun H => r1_semantic.verify_finish_unobserved Asm.oracleDigest pub pref (liftSem s H) ch) 36
      isSemStepQuery := by
  unfold r1_semantic.verify_finish_unobserved
  refine obiRes_bind_sub (r1_semantic_rounds_obi pref s) (by decide) fun r => ?_
  cases r with
  | Err e =>
    simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    obtain ⟨e', he'⟩ := from_residual_never (α := r1_semantic.Verified Hash) (core.result.Result.Err e)
    refine obiRes_congr (fun _ => he') ?_
    exact obiRes_mono_B (obiRes_ok_lift liftVerRes (core.result.Result.Err e') _) (Nat.zero_le _)
  | Ok tup =>
    rcases tup with ⟨running, alpha, st1, round_checks⟩
    simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    simp only [← bind_tc_eq]
    repeat (
      first
      | (apply obiRes_bind_const; intro _)
      | (refine obiRes_bind_id_sub (sem_state_obi _ _) (by decide) fun _ => ?_)
      | (refine obiRes_bind_sub (sem_circle_validated_obi _ _) (by decide) fun p => ?_;
         rcases p with ⟨_, _⟩; dsimp only [liftSemPair])
      | (apply obiRes_ite <;> intro _)
      | (split)
      | (rename_i residual;
         obtain ⟨e, he⟩ := from_residual_never (α := r1_semantic.Verified Hash) residual;
         refine obiRes_congr (fun _ => he) ?_;
         exact obiRes_mono_B (obiRes_ok_lift liftVerRes (core.result.Result.Err e) _) (Nat.zero_le _))
      | (exact obiRes_mono_B (obiRes_ok_lift liftVerRes (core.result.Result.Err _) _) (Nat.zero_le _))
      | (exact obiRes_mono_B (obiRes_ok_lift liftVerRes (core.result.Result.Ok {
            roots := _, challenges := _, alpha := _, claims := _, extra := _,
            before_z1 := _, state_before_z0 := _, z := _,
            transcript := { state := _, hash := (), next_row := _ },
            round_checks := _, terminal := _, masked_terminal := _ }) _) (Nat.zero_le _))
    )

theorem r1_semantic_public_transcript_obi
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1Root : Array U8 32#usize) :
    OracleBoundedInRes liftSemRes
      (fun H => r1_semantic.public_transcript Asm.oracleDigest pub H c1Root) 1
      (fun q => ∃ pubBytes : Bytes,
        corePublicBytes pub = some pubBytes ∧ q = qSemanticInitAddress pubBytes (toState c1Root)) := by
  unfold r1_semantic.public_transcript
  apply obiRes_bind_const_eq; intro r hr
  apply obiRes_bind_const_eq; intro r1 hr1
  apply obiRes_bind_const_eq; intro cf hcf
  cases cf with
  | Continue val =>
    have hval_ok : r = core.result.Result.Ok val := by
      cases r with
      | Ok v =>
        simp only [core.result.Result.map_err, bind_ok] at hr1
        have h1 := (res_ok_inj hr1).symm; subst h1
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        have h2 := res_ok_inj hcf
        cases h2; rfl
      | Err e =>
        simp only [core.result.Result.map_err, bind_ok] at hr1
        obtain ⟨e', he', hmap⟩ := res_bind_eq_ok hr1
        have h1 := (res_ok_inj hmap).symm; subst h1
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        have h2 := res_ok_inj hcf
        cases h2
    subst hval_ok
    have hpub : corePublicBytes pub = some ((alloc.vec.Vec.deref val).val.map Asm.sourceByte) := by
      unfold corePublicBytes
      rw [hr]
      simp only [Result.match.ok]
    exact obiRes_mono_P (sem_new_obi (alloc.vec.Vec.deref val) c1Root) (fun q hq =>
      ⟨(alloc.vec.Vec.deref val).val.map Asm.sourceByte, hpub, hq⟩)
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never (α := r1_wire.SemanticTranscript Hash) residual
    refine obiRes_congr (fun _ => he) ?_
    exact obiRes_mono_B (obiRes_ok_lift liftSemRes (core.result.Result.Err e) _) (Nat.zero_le _)

theorem r1_semantic_verify_unobserved_obi
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w semBytes : Slice U8) :
    OracleBoundedInRes liftVerRes
      (fun H => r1_semantic.verify_unobserved Asm.oracleDigest pub semBytes H) 82
      (PackQueryClass pub w) := by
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
      (obiRes_mono_P (r1_semantic_public_transcript_obi pub pref.c1_root) (fun q ⟨pb, hpb, hq⟩ => by
        rw [hq]; exact .coreTranscriptInit pb (toState pref.c1_root) hpb))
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
        (obiRes_mono_P (r1_wire_begin_obi pref st0) (fun _ h => isSemStepQuery_to_packClass h))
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
          (fun _ h => isSemStepQuery_to_packClass h)

/-! ## 4. `second_alpha` (`≤ 3`) and `Prepared.new` (`≤ 33`) -/

private theorem coreOpeningRow_to_packClass
    {pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    {w : Slice U8} (st : TrData) (row : U8) (payload : Slice U8)
    (hrow : 27 ≤ row.val ∧ row.val ≤ 32) :
    ∀ q, (q = qOpeningAbsorbAddress (toState st) row.val (payload.val.map Asm.sourceByte) ∨
      (∃ st' : State, q = qChallengeInput st') ∨
      (∃ st' : State, q = qAdvanceInput st')) → PackQueryClass pub w q := by
  intro q hq
  rcases hq with rfl | ⟨st', rfl⟩ | ⟨st', rfl⟩
  · exact .coreOpeningAbsorb (toState st) row.val hrow (payload.val.map Asm.sourceByte)
      (.prevReseedOrOpeningAdvance row.val) rfl
  · exact .duplexSqueeze st' .prevAbsorbOrQueryAdvance rfl
  · exact .duplexAdvance st' .prevAbsorbOrQueryAdvance rfl

theorem second_alpha_obi
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w : Slice U8) (st : TrData) (v : verifier.View) :
    OracleBoundedInRes (liftTrPair aspis_core.field.wide_exact.WideExact)
      (fun H => verifier.second_alpha Asm.oracleDigest (liftTr st H) v) 3
      (PackQueryClass pub w) := by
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
      (coreOpeningRow_to_packClass st 30#u8 _ (by decide))
  · intro _
    exact obiRes_mono_B
      (obiRes_ok_lift (liftTrPair _) (aspis_core.field.wide_exact.WideExact.ZERO, st) _) (by omega)

theorem prepared_new_obi (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w : Slice U8) (v : VerData) (vw : verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    OracleBoundedInRes (idLift ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize))
      (fun H => verifier.Prepared.new Asm.oracleDigest (liftVer v H) vw H g) 33
      (PackQueryClass pub w) := by
  unfold verifier.Prepared.new
  simp only [sem_state_liftVer, bind_ok]
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_new_obi v.transcript.state vw.variant) (fun q ⟨tag, htag, hq⟩ => by
      rw [hq]; exact .coreOpeningReseed tag htag (toState v.transcript.state) .prevRow26Advance rfl))
    (by decide) fun t => ?_
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_scalar_obi t 27#u8 vw.y1 true)
      (coreOpeningRow_to_packClass t 27#u8 vw.y1 (by decide)))
    (by decide) fun p1 => ?_
  rcases p1 with ⟨gamma, t1⟩; dsimp only [liftTrPair]
  apply obiRes_bind_const; intro _
  apply obiRes_bind_const; intro s
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_scalar_obi t1 28#u8 s false)
      (coreOpeningRow_to_packClass t1 28#u8 s (by decide)))
    (by decide) fun p2 => ?_
  rcases p2 with ⟨kappa, t2⟩; dsimp only [liftTrPair]
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_scalar_obi t2 29#u8 vw.round0 false)
      (coreOpeningRow_to_packClass t2 29#u8 vw.round0 (by decide)))
    (by decide) fun p3 => ?_
  rcases p3 with ⟨alpha0, t3⟩; dsimp only [liftTrPair]
  refine obiRes_bind_sub (second_alpha_obi pub w t3 vw) (by decide) fun p4 => ?_
  rcases p4 with ⟨we, t4⟩; dsimp only [liftTrPair]
  apply obiRes_bind_const; intro i
  apply obiRes_ite <;> intro _
  · refine obiRes_bind_sub
      (obiRes_mono_P (transcript_queries_obi t4 31#u8 vw.final_message)
        (coreOpeningRow_to_packClass t4 31#u8 vw.final_message (by decide)))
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
          (Std.U8.wrapping_add 31#u8 1#u8).val ≤ 32 := by
        rw [u8_wrapping_add_val 31#u8 1#u8 (by decide)]; decide
      refine obiRes_bind_sub
        (obiRes_mono_P (transcript_scalar_k_obi t5 (Std.U8.wrapping_add 31#u8 1#u8) s1)
          (coreOpeningRow_to_packClass t5 _ s1 h32))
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
        (coreOpeningRow_to_packClass t4 30#u8 vw.final_message (by decide)))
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
          (Std.U8.wrapping_add 30#u8 1#u8).val ≤ 32 := by
        rw [u8_wrapping_add_val 30#u8 1#u8 (by decide)]; decide
      refine obiRes_bind_sub
        (obiRes_mono_P (transcript_scalar_k_obi t5 (Std.U8.wrapping_add 30#u8 1#u8) s1)
          (coreOpeningRow_to_packClass t5 _ s1 h31))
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

/-! ## 5. `prepare_packed` (`≤ 115`), `final_sumcheck_vectors` (`≤ 115`), `final_sumcheck_rounds` (`≤ 21`), `one_tx.pack` (`≤ 136`) -/

theorem prepare_packed_obi (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    OracleBoundedInRes (idLift ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize))
      (fun H => verifier.candidate.one_tx.prepare_packed Asm.oracleDigest pub proof H hook g) 115
      (PackQueryClass pub proof) := by
  unfold verifier.candidate.one_tx.prepare_packed
  repeat (
    first
    | (apply obiRes_bind_const; intro _)
    | (split)
    | (exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _))
    | (refine obiRes_bind_sub (r1_semantic_verify_unobserved_obi pub proof _) (by decide) fun r5 => ?_;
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
         exact prepared_new_obi platform pub proof val2 _ g)
  )

theorem final_sumcheck_vectors_obi (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBoundedInRes (idLift (core.result.Result
        (verifier.Prepared × aspis_core.field.wide_exact.WideExact ×
          aspis_core.field.wide_exact.WideExact ×
          alloc.vec.Vec aspis_core.field.wide_exact.WideExact ×
          alloc.vec.Vec aspis_core.field.wide_exact.WideExact ×
          alloc.vec.Vec aspis_core.field.QM31) verifier.Error))
      (fun H => verifier.candidate.one_tx.final_sumcheck_vectors Asm.oracleDigest pub proof H) 115
      (PackQueryClass pub proof) := by
  unfold verifier.candidate.one_tx.final_sumcheck_vectors
  apply obiRes_bind_const; intro r
  apply obiRes_bind_const; intro cf
  cases cf with
  | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
  | Continue _ =>
    apply obiRes_bind_const; intro r1
    apply obiRes_bind_const; intro cf1
    cases cf1 with
    | Break _ => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
    | Continue _ =>
      dsimp +zeta +zetaHave only
      refine obiRes_bind_id_sub (prepare_packed_obi platform pub proof _ _) (by decide) fun pr => ?_
      exact obiRes_const _ _

/-- Tight predicate for `one_tx` final-sumcheck queries (`ROW_CLAIMS=33`, `ROW_ROUND+b=34..39`):
every query is either a Class-D `one_tx` duplex absorb (label `193..199`, len `64`) or a
duplex squeeze/advance (`st || 1`, `st || 2`). -/
def isFinalSumcheckQuery (q : Bytes) : Prop :=
  isClassD q ∨ isClassSqueezeAdvance q

theorem isFinalSumcheckQuery_to_packClass
    {pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    {w : Slice U8} {q : Bytes} (h : isFinalSumcheckQuery q) :
    PackQueryClass pub w q := by
  rcases h with ⟨st, row, payload, hrow, hlen, rfl⟩ | ⟨st, rfl⟩ | ⟨st, rfl⟩
  · by_cases h33 : row = 33
    · exact .oneTxDuplexAbsorb st row hrow payload hlen .prevCoreStateAndChallenges (Or.inl ⟨h33, rfl⟩)
    · exact .oneTxDuplexAbsorb st row hrow payload hlen
        (.prevFinalRoundStateAndChallenges (row - 34)) (Or.inr ⟨by omega, rfl⟩)
  · exact .duplexSqueeze st .prevAbsorbOrQueryAdvance rfl
  · exact .duplexAdvance st .prevAbsorbOrQueryAdvance rfl

theorem final_sumcheck_rounds_loop1_obi (platform : I1.PlatformWord64)
    (i : U32) :
    ∀ (rem : Nat) (s : Usize)
      (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
      (t : TrData)
      (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
      (out : alloc.vec.Vec U8),
      s.val + rem = 6 →
      OracleBoundedInRes (idLift (alloc.vec.Vec U8))
        (fun H => verifier.candidate.one_tx.final_sumcheck_rounds_loop1 Asm.oracleDigest
          { start := s, «end» := 6#usize } f (liftTr t H) u i out) (3 * rem)
        isFinalSumcheckQuery := by
  intro rem
  induction rem with
  | zero =>
    intro s f t u out hs
    refine obiRes_congr (fun H => ?_) (obiRes_mono_B (obiRes_const (ok out) _) (Nat.zero_le _))
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1
    rw [loop_step_5, final_sumcheck_rounds_loop1_body_none Asm.oracleDigest i s (by omega), bind_ok]
  | succ m ih =>
    intro s f t u out hs
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 6#usize (by simp; omega) (by simp)
    refine obiRes_congr (fun H => ?_) (?_ : OracleBoundedInRes (idLift (alloc.vec.Vec U8))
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
          { start := s', «end» := 6#usize } next_f1 rt.2 next_u1 i out2) (3 * (m + 1))
      isFinalSumcheckQuery)
    · unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1
      rw [loop_step_5, final_sumcheck_rounds_loop1_body_some Asm.oracleDigest i s s' hnext]
      simp only [bind_tc_eq, std_bind_assoc, bind_ok]
    · apply obiRes_bind_const; intro n
      apply obiRes_bind_const; intro st
      apply obiRes_bind_const; intro we
      apply obiRes_bind_const; intro we1
      apply obiRes_bind_const; intro we2
      apply obiRes_bind_const; intro c2
      apply obiRes_bind_const; intro a
      apply obiRes_bind_const; intro s3
      apply obiRes_bind_const; intro out1
      apply obiRes_bind_const; intro a1
      apply obiRes_bind_const; intro s4
      apply obiRes_bind_const; intro out2
      apply obiRes_bind_const_eq; intro i2 hi2; have hi2' := q_res_lift_eq_ok hi2; subst hi2'
      apply obiRes_bind_const_eq; intro i3 hi3; have hi3' := q_res_lift_eq_ok hi3; subst hi3'
      apply obiRes_bind_const_eq; intro i4 hi4; have hi4' := q_res_lift_eq_ok hi4; subst hi4'
      apply obiRes_bind_const_eq; intro i5 hi5; have hi5' := q_res_lift_eq_ok hi5; subst hi5'
      apply obiRes_bind_const_eq; intro i6 hi6; have hi6' := q_res_lift_eq_ok hi6; subst hi6'
      apply obiRes_bind_const_eq; intro s5 hs5
      have hi3_range : 33 ≤ (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)).val ∧
          (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s)).val ≤ 39 := by
        have hrr : verifier.candidate.one_tx.ROW_ROUND.val = 34 := by
          unfold verifier.candidate.one_tx.ROW_ROUND; decide
        have hc : (UScalar.cast .U8 s).val = s.val := u8_cast_usize_lt_val s (by omega)
        rw [u8_wrapping_add_val verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 s) (by omega), hrr, hc]
        omega
      have hs5_len : (s5.val.map Asm.sourceByte).length = 64 := by
        rw [List.length_map, vec_index_range_len out2 s5 _ _ hs5]
        have hm := usize_wrapping_mul_64_val platform s (by omega)
        have ha : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 64#usize s) 64#usize).val =
            (Std.Usize.wrapping_mul 64#usize s).val + 64 :=
          pv_usize_wrapping_add_val platform _ 64#usize (by simp [hm]; omega)
        omega
      refine obiRes_bind_sub
        (obiRes_mono_P (transcript_scalar_k_obi t _ s5) (fun q hq => by
          rcases hq with rfl | hsq | hadv
          · exact Or.inl ⟨toState t, _, s5.val.map Asm.sourceByte, hi3_range, hs5_len, rfl⟩
          · exact Or.inr (Or.inl hsq)
          · exact Or.inr (Or.inr hadv)))
        (by omega) fun p => ?_
      rcases p with ⟨r_chal, t1⟩; dsimp only [liftTrPair]
      apply obiRes_bind_const; intro f1
      apply obiRes_bind_const; intro u1
      exact obiRes_mono_B (ih s' f1 t1 u1 _ (by omega)) (by omega)

theorem final_sumcheck_rounds_obi (platform : I1.PlatformWord64)
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31) :
    OracleBoundedInRes (idLift (alloc.vec.Vec U8))
      (fun H => verifier.candidate.one_tx.final_sumcheck_rounds Asm.oracleDigest
        p claim rhs2 f relation query H) 21
      isFinalSumcheckQuery := by
  unfold verifier.candidate.one_tx.final_sumcheck_rounds
  refine obiRes_bind_sub (transcript_resume_obi p.state isFinalSumcheckQuery) (by decide) fun t => ?_
  apply obiRes_bind_const; intro cb
  apply obiRes_bind_const_eq; intro s hs; have hs' := q_res_lift_eq_ok hs; subst hs'
  have hrc : 33 ≤ verifier.candidate.one_tx.ROW_CLAIMS.val ∧
      verifier.candidate.one_tx.ROW_CLAIMS.val ≤ 39 := by
    unfold verifier.candidate.one_tx.ROW_CLAIMS; decide
  have hslen : ((Array.to_slice cb).val.map Asm.sourceByte).length = 64 := by
    simp [array_to_slice_val, cb.property]
  refine obiRes_bind_sub
    (obiRes_mono_P (transcript_scalar_k_obi t verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice cb))
      (fun q hq => by
        rcases hq with rfl | hsq | hadv
        · exact Or.inl ⟨toState t, verifier.candidate.one_tx.ROW_CLAIMS.val,
            (Array.to_slice cb).val.map Asm.sourceByte, hrc, hslen, rfl⟩
        · exact Or.inr (Or.inl hsq)
        · exact Or.inr (Or.inr hadv)))
    (by decide) fun pr => ?_
  rcases pr with ⟨lambda, t1⟩; dsimp only [liftTrPair]
  try dsimp +zeta +zetaHave only
  apply obiRes_bind_const; intro u1
  apply obiRes_bind_const; intro i
  exact obiRes_mono_B
    (final_sumcheck_rounds_loop1_obi platform i 6 0#usize f t1 u1 (alloc.vec.Vec.new U8) (by simp))
    (by decide)

/-- Statement 1 (tight `PackQueryClass`, zero N / L / O):
emitted `one_tx::pack` makes `≤ 136` queries, ALL inside `PackQueryClass pub proof`. -/
theorem one_tx_pack_oracleBoundedIn_packClass
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBoundedIn (fun H => verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H) 136
      (PackQueryClass pub proof) := by
  rw [← obiRes_iff_obi]
  unfold verifier.candidate.one_tx.pack
  refine obiRes_bind_id_sub (final_sumcheck_vectors_obi platformWord_holds pub proof) (by decide) fun r => ?_
  apply obiRes_bind_const; intro cf
  cases cf with
  | Break residual => exact obiRes_mono_B (obiRes_const _ _) (Nat.zero_le _)
  | Continue val =>
    rcases val with ⟨p, claim, rhs2, f, relation, query⟩
    refine obiRes_bind_id_sub
      (obiRes_mono_P
        (final_sumcheck_rounds_obi platformWord_holds p claim rhs2 f
          (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query))
        (fun _ h => isFinalSumcheckQuery_to_packClass h))
      (by decide) fun cert => ?_
    exact obiRes_const _ _

/-- **Statement 1 (`one_tx.pack`)**: unconditional `OracleBoundedIn` at `136` with `PostQueryClass`. -/
theorem one_tx_pack_oracleBoundedIn_uncond
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBoundedIn (fun H => verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H) 136
      (PostQueryClass pub proof) :=
  obi_mono_P (one_tx_pack_oracleBoundedIn_packClass pub proof)
    (fun _ h => packQueryClass_to_postQueryClass h)

/-- **Statement 1 (Class-O count = 0)**: `one_tx.pack` makes `0` Class-O queries. -/
theorem one_tx_pack_oracleBoundedInCount_O_zero
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBoundedInCount (fun H => verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H) 136
      (PostQueryClass pub proof) (isClassO pub proof) 0 :=
  obi_to_obic_zero (one_tx_pack_oracleBoundedIn_uncond pub proof)
    (isClassO_disjoint_postQueryClass pub proof)

end PTOP.R2L.Fix32Core
end
