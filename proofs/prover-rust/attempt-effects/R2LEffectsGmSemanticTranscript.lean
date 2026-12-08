import R2LEffectsGmTranscriptHash

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- 1. `r1_wire.SemanticTranscript.new` (1 oracle read). -/
def semanticTranscriptNewParts (lenBytes : Array U8 4#usize) (public_bytes : Slice U8)
    (c1_root : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 5#usize [
    r1_wire.DOMAIN,
    Array.to_slice (Array.make 1#usize [0#u8]),
    Array.to_slice lenBytes,
    public_bytes,
    Array.to_slice c1_root
  ])

def semanticTranscriptNewProgram {A : Type} (oracle : Hash)
    (public_bytes : Slice U8) (c1_root : Array U8 32#usize)
    (next : core.result.Result (r1_wire.SemanticTranscript Hash) r1_wire.Error →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  resultProgram (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len public_bytes))
    fun r =>
  resultProgram
    (core.result.Result.map_err
      (r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError
        oracleDigest) r ()) fun r1 =>
  match r1 with
  | .Err e => next (.Err e)
  | .Ok val =>
    .ask (digestAddress (semanticTranscriptNewParts (core.num.U32.to_le_bytes val)
      public_bytes c1_root)) fun answer =>
      next (.Ok { state := sourceState answer, hash := oracle, next_row := 0#u8 })

theorem semantic_transcript_new_source_program {A : Type} (oracle : Hash)
    (public_bytes : Slice U8) (c1_root : Array U8 32#usize)
    (next : core.result.Result (r1_wire.SemanticTranscript Hash) r1_wire.Error →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (r1_wire.SemanticTranscript.new oracleDigest oracle public_bytes c1_root)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (semanticTranscriptNewProgram oracle public_bytes c1_root next)).2 := by
  unfold r1_wire.SemanticTranscript.new semanticTranscriptNewProgram
  apply bind_result_program; intro r
  apply bind_result_program; intro r1
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, oracleDigest,
      semanticTranscriptNewParts, bind_tc_eq, bind_ok, eval]

theorem semantic_transcript_new_hash (oracle : Hash)
    (public_bytes : Slice U8) (c1_root : Array U8 32#usize)
    (t : r1_wire.SemanticTranscript Hash)
    (h : r1_wire.SemanticTranscript.new oracleDigest oracle public_bytes c1_root = ok (.Ok t)) :
    t.hash = oracle := by
  unfold r1_wire.SemanticTranscript.new at h
  obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, _, h⟩ := I1.bind_returns _ _ _ h
  clear * - h
  cases cf with
  | Continue val =>
    simp only [lift, oracleDigest, bind_tc_eq, bind_ok] at h
    cases Result.ok_injective h
    rfl
  | Break residual =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_eq, bind_ok] at h
    cases residual with
    | Ok never => cases never
    | Err e => cases Result.ok_injective h

/-- 2. `r1_wire.SemanticTranscript.sample_block_validated` (3 duplex oracle reads:
absorb, squeeze, advance). -/
def semanticAbsorbParts (state : Array U8 32#usize) (row : U8) (framed : Slice U8) :
    Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [
    Array.to_slice state,
    Array.to_slice (Array.make 2#usize [0#u8, U8.wrapping_add 160#u8 row]),
    framed
  ])

def semanticSampleBlockValidatedProgram {A : Type} (self : r1_wire.SemanticTranscript Hash)
    (row : U8) (framed : Slice U8)
    (next : (core.result.Result (Array U8 32#usize) r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  if row != self.next_row then
    next (.Err (r1_wire.Error.RowOrder self.next_row row), self)
  else
    .ask (digestAddress (semanticAbsorbParts self.state row framed)) fun absorbed =>
      .ask (duplexSqueezeAddr (sourceState absorbed)) fun block =>
        .ask (duplexAdvanceAddr (sourceState absorbed)) fun nextState =>
          next (.Ok (sourceState block),
            { state := sourceState nextState, hash := self.hash,
              next_row := U8.wrapping_add self.next_row 1#u8 })

theorem semantic_sample_block_validated_source_program {A : Type} (oracle : Hash)
    (self : r1_wire.SemanticTranscript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (framed : Slice U8)
    (next : (core.result.Result (Array U8 32#usize) r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (r1_wire.SemanticTranscript.sample_block_validated oracleDigest self row framed)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (semanticSampleBlockValidatedProgram self row framed next)).2 := by
  unfold r1_wire.SemanticTranscript.sample_block_validated semanticSampleBlockValidatedProgram
  by_cases hne : (row != self.next_row) = true
  · simp only [hne, ite_true, bind_ok]
  · have hne_f : (row != self.next_row) = false := Bool.eq_false_iff.mpr hne
    simp only [hne_f, Bool.false_eq_true, ite_false, lift, sameOracle, oracleDigest,
      semanticAbsorbParts, duplex_squeeze_parts_addr, duplex_advance_parts_addr,
      bind_tc_eq, bind_ok, eval]

/-- 3. `r1_wire.SemanticTranscript.sample_block` (parse check + 3 duplex oracle reads). -/
def semanticSampleBlockProgram {A : Type} (self : r1_wire.SemanticTranscript Hash)
    (row : U8) (framed : Slice U8)
    (next : (core.result.Result (Array U8 32#usize) r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  if row != self.next_row then
    next (.Err (r1_wire.Error.RowOrder self.next_row row), self)
  else
    resultProgram (r1_wire.parse_record row framed) fun r =>
    match r with
    | .Err e => next (.Err e, self)
    | .Ok _ => semanticSampleBlockValidatedProgram self row framed next

theorem semantic_sample_block_source_program {A : Type} (oracle : Hash)
    (self : r1_wire.SemanticTranscript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (framed : Slice U8)
    (next : (core.result.Result (Array U8 32#usize) r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (r1_wire.SemanticTranscript.sample_block oracleDigest self row framed)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (semanticSampleBlockProgram self row framed next)).2 := by
  unfold r1_wire.SemanticTranscript.sample_block semanticSampleBlockProgram
  by_cases hne : (row != self.next_row) = true
  · simp only [hne, ite_true, bind_ok]
  · have hne_f : (row != self.next_row) = false := Bool.eq_false_iff.mpr hne
    simp only [hne_f, Bool.false_eq_true, ite_false]
    apply bind_result_program; intro r
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact semantic_sample_block_validated_source_program oracle self sameOracle row framed next

theorem semantic_sample_block_hash (oracle : Hash)
    (self : r1_wire.SemanticTranscript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (framed : Slice U8)
    (r : core.result.Result (Array U8 32#usize) r1_wire.Error)
    (self1 : r1_wire.SemanticTranscript Hash)
    (h : r1_wire.SemanticTranscript.sample_block oracleDigest self row framed = ok (r, self1)) :
    self1.hash = oracle := by
  unfold r1_wire.SemanticTranscript.sample_block at h
  by_cases hne : (row != self.next_row) = true
  · simp only [hne, ite_true] at h
    cases Result.ok_injective h
    exact sameOracle
  · have hne_f : (row != self.next_row) = false := Bool.eq_false_iff.mpr hne
    simp only [hne_f, Bool.false_eq_true, ite_false] at h
    obtain ⟨r0, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf, _, h⟩ := I1.bind_returns _ _ _ h
    clear * - h sameOracle hne_f
    cases cf with
    | Break residual =>
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      cases Result.ok_injective h
      exact sameOracle
    | Continue _ =>
      unfold r1_wire.SemanticTranscript.sample_block_validated at h
      simp only [hne_f, Bool.false_eq_true, ite_false, lift, oracleDigest, bind_tc_eq, bind_ok] at h
      cases Result.ok_injective h
      exact sameOracle

/-- 4. `r1_wire.SemanticTranscript.semantic` (sample_block + `sampler.qm31_sample`). -/
def semanticTranscriptSemanticProgram {A : Type} (self : r1_wire.SemanticTranscript Hash)
    (row : U8) (framed : Slice U8)
    (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  if row > 24#u8 then
    next (.Err r1_wire.Error.InvalidRow, self)
  else
    semanticSampleBlockProgram self row framed fun p =>
    match p.1 with
    | .Err e => next (.Err e, p.2)
    | .Ok val =>
      resultProgram (sampler.qm31_sample val) fun q =>
        next (.Ok q, p.2)

theorem semantic_transcript_semantic_source_program {A : Type} (oracle : Hash)
    (self : r1_wire.SemanticTranscript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (framed : Slice U8)
    (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (r1_wire.SemanticTranscript.semantic oracleDigest self row framed)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (semanticTranscriptSemanticProgram self row framed next)).2 := by
  unfold r1_wire.SemanticTranscript.semantic semanticTranscriptSemanticProgram
  by_cases hgt : row > 24#u8
  · simp only [if_pos hgt, bind_ok]
  · simp only [if_neg hgt]
    rw [Std.bind_assoc, ← semantic_sample_block_source_program oracle self sameOracle row framed]
    apply effect_bind_congr; rintro ⟨r, self1⟩
    refine (Std.bind_assoc _ _ _).trans ?_
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply bind_result_program; intro q
      simp only [bind_ok]

theorem semantic_transcript_semantic_hash (oracle : Hash)
    (self : r1_wire.SemanticTranscript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (framed : Slice U8)
    (r : core.result.Result aspis_core.field.QM31 r1_wire.Error)
    (self1 : r1_wire.SemanticTranscript Hash)
    (h : r1_wire.SemanticTranscript.semantic oracleDigest self row framed = ok (r, self1)) :
    self1.hash = oracle := by
  unfold r1_wire.SemanticTranscript.semantic at h
  by_cases hgt : row > 24#u8
  · simp only [if_pos hgt] at h
    cases Result.ok_injective h
    exact sameOracle
  · simp only [if_neg hgt] at h
    obtain ⟨⟨r0, s1⟩, hs1, h⟩ := I1.bind_returns _ _ _ h
    have hs1_hash := semantic_sample_block_hash oracle self sameOracle row framed r0 s1 hs1
    obtain ⟨cf, _, h⟩ := I1.bind_returns _ _ _ h
    clear * - h hs1_hash
    cases cf with
    | Continue val =>
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      cases Result.ok_injective h
      exact hs1_hash
    | Break residual =>
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      cases Result.ok_injective h
      exact hs1_hash

/-- 5. `host_semantic.semantic_scalar` (record framing + `SemanticTranscript.semantic`). -/
def semanticScalarProgram {A : Type} (bytes : alloc.vec.Vec U8)
    (transcript : r1_wire.SemanticTranscript Hash) (row : U8) (payload : Slice U8)
    (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      alloc.vec.Vec U8 × r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram (r1_wire.record row payload) fun r =>
  match r with
  | .Err e => next (.Err e, bytes, transcript)
  | .Ok val =>
    semanticTranscriptSemanticProgram transcript row (alloc.vec.Vec.deref val) fun p =>
    match p.1 with
    | .Err e => next (.Err e, bytes, p.2)
    | .Ok val1 =>
      resultProgram
        (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes (alloc.vec.Vec.deref val))
        fun bytes1 => next (.Ok val1, bytes1, p.2)

theorem semantic_scalar_source_program {A : Type} (oracle : Hash)
    (bytes : alloc.vec.Vec U8) (transcript : r1_wire.SemanticTranscript Hash)
    (sameOracle : transcript.hash = oracle) (row : U8) (payload : Slice U8)
    (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      alloc.vec.Vec U8 × r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (host_semantic.semantic_scalar oracleDigest bytes transcript row payload)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (semanticScalarProgram bytes transcript row payload next)).2 := by
  unfold host_semantic.semantic_scalar semanticScalarProgram
  apply bind_result_program; intro r
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [Std.bind_assoc, ← semantic_transcript_semantic_source_program oracle transcript sameOracle
      row (alloc.vec.Vec.deref val)]
    apply effect_bind_congr; rintro ⟨r1, transcript1⟩
    refine (Std.bind_assoc _ _ _).trans ?_
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply bind_result_program; intro bytes1
      simp only [bind_ok]

/-- 6. `r1_wire.SemanticTranscript.challenge_reference_circle_point` (rows 25 and 26). -/
def challengeReferenceCirclePointProgram {A : Type} (self : r1_wire.SemanticTranscript Hash)
    (row : U8) (framed : Slice U8)
    (next : (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  if row = 25#u8 then
    semanticSampleBlockProgram self row framed fun p =>
    match p.1 with
    | .Err e => next (.Err e, p.2)
    | .Ok val =>
      resultProgram (sampler.circle_sample val aspis_core.r0_transcript.CircleRow.First) fun scp =>
        next (.Ok scp, p.2)
  else if row = 26#u8 then
    semanticSampleBlockProgram self row framed fun p =>
    match p.1 with
    | .Err e => next (.Err e, p.2)
    | .Ok val =>
      resultProgram (sampler.circle_sample val aspis_core.r0_transcript.CircleRow.Second) fun scp =>
        next (.Ok scp, p.2)
  else
    next (.Err r1_wire.Error.InvalidRow, self)

theorem challenge_reference_circle_point_source_program {A : Type} (oracle : Hash)
    (self : r1_wire.SemanticTranscript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (framed : Slice U8)
    (next : (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (r1_wire.SemanticTranscript.challenge_reference_circle_point oracleDigest self row framed)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (challengeReferenceCirclePointProgram self row framed next)).2 := by
  unfold r1_wire.SemanticTranscript.challenge_reference_circle_point
    challengeReferenceCirclePointProgram
  by_cases h25 : row = 25#u8
  · subst h25
    simp only [ite_true]
    refine (Std.bind_assoc _ _ _).trans ?_
    rw [← semantic_sample_block_source_program oracle self sameOracle 25#u8 framed]
    apply effect_bind_congr; rintro ⟨r, self1⟩
    refine (Std.bind_assoc _ _ _).trans ?_
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply bind_result_program; intro scp
      simp only [bind_ok]
  · by_cases h26 : row = 26#u8
    · subst h26
      simp only [h25, ite_false, ite_true]
      refine (Std.bind_assoc _ _ _).trans ?_
      rw [← semantic_sample_block_source_program oracle self sameOracle 26#u8 framed]
      apply effect_bind_congr; rintro ⟨r, self1⟩
      refine (Std.bind_assoc _ _ _).trans ?_
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        apply bind_result_program; intro scp
        simp only [bind_ok]
    · simp only [h25, h26, ite_false]
      split
      · contradiction
      · contradiction
      · simp only [bind_ok]

#print axioms semantic_transcript_new_source_program
#print axioms semantic_transcript_new_hash
#print axioms semantic_sample_block_validated_source_program
#print axioms semantic_sample_block_source_program
#print axioms semantic_sample_block_hash
#print axioms semantic_transcript_semantic_source_program
#print axioms semantic_transcript_semantic_hash
#print axioms semantic_scalar_source_program
#print axioms challenge_reference_circle_point_source_program

end PTOP.R2L.Gm
end
