import R2LMaterialCursorNativeReject

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps PVSim.Prelude
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable

theorem cursor_bind_option {A B C : Type} (value : Option A)
    (absent : Program Bytes State B) (present : A → Program Bytes State B)
    (next : B → Program Bytes State C) :
    AspisV8R19.OracleProgramOps.bind (match value with | none => absent | some v => present v) next =
      match value with
      | none => AspisV8R19.OracleProgramOps.bind absent next
      | some v => AspisV8R19.OracleProgramOps.bind (present v) next := by
  cases value <;> rfl

/-- Exact exhaustion and ordered accepted native scalar list. -/
def ScalarListAt (r : core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError)
    (value : Option (List Nat)) : Prop :=
  match value with
  | none => r = .Err .MaskSampleExhausted
  | some ns => ∃ words, r = .Ok words ∧ words.map UScalar.val=ns

/-- Required scalar calls stop on their first error, keeping every earlier read. -/
def maskCursorStream {A : Type} : Nat → SeedExpander Hash →
    (core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError × SeedExpander Hash →
      Program Bytes State (Result A)) → Program Bytes State (Result A)
  | 0,self,next => next (.Ok [],self)
  | n+1,self,next => maskCursorReject 16 self fun pair =>
      match pair.1 with
      | .Err error => next (.Err error,pair.2)
      | .Ok head => maskCursorStream n pair.2 fun tail =>
          match tail.1 with
          | .Err error => next (.Err error,tail.2)
          | .Ok words => next (.Ok (head::words),tail.2)

/-- An arbitrary finite sequence, not a reduction of a concrete material stream.
The complete Programs agree, including failure prefixes and adaptive suffixes. -/
theorem mask_stream_model {A : Type} (platform : I1.PlatformWord64)
    (hash : Hash) (seed : State) (n : Nat) :
    ∀ (self : SeedExpander Hash) (s : Cursor), MaskCursorAt hash seed self s →
    ∀ (nativeNext : core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError × SeedExpander Hash →
      Program Bytes State (Result A))
      (modelNext : Option (List Nat) → Cursor → Program Bytes State (Result A)),
    (∀ r st value t, MaskCursorAt hash seed st t → ScalarListAt r value →
      nativeNext (r,st) = modelNext value t) →
    maskCursorStream n self nativeNext =
      AspisV8R19.OracleProgramOps.bind (PVSim.Causal.streamCode false seed n s)
        (fun stream => modelNext stream.value stream.cursor) := by
  induction n with
  | zero =>
    intro self s atCursor nativeNext modelNext suffix
    simp only [maskCursorStream,PVSim.Causal.streamCode,AspisV8R19.OracleProgramOps.bind]
    exact suffix _ _ _ _ atCursor ⟨[],rfl,rfl⟩
  | succ n ih =>
    intro self s atCursor nativeNext modelNext suffix
    simp only [maskCursorStream,PVSim.Causal.streamCode,cursor_program_assoc,cursor_bind_option,
      AspisV8R19.OracleProgramOps.bind]
    trans AspisV8R19.OracleProgramOps.bind (PVSim.Causal.sampleCode false seed 16 s)
      (fun sample => match sample.value with
      | none => modelNext none sample.cursor
      | some head => AspisV8R19.OracleProgramOps.bind (PVSim.Causal.streamCode false seed n sample.cursor)
          (fun stream => modelNext (stream.value.map (head::·)) stream.cursor))
    · refine mask_reject_model platform hash seed 16 self s atCursor _
        (fun value t => match value with
        | none => modelNext none t
        | some head => AspisV8R19.OracleProgramOps.bind (PVSim.Causal.streamCode false seed n t)
            (fun stream => modelNext (stream.value.map (head::·)) stream.cursor)) ?_
      intro r st value t atSt scalar
      cases value with
      | none =>
        change r = .Err .MaskSampleExhausted at scalar
        subst r
        exact suffix _ _ _ _ atSt rfl
      | some head =>
        obtain ⟨word,rfl,wordVal⟩ := scalar
        dsimp only
        refine ih st t atSt _ (fun value cursor => modelNext (value.map (head::·)) cursor) ?_
        intro tail st' values t' atTail tailAt
        cases values with
        | none =>
          change tail = .Err .MaskSampleExhausted at tailAt
          subst tail
          exact suffix _ _ _ _ atTail rfl
        | some ns =>
          obtain ⟨words,rfl,wordsVal⟩ := tailAt
          apply suffix _ _ _ _ atTail
          exact ⟨word::words,rfl,by simp only [List.map_cons,wordVal,wordsVal]⟩
    · apply congrArg (AspisV8R19.OracleProgramOps.bind (PVSim.Causal.sampleCode false seed 16 s))
      funext sample
      cases hv : sample.value <;>
        simp only [hv,AspisV8R19.OracleProgramOps.bind,cursor_program_assoc]

/-- Required scalar calls stop on their first error, keeping every earlier read. -/
def sourceCursorStream {A : Type} : Nat → Profile21SourceExpander Hash →
    (core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError × Profile21SourceExpander Hash →
      Program Bytes State (Result A)) → Program Bytes State (Result A)
  | 0,self,next => next (.Ok [],self)
  | n+1,self,next => sourceCursorReject 16 self fun pair =>
      match pair.1 with
      | .Err error => next (.Err error,pair.2)
      | .Ok head => sourceCursorStream n pair.2 fun tail =>
          match tail.1 with
          | .Err error => next (.Err error,tail.2)
          | .Ok words => next (.Ok (head::words),tail.2)

/-- An arbitrary finite sequence, not a reduction of a concrete material stream.
The complete Programs agree, including failure prefixes and adaptive suffixes. -/
theorem source_stream_model {A : Type} (platform : I1.PlatformWord64)
    (hash : Hash) (seed : State) (n : Nat) :
    ∀ (self : Profile21SourceExpander Hash) (s : Cursor), SourceCursorAt hash seed self s →
    ∀ (nativeNext : core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError × Profile21SourceExpander Hash →
      Program Bytes State (Result A))
      (modelNext : Option (List Nat) → Cursor → Program Bytes State (Result A)),
    (∀ r st value t, SourceCursorAt hash seed st t → ScalarListAt r value →
      nativeNext (r,st) = modelNext value t) →
    sourceCursorStream n self nativeNext =
      AspisV8R19.OracleProgramOps.bind (PVSim.Causal.streamCode true seed n s)
        (fun stream => modelNext stream.value stream.cursor) := by
  induction n with
  | zero =>
    intro self s atCursor nativeNext modelNext suffix
    simp only [sourceCursorStream,PVSim.Causal.streamCode,AspisV8R19.OracleProgramOps.bind]
    exact suffix _ _ _ _ atCursor ⟨[],rfl,rfl⟩
  | succ n ih =>
    intro self s atCursor nativeNext modelNext suffix
    simp only [sourceCursorStream,PVSim.Causal.streamCode,cursor_program_assoc,cursor_bind_option,
      AspisV8R19.OracleProgramOps.bind]
    trans AspisV8R19.OracleProgramOps.bind (PVSim.Causal.sampleCode true seed 16 s)
      (fun sample => match sample.value with
      | none => modelNext none sample.cursor
      | some head => AspisV8R19.OracleProgramOps.bind (PVSim.Causal.streamCode true seed n sample.cursor)
          (fun stream => modelNext (stream.value.map (head::·)) stream.cursor))
    · refine source_reject_model platform hash seed 16 self s atCursor _
        (fun value t => match value with
        | none => modelNext none t
        | some head => AspisV8R19.OracleProgramOps.bind (PVSim.Causal.streamCode true seed n t)
            (fun stream => modelNext (stream.value.map (head::·)) stream.cursor)) ?_
      intro r st value t atSt scalar
      cases value with
      | none =>
        change r = .Err .MaskSampleExhausted at scalar
        subst r
        exact suffix _ _ _ _ atSt rfl
      | some head =>
        obtain ⟨word,rfl,wordVal⟩ := scalar
        dsimp only
        refine ih st t atSt _ (fun value cursor => modelNext (value.map (head::·)) cursor) ?_
        intro tail st' values t' atTail tailAt
        cases values with
        | none =>
          change tail = .Err .MaskSampleExhausted at tailAt
          subst tail
          exact suffix _ _ _ _ atTail rfl
        | some ns =>
          obtain ⟨words,rfl,wordsVal⟩ := tailAt
          apply suffix _ _ _ _ atTail
          exact ⟨word::words,rfl,by simp only [List.map_cons,wordVal,wordsVal]⟩
    · apply congrArg (AspisV8R19.OracleProgramOps.bind (PVSim.Causal.sampleCode true seed 16 s))
      funext sample
      cases hv : sample.value <;>
        simp only [hv,AspisV8R19.OracleProgramOps.bind,cursor_program_assoc]

#print axioms cursor_bind_option
#print axioms mask_stream_model
#print axioms source_stream_model
end PTOP.R2L.Material
end
