import R2LMaterialCursorStream

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps PVSim.Prelude
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Explicit sequencing of the ACTUAL emitted scalar sampler. This helper is
not a replacement for the material chart; that attachment remains separate. -/
def scalarStream {S : Type}
    (sample : S → Result (core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × S)) :
    Nat → S → Result (core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError × S)
  | 0,self => ok (.Ok [],self)
  | n+1,self => do
      let (r,st) ← sample self
      match r with
      | .Err error => ok (.Err error,st)
      | .Ok head => do
        let tail ← scalarStream sample n st
        match tail.1 with
        | .Err error => ok (.Err error,tail.2)
        | .Ok words => ok (.Ok (head::words),tail.2)

theorem mask_reject_hash {H : Type} (dg : aspis_core.digest.Digest32 H) (n : Nat) :
    ∀ (self : SeedExpander H) (out : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × SeedExpander H),
    rejectMaskM31 dg n self = ok out → out.2.hash=self.hash := by
  induction n with
  | zero =>
    intro self out returned
    cases Result.ok_injective returned
    rfl
  | succ n ih =>
    intro self out returned
    simp only [rejectMaskM31] at returned
    obtain ⟨⟨word,st⟩,hpair,returned⟩ := I1.bind_returns _ _ _ returned
    have hashEq := mask_next_hash dg self (word,st) hpair
    simp only [uncurry_apply_pair] at returned
    split at returned
    · cases Result.ok_injective returned
      exact hashEq
    · exact (ih st out returned).trans hashEq

theorem mask_m31_hash {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) (out : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × SeedExpander H)
    (returned : SeedExpander.m31 dg self = ok out) : out.2.hash=self.hash := by
  rw [mask_m31] at returned
  exact mask_reject_hash dg 16 self out returned

/-- Full all-outcome operational attachment of the finite native scalar stream. -/
theorem mask_stream_native_program {A : Type} (oracle : Hash) (n : Nat) :
    ∀ (self : SeedExpander Hash), self.hash=oracle →
    ∀ next : core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError × SeedExpander Hash →
      Program Bytes State (Result A),
    Aeneas.Std.bind (scalarStream (SeedExpander.m31 oracleDigest) n self)
      (fun pair => (eval oracle (next pair)).2) =
      (eval oracle (maskCursorStream n self next)).2 := by
  induction n with
  | zero => intros; simp only [scalarStream,maskCursorStream,bind_ok]
  | succ n ih =>
    intro self sameOracle next
    simp only [scalarStream,maskCursorStream,bind_tc_eq,Std.bind_assoc]
    rw [← mask_m31_native_program oracle self sameOracle]
    apply cursor_bind_returned
    rintro ⟨r,st⟩ returned
    have hashEq : st.hash=oracle := (mask_m31_hash oracleDigest self _ returned).trans sameOracle
    cases r with
    | Err error => simp only [uncurry_apply_pair,bind_ok]
    | Ok head =>
      simp only [uncurry_apply_pair,bind_tc_eq,Std.bind_assoc]
      have tailEq := ih st hashEq (fun tail => match tail.1 with
        | .Err error => next (.Err error,tail.2)
        | .Ok words => next (.Ok (head::words),tail.2))
      refine Eq.trans ?_ tailEq
      apply congrArg (Aeneas.Std.bind (scalarStream (SeedExpander.m31 oracleDigest) n st))
      funext pair
      rcases pair with ⟨result,last⟩
      cases result <;> simp only [uncurry_apply_pair,bind_ok]

/-- Native scalar execution and the model stream's whole query Program, under
an explicit carrier match. The continuation interface is discharged by consumers. -/
theorem mask_stream_to_model {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash) (seed : State) (n : Nat) (self : SeedExpander Hash) (s : Cursor)
    (atCursor : MaskCursorAt oracle seed self s)
    (nativeNext : core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError × SeedExpander Hash →
      Program Bytes State (Result A))
    (modelNext : Option (List Nat) → Cursor → Program Bytes State (Result A))
    (suffix : ∀ r st value t, MaskCursorAt oracle seed st t → ScalarListAt r value →
      nativeNext (r,st) = modelNext value t) :
    Aeneas.Std.bind (scalarStream (SeedExpander.m31 oracleDigest) n self)
      (fun pair => (eval oracle (nativeNext pair)).2) =
      (eval oracle (AspisV8R19.OracleProgramOps.bind
        (PVSim.Causal.streamCode false seed n s)
        (fun stream => modelNext stream.value stream.cursor))).2 := by
  rw [mask_stream_native_program oracle n self atCursor.1]
  rw [mask_stream_model platform oracle seed n self s atCursor nativeNext modelNext suffix]

theorem source_reject_hash {H : Type} (dg : aspis_core.digest.Digest32 H) (n : Nat) :
    ∀ (self : Profile21SourceExpander H) (out : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × Profile21SourceExpander H),
    rejectM31 dg n self = ok out → out.2.hash=self.hash := by
  induction n with
  | zero =>
    intro self out returned
    cases Result.ok_injective returned
    rfl
  | succ n ih =>
    intro self out returned
    simp only [rejectM31] at returned
    obtain ⟨⟨word,st⟩,hpair,returned⟩ := I1.bind_returns _ _ _ returned
    have hashEq := source_next_hash dg self (word,st) hpair
    simp only [uncurry_apply_pair] at returned
    split at returned
    · cases Result.ok_injective returned
      exact hashEq
    · exact (ih st out returned).trans hashEq

theorem source_m31_hash {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : Profile21SourceExpander H) (out : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × Profile21SourceExpander H)
    (returned : Profile21SourceExpander.m31 dg self = ok out) : out.2.hash=self.hash := by
  rw [m31] at returned
  exact source_reject_hash dg 16 self out returned

/-- Full all-outcome operational attachment of the finite native scalar stream. -/
theorem source_stream_native_program {A : Type} (oracle : Hash) (n : Nat) :
    ∀ (self : Profile21SourceExpander Hash), self.hash=oracle →
    ∀ next : core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError × Profile21SourceExpander Hash →
      Program Bytes State (Result A),
    Aeneas.Std.bind (scalarStream (Profile21SourceExpander.m31 oracleDigest) n self)
      (fun pair => (eval oracle (next pair)).2) =
      (eval oracle (sourceCursorStream n self next)).2 := by
  induction n with
  | zero => intros; simp only [scalarStream,sourceCursorStream,bind_ok]
  | succ n ih =>
    intro self sameOracle next
    simp only [scalarStream,sourceCursorStream,bind_tc_eq,Std.bind_assoc]
    rw [← source_m31_native_program oracle self sameOracle]
    apply cursor_bind_returned
    rintro ⟨r,st⟩ returned
    have hashEq : st.hash=oracle := (source_m31_hash oracleDigest self _ returned).trans sameOracle
    cases r with
    | Err error => simp only [uncurry_apply_pair,bind_ok]
    | Ok head =>
      simp only [uncurry_apply_pair,bind_tc_eq,Std.bind_assoc]
      have tailEq := ih st hashEq (fun tail => match tail.1 with
        | .Err error => next (.Err error,tail.2)
        | .Ok words => next (.Ok (head::words),tail.2))
      refine Eq.trans ?_ tailEq
      apply congrArg (Aeneas.Std.bind (scalarStream (Profile21SourceExpander.m31 oracleDigest) n st))
      funext pair
      rcases pair with ⟨result,last⟩
      cases result <;> simp only [uncurry_apply_pair,bind_ok]

/-- Native scalar execution and the model stream's whole query Program, under
an explicit carrier match. The continuation interface is discharged by consumers. -/
theorem source_stream_to_model {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash) (seed : State) (n : Nat) (self : Profile21SourceExpander Hash) (s : Cursor)
    (atCursor : SourceCursorAt oracle seed self s)
    (nativeNext : core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError × Profile21SourceExpander Hash →
      Program Bytes State (Result A))
    (modelNext : Option (List Nat) → Cursor → Program Bytes State (Result A))
    (suffix : ∀ r st value t, SourceCursorAt oracle seed st t → ScalarListAt r value →
      nativeNext (r,st) = modelNext value t) :
    Aeneas.Std.bind (scalarStream (Profile21SourceExpander.m31 oracleDigest) n self)
      (fun pair => (eval oracle (nativeNext pair)).2) =
      (eval oracle (AspisV8R19.OracleProgramOps.bind
        (PVSim.Causal.streamCode true seed n s)
        (fun stream => modelNext stream.value stream.cursor))).2 := by
  rw [source_stream_native_program oracle n self atCursor.1]
  rw [source_stream_model platform oracle seed n self s atCursor nativeNext modelNext suffix]

#print axioms mask_reject_hash
#print axioms mask_m31_hash
#print axioms mask_stream_native_program
#print axioms mask_stream_to_model
#print axioms source_reject_hash
#print axioms source_m31_hash
#print axioms source_stream_native_program
#print axioms source_stream_to_model
end PTOP.R2L.Material
end
