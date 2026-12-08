import R2LMaterialCursorModel
import R2LMaterialMaskRejectionLoop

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

/-- Program associativity is proved over an arbitrary tree, not a stream size. -/
theorem cursor_program_assoc {A B C : Type} (p : Program Bytes State A)
    (f : A → Program Bytes State B) (g : B → Program Bytes State C) :
    AspisV8R19.OracleProgramOps.bind (AspisV8R19.OracleProgramOps.bind p f) g =
      AspisV8R19.OracleProgramOps.bind p
        (fun value => AspisV8R19.OracleProgramOps.bind (f value) g) := by
  induction p with
  | done value => rfl
  | ask address next ih =>
    simp only [AspisV8R19.OracleProgramOps.bind]
    congr 1
    funext value
    exact ih value

theorem cursor_bind_ite {A B : Type} (condition : Prop) [Decidable condition]
    (p q : Program Bytes State A) (next : A → Program Bytes State B) :
    AspisV8R19.OracleProgramOps.bind (if condition then p else q) next =
      if condition then AspisV8R19.OracleProgramOps.bind p next
      else AspisV8R19.OracleProgramOps.bind q next := by
  split <;> rfl

/-- Exact Rust error on exhaustion; success preserves the same scalar value. -/
def ScalarResultAt (r : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError)
    (value : Option Nat) : Prop :=
  match value with
  | none => r = .Err .MaskSampleExhausted
  | some n => ∃ word, r = .Ok word ∧ word.val=n

def maskCursorReject {A : Type} : Nat → SeedExpander Hash →
    (core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × SeedExpander Hash →
      Program Bytes State (Result A)) → Program Bytes State (Result A)
  | 0,self,next => next (.Err .MaskSampleExhausted,self)
  | n+1,self,next => maskCursorWord self fun pair =>
      let candidate := pair.1 &&& 2147483647#u32
      if candidate < aspis_core.field.P then next (.Ok candidate,pair.2)
      else maskCursorReject n pair.2 next

/-- Every rejected candidate is retained. This is an equality of Programs,
including duplicate asks and the exhausted prefix, not just successful values. -/
theorem mask_reject_model {A : Type} (platform : I1.PlatformWord64)
    (hash : Hash) (seed : State) (n : Nat) :
    ∀ (self : SeedExpander Hash) (s : Cursor), MaskCursorAt hash seed self s →
    ∀ (nativeNext : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × SeedExpander Hash →
      Program Bytes State (Result A))
      (modelNext : Option Nat → Cursor → Program Bytes State (Result A)),
    (∀ r st value t, MaskCursorAt hash seed st t → ScalarResultAt r value →
      nativeNext (r,st) = modelNext value t) →
    maskCursorReject n self nativeNext =
      AspisV8R19.OracleProgramOps.bind (PVSim.Causal.sampleCode false seed n s)
        (fun sample => modelNext sample.value sample.cursor) := by
  induction n with
  | zero =>
    intro self s atCursor nativeNext modelNext suffix
    simp only [maskCursorReject,PVSim.Causal.sampleCode,AspisV8R19.OracleProgramOps.bind]
    exact suffix _ _ _ _ atCursor rfl
  | succ n ih =>
    intro self s atCursor nativeNext modelNext suffix
    simp only [maskCursorReject,PVSim.Causal.sampleCode,cursor_bind_ite,cursor_program_assoc,
      AspisV8R19.OracleProgramOps.bind]
    refine mask_word_model platform hash seed self s atCursor _
      (fun value t => if value < modulus then modelNext (some value) t else
        AspisV8R19.OracleProgramOps.bind (PVSim.Causal.sampleCode false seed n t)
          (fun sample => modelNext sample.value sample.cursor)) ?_
    intro word st t atSt
    dsimp only
    have acceptance : (word &&& 2147483647#u32 < aspis_core.field.P) ↔
        (word &&& 2147483647#u32).val < modulus := by
      simp only [UScalar.lt_equiv,aspis_core.field.P,modulus]
      rfl
    by_cases accepts : (word &&& 2147483647#u32).val < modulus
    · rw [if_pos (acceptance.mpr accepts),if_pos accepts]
      exact suffix _ _ _ _ atSt ⟨_,rfl,rfl⟩
    · rw [if_neg (fun h => accepts (acceptance.mp h)),if_neg accepts]
      exact ih st t atSt nativeNext modelNext suffix

def sourceCursorReject {A : Type} : Nat → Profile21SourceExpander Hash →
    (core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × Profile21SourceExpander Hash →
      Program Bytes State (Result A)) → Program Bytes State (Result A)
  | 0,self,next => next (.Err .MaskSampleExhausted,self)
  | n+1,self,next => sourceCursorWord self fun pair =>
      let candidate := pair.1 &&& 2147483647#u32
      if candidate < aspis_core.field.P then next (.Ok candidate,pair.2)
      else sourceCursorReject n pair.2 next

/-- Every rejected candidate is retained. This is an equality of Programs,
including duplicate asks and the exhausted prefix, not just successful values. -/
theorem source_reject_model {A : Type} (platform : I1.PlatformWord64)
    (hash : Hash) (seed : State) (n : Nat) :
    ∀ (self : Profile21SourceExpander Hash) (s : Cursor), SourceCursorAt hash seed self s →
    ∀ (nativeNext : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × Profile21SourceExpander Hash →
      Program Bytes State (Result A))
      (modelNext : Option Nat → Cursor → Program Bytes State (Result A)),
    (∀ r st value t, SourceCursorAt hash seed st t → ScalarResultAt r value →
      nativeNext (r,st) = modelNext value t) →
    sourceCursorReject n self nativeNext =
      AspisV8R19.OracleProgramOps.bind (PVSim.Causal.sampleCode true seed n s)
        (fun sample => modelNext sample.value sample.cursor) := by
  induction n with
  | zero =>
    intro self s atCursor nativeNext modelNext suffix
    simp only [sourceCursorReject,PVSim.Causal.sampleCode,AspisV8R19.OracleProgramOps.bind]
    exact suffix _ _ _ _ atCursor rfl
  | succ n ih =>
    intro self s atCursor nativeNext modelNext suffix
    simp only [sourceCursorReject,PVSim.Causal.sampleCode,cursor_bind_ite,cursor_program_assoc,
      AspisV8R19.OracleProgramOps.bind]
    refine source_word_model platform hash seed self s atCursor _
      (fun value t => if value < modulus then modelNext (some value) t else
        AspisV8R19.OracleProgramOps.bind (PVSim.Causal.sampleCode true seed n t)
          (fun sample => modelNext sample.value sample.cursor)) ?_
    intro word st t atSt
    dsimp only
    have acceptance : (word &&& 2147483647#u32 < aspis_core.field.P) ↔
        (word &&& 2147483647#u32).val < modulus := by
      simp only [UScalar.lt_equiv,aspis_core.field.P,modulus]
      rfl
    by_cases accepts : (word &&& 2147483647#u32).val < modulus
    · rw [if_pos (acceptance.mpr accepts),if_pos accepts]
      exact suffix _ _ _ _ atSt ⟨_,rfl,rfl⟩
    · rw [if_neg (fun h => accepts (acceptance.mp h)),if_neg accepts]
      exact ih st t atSt nativeNext modelNext suffix

#print axioms cursor_program_assoc
#print axioms cursor_bind_ite
#print axioms mask_reject_model
#print axioms source_reject_model
end PTOP.R2L.Material
end
