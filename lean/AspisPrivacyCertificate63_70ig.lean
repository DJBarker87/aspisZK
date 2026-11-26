import AspisPrivacyCertificate63_70ia
import AspisPrivacyCertificate63_70id
import AspisPrivacyCertificate63_70hy

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] attempt33

/-- Whole physical attempt count, including all rejected sampler prefixes.
All three later blocks are the original native blocks, not a replay surrogate. -/
theorem native_attempt_length_layout70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) :
    (eval (nativeLabelHash36s H) (attempt33 s k target)).1.length =
      (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1.length +
      ((nativeAfterBlock36s H s k target .prefixTranscript).length +
       (nativeAfterBlock36s H s k target .arithmetic).length +
       (nativeAfterBlock36s H s k target .opening).length) := by
  rw [labelled_attempt_reads36s,labelled_after_native_program36s,labelled_after_reads36s]
  simp only [List.length_append,mark_reads_length36s,native_after_block_reads36s,afterBlockReads36s]

/-- Symbolic post-prelude count prescribed by each of the nine ORIGINAL
refusal tags. The assertion connecting this function to every real refusal
is the remaining control-flow obligation; the definition is not a row. -/
def refusalTailLength70 : Refusal21 → Nat
  | .maskExhausted | .dExhausted => 0
  | .helperPole => PModel.offset 18 19 + 7
  | .extraMask9 => 2*PModel.offset 18 19 + 76
  | .equalCirclePoints => 2*PModel.offset 18 19 + 82
  | .queryExhausted => 3*PModel.offset 18 19 + 2*2^18 + 112
  | .traceGuard | .guard4 | .publicCheck => 3*PModel.offset 18 19 + 2*2^18 + 115

/-- Exact all-refusal source claim needed before threading paired retry lengths.
This is a definition of the OPEN claim, not an assumed construction supplier. -/
def RejectedAttemptTailLength70 {C D : Type} (s : CallInputs21 C D) : Prop :=
  ∀ (H : Hash) (k : Nat) (target : Store) (why : Refusal21),
    (eval H (attemptCode21 s k target)).2.outcome = .refused why →
    (nativeAfterBlock36s H s k target .prefixTranscript).length +
      (nativeAfterBlock36s H s k target .arithmetic).length +
      (nativeAfterBlock36s H s k target .opening).length = refusalTailLength70 why

#print axioms native_attempt_length_layout70
#check RejectedAttemptTailLength70
end PTOP.AspisPrivacyCertificate62
