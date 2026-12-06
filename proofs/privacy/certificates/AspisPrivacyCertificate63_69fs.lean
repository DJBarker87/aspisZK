import AspisPrivacyCertificate63_69fg
import AspisPrivacyCertificate63_69fh
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The last two ACTUAL native suffix counts factor through the actual
arithmetic cut and opening outcome. No validity or branch premise. -/
theorem native_late_counts69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store) :
    let b := backbone21 s
    let d := attemptData7 b.data k st
    let r := eval H (preludeProgram14m d s.publicInput)
    let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
    (afterCounts69 H s k st).2 =
      (arithmeticCount69 (afterArithmeticResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 r).2.cut,
       openingCount69 (afterOpeningResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r).2.opening) := by
  dsimp only
  apply Prod.ext
  · exact after_arithmetic_count69 _ _ _ _ _ _ _ _ _
  · exact after_opening_count69 _ _ _ _ _ _ _ _ _

#print axioms native_late_counts69
end PTOP.AspisPrivacyCertificate62
