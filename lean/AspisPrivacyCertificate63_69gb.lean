import AspisPrivacyCertificate63_69fz
import AspisPrivacyCertificate63_69ga
import AspisPrivacyCertificate63_69fs
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode treeCode preludeCode honestCode3 afterPrefix4 afterPrefix6
/-- The actual native body's result is the original suffix opening result.
This factorization introduces no branch or comparison premise. -/
theorem native_body_result69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store) :
    let b := backbone21 s
    let d := attemptData7 b.data k st
    let r := eval H (preludeProgram14m d s.publicInput)
    let pad := paddingAt14m H b (padding21 s) d
    (body27 H (attemptInput27 H s k st) d).2 =
      (afterOpeningResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r).2 := by
  dsimp only
  let b := backbone21 s
  let d := attemptData7 b.data k st
  let pad := paddingAt14m H b (padding21 s) d
  change (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5)).2 = _
  have factor_added := honestCode6_factor14m H b d pad
  change eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5) =
    eval H (bind (record (preludeProgram14m d s.publicInput)) fun r =>
      afterPrelude614m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r) at factor_added
  rw [factor_added]
  simp only [eval_bind,record_eval,afterPrelude614m,afterOpeningResult36s,
    afterArithmeticResult36s,afterPrefixResult36s]
  rfl

/-- Actual body shape, count attachment and opening restriction. The only
ADDED fact is the original variant check; all controls are supplied internally. -/
theorem native_body_late_control69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (variant_added : s.variant = 2) :
    let d := attemptData7 (backbone21 s).data k st
    let o := (body27 H (attemptInput27 H s k st) d).2
    (afterCounts69 H s k st).2 = (arithmeticCount69 o.priorResult.cut,openingCount69 o.opening) ∧
    ArithmeticShape69 o.priorResult ∧
    (o.priorResult.cut ≠ .success → o.opening = none) ∧
    (∀ op, o.opening = some op → op.cut ≠ .variant) := by
  dsimp only
  let b := backbone21 s
  let d := attemptData7 b.data k st
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := paddingAt14m H b (padding21 s) d
  let p := afterPrefixResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r
  let q := afterArithmeticResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 r
  let t := ((r.1 ++ p.1) ++ q.1,q.2)
  have opening_shape_added := after_opening_shape69 b.arith5 d s.publicInput H s.helper pad b.encodeC2 b.maskSum t
  have bounds_added := after_arithmetic_shape69 s.arith4 d s.publicInput H s.helper pad b.encodeC2 b.maskSum (r.1 ++ p.1,p.2)
  have variant_body_added := afterPrefix_variant_free21 b.arith5 d s.publicInput H s.helper pad b.encodeC2 b.maskSum t (by exact variant_added)
  rw [native_body_result69 H s k st]
  have prior_added : (afterOpeningResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r).2.priorResult = q.2 := opening_shape_added.1
  refine ⟨?_,?_,?_,variant_body_added⟩
  · rw [prior_added]
    exact native_late_counts69 H s k st
  · rw [prior_added]
    exact bounds_added
  · rw [prior_added]
    exact opening_shape_added.2
#print axioms native_body_result69
#print axioms native_body_late_control69
end PTOP.AspisPrivacyCertificate62
