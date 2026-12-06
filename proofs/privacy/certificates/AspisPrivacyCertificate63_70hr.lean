import AspisPrivacyCertificate63_70ho

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] attempt33 sourceHash35

/-- Preserve the literal supplied attempt prefix when extracting the entire
post-prelude chain. This strengthens the earlier existential segment attachment:
the prefix is exactly before ++ the actual prelude, so its length can be joined
to the synchronized native material construction. -/
theorem native_attempt_postprelude_segment70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Nat) (target : Store)
    (before after : List ((Occurrence33 × Bytes) × State))
    (segment_added : nativeHistory68 s0 store x u = before ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (attempt33 (withCoins50 s0 (jointCoins62 u)) k target)).1 ++ after) :
    nativeHistory68 s0 store x u =
      (before ++ (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (labelledPrelude36s (withCoins50 s0 (jointCoins62 u)) k target)).1) ++
      markReads36s k .prefixTranscript 0
        (nativeAfterBlock36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k target .prefixTranscript) ++
      markReads36s k .arithmetic 0
        (nativeAfterBlock36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k target .arithmetic) ++
      markReads36s k .opening 0
        (nativeAfterBlock36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k target .opening) ++ after := by
  let H := nativeHash68 s0 store x u
  let s := withCoins50 s0 (jointCoins62 u)
  let b := backbone21 s
  let d := attemptData7 b.data k target
  let pad := paddingAt14m H b (padding21 s) d
  let r := eval H (preludeProgram14m d s.publicInput)
  let pre := (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1
  let pref := markReads36s k .prefixTranscript 0
    (afterPrefixResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r).1
  let arith := markReads36s k .arithmetic 0
    (afterArithmeticResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 r).1
  let opening := markReads36s k .opening 0
    (afterOpeningResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r).1
  rw [labelled_attempt_reads36s,labelled_after_native_program36s,labelled_after_reads36s] at segment_added
  change nativeHistory68 s0 store x u = before ++ (pre ++ (pref ++ arith ++ opening)) ++ after at segment_added
  simpa only [native_after_block_reads36s,afterBlockReads36s,List.append_assoc] using segment_added

#print axioms native_attempt_postprelude_segment70
end PTOP.AspisPrivacyCertificate62
