import AspisPrivacyCertificate63_70hl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] attempt33 sourceHash35

/-- The whole post-prelude chain is ONE consecutive native segment. Its
three marked blocks share one prefix, rather than three independently assumed
offsets. Original reachability and precheck facts are explicit local inputs. -/
theorem native_chain_after_segment70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Nat) (target : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k target) :
    ∃ before after, nativeHistory68 s0 store x u = before ++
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
  obtain ⟨before,after,segment⟩ := native_reached_attempt_segment69 s0 store x u k target precheck_added reached_added
  rw [labelled_attempt_reads36s,labelled_after_native_program36s,labelled_after_reads36s] at segment
  change nativeHistory68 s0 store x u = before ++ (pre ++ (pref ++ arith ++ opening)) ++ after at segment
  refine ⟨before ++ pre,after,?_⟩
  simpa only [native_after_block_reads36s,afterBlockReads36s,List.append_assoc] using segment

#print axioms native_chain_after_segment70
end PTOP.AspisPrivacyCertificate62
