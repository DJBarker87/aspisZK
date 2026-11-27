import AspisPrivacyCertificate63_70ae

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] attempt33 sourceHash35

/-- Every original post-prelude block is a literal marked segment of the
native history at any reached retry. ADDED facts are precheck, actual
reachability and the block constructor; no predecessor/segment length or
cross-run attachment is assumed. -/
theorem native_after_block_segment70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Nat) (target : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k target)
    (block : Block33) (block_added : block = .prefixTranscript ∨ block = .arithmetic ∨ block = .opening) :
    ∃ before after, nativeHistory68 s0 store x u = before ++ markReads36s k block 0
      (nativeAfterBlock36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k target block) ++ after := by
  let H := nativeHash68 s0 store x u
  let s := withCoins50 s0 (jointCoins62 u)
  let b := backbone21 s
  let d := attemptData7 b.data k target
  let pad := paddingAt14m H b (padding21 s) d
  let r := eval H (preludeProgram14m d s.publicInput)
  let pre := (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1
  let prefixReads_added := markReads36s k .prefixTranscript 0
    (afterPrefixResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r).1
  let arithmetic := markReads36s k .arithmetic 0
    (afterArithmeticResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 r).1
  let opening := markReads36s k .opening 0
    (afterOpeningResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r).1
  obtain ⟨before,after,segment_added⟩ := native_reached_attempt_segment69 s0 store x u k target
    precheck_added reached_added
  rw [labelled_attempt_reads36s,labelled_after_native_program36s,labelled_after_reads36s] at segment_added
  change nativeHistory68 s0 store x u = before ++ (pre ++ (prefixReads_added ++ arithmetic ++ opening)) ++ after at segment_added
  rcases block_added with rfl | rfl | rfl
  · refine ⟨before ++ pre,arithmetic ++ opening ++ after,?_⟩
    simpa only [native_after_block_reads36s,afterBlockReads36s,List.append_assoc] using segment_added
  · refine ⟨before ++ pre ++ prefixReads_added,opening ++ after,?_⟩
    simpa only [native_after_block_reads36s,afterBlockReads36s,List.append_assoc] using segment_added
  · refine ⟨before ++ pre ++ prefixReads_added ++ arithmetic,after,?_⟩
    simpa only [native_after_block_reads36s,afterBlockReads36s,List.append_assoc] using segment_added

#print axioms native_after_block_segment70
end PTOP.AspisPrivacyCertificate62
