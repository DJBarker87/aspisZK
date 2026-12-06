import AspisPrivacyCertificate63_70ja
import AspisPrivacyCertificate63_70iu

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeArithmetic27P PTOP.ComposeFactor38P PTOP.ComposeArithmetic17P PTOP.ComposeArithmetic25P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.deprecated false
attribute [local irreducible] guarded33 sim62 stream

/-- Both native publishing attempts have the SAME complete callback input.
The actual rejection streams and retry offsets are supplied internally;
explicit local stage/reach attachments retain their original source binding.
No seed, salt, root, whole-tape, or transcript-state equality is assumed. -/
theorem native_publishing_callback_inputs70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u)
    (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (k : Fin 8) (pubU pubV : Publication)
    (publishedU_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU)
    (publishedV_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (targetU targetV : Store)
    (reachedU_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val targetU)
    (reachedV_added : Reached35 (nativeHash68 s0 store x v)
      (withCoins50 s0 (jointCoins62 v)) 8 0 store k.val targetV)
    (stageU_added : Stage27 (nativeHash68 s0 store x u)
      (PTOP.ComposeArithmetic27P.attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k.val targetU)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val targetU) pubU)
    (stageV_added : Stage27 (nativeHash68 s0 store x v)
      (PTOP.ComposeArithmetic27P.attemptInput27 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) k.val targetV)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data k.val targetV) pubV) :
    restrictReady21 stageU_added.ready = restrictReady21 stageV_added.ready := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  let dU := attemptData7 (backbone21 sU).data k.val targetU
  let dV := attemptData7 (backbone21 sV).data k.val targetV
  have precheck := (native_published_stage63 sU store HU k.val pubU publishedU_added).1
  obtain ⟨sourceU⟩ := prelude_source35 HU dU s0.publicInput stageU_added.ready stageU_added.accepted
  obtain ⟨sourceV⟩ := prelude_source35 HV dV s0.publicInput stageV_added.ready stageV_added.accepted
  let ctxU := PTOP.ComposeObligations26P.preludeContext26 HU ⟨s0.publicInput,dU.variant⟩ sourceU.sec
  let ctxV := PTOP.ComposeObligations26P.preludeContext26 HV ⟨s0.publicInput,dV.variant⟩ sourceV.sec
  obtain ⟨beforeU,afterU,beforeV,afterV,segmentU,segmentV,offset⟩ :=
    native_publishing_material_segments70 s0 store publish0 x u v guard_added c2width_added
      goodU_added goodV_added class_added k pubU pubV publishedU_added publishedV_added overlap_added
      targetU targetV reachedU_added reachedV_added stageU_added stageV_added sourceU sourceV
  have pair := native_material_segment_results70 s0 store publish0 x u v guard_added precheck
    c2width_added goodU_added goodV_added k.val k.val dU.encoder dV.encoder dU.witness dV.witness ctxU ctxV
    sourceU.sec sourceV.sec 21375 4096 beforeU afterU beforeV afterV segmentU segmentV offset overlap_added
  have mask := pair.1
  have acceptedU := material_accepted25 HU (eraseEncoder dU.encoder) dU.witness ctxU sourceU.sec sourceU.nextStore sourceU.raw sourceU.accepted
  have successful : (stream HU false (HU (maskFrame ctxU sourceU.sec.root).address) 21375 initial).value ≠ none := by
    have success := acceptedU.1
    simp only [maskSeedOf17,answer] at success
    rw [success]
    exact Option.some_ne_none _
  have source := pair.2 successful
  have enc : dU.encoder = dV.encoder := by simp only [dU,dV,attemptData7,backbone21,sU,sV,withCoins50,dif_pos k.isLt]
  have witness : dU.witness = dV.witness := by simp only [dU,dV,attemptData7,backbone21,sU,sV,withCoins50,dif_pos k.isLt]
  have rawPair : restrictReady21 sourceU.raw = restrictReady21 sourceV.raw := by
    apply material_callback_input_pair70 HU HV (eraseEncoder dU.encoder) dU.witness ctxU ctxV
      sourceU.sec sourceV.sec sourceU.nextStore sourceV.nextStore sourceU.raw sourceV.raw sourceU.accepted
      (by rw [enc,witness]; exact sourceV.accepted)
    · simpa only [maskSeedOf17,answer] using mask
    · simpa only [dSeedOf17,answer] using source
  rw [← sourceU.retained,← sourceV.retained,
    PTOP.ComposeObligations26P.restrict_finite_ready26,PTOP.ComposeObligations26P.restrict_finite_ready26]
  exact rawPair

#print axioms native_publishing_callback_inputs70
end PTOP.AspisPrivacyCertificate62
