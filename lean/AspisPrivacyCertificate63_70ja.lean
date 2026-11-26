import AspisPrivacyCertificate63_70jb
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
attribute [local irreducible] guarded33 sim62

/-- Source-attachment component of the one payload step. Both publishing
material segments have the same physical base. The original source receipts
are explicit local data, supplied from prelude_source35 at each native use.
Callback projection is deliberately compiled in a separate small declaration. -/
theorem native_publishing_material_segments70 {C D Pi : Type}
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
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data k.val targetV) pubV)
    (sourceU_added : PreludeSource35 (nativeHash68 s0 store x u)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val targetU) s0.publicInput stageU_added.ready)
    (sourceV_added : PreludeSource35 (nativeHash68 s0 store x v)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data k.val targetV) s0.publicInput stageV_added.ready) :
    let HU := nativeHash68 s0 store x u
    let HV := nativeHash68 s0 store x v
    let dU := attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val targetU
    let dV := attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data k.val targetV
    let ctxU := PTOP.ComposeObligations26P.preludeContext26 HU ⟨s0.publicInput,dU.variant⟩ sourceU_added.sec
    let ctxV := PTOP.ComposeObligations26P.preludeContext26 HV ⟨s0.publicInput,dV.variant⟩ sourceV_added.sec
    ∃ beforeU afterU beforeV afterV,
      nativeHistory68 s0 store x u = beforeU ++ materialReads36s HU k.val dU.encoder dU.witness ctxU sourceU_added.sec ++ afterU ∧
      nativeHistory68 s0 store x v = beforeV ++ materialReads36s HV k.val dV.encoder dV.witness ctxV sourceV_added.sec ++ afterV ∧
      beforeU.length = beforeV.length := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  let dU := attemptData7 (backbone21 sU).data k.val targetU
  let dV := attemptData7 (backbone21 sV).data k.val targetV
  have precheck_added := (native_published_stage63 sU store HU k.val pubU publishedU_added).1
  let sourceU := sourceU_added
  let sourceV := sourceV_added
  let entryU : MaterialEntry35 HU dU s0.publicInput := ⟨sourceU.sec,sourceU.nextStore,sourceU.secrets,sourceU.reservation⟩
  let entryV : MaterialEntry35 HV dV s0.publicInput := ⟨sourceV.sec,sourceV.nextStore,sourceV.secrets,sourceV.reservation⟩
  obtain ⟨beforeU,afterU,countU,segmentU⟩ := native_reached_retry_prefix70 s0 store x u k.val targetU precheck_added reachedU_added
  obtain ⟨beforeV,afterV,countV,segmentV⟩ := native_reached_retry_prefix70 s0 store x v k.val targetV precheck_added reachedV_added
  have retry := native_publishing_retry_prefix70 s0 store publish0 x u v guard_added c2width_added
    goodU_added goodV_added class_added k pubU pubV publishedU_added publishedV_added overlap_added
  have offset_added : beforeU.length = beforeV.length := countU.trans (retry.trans countV.symm)
  have segmentU_added : nativeHistory68 s0 store x u = beforeU ++
      (eval (nativeLabelHash36s HU) (labelledPrelude36s sU k.val targetU)).1 ++
      ((eval (nativeLabelHash36s HU) (labelledAfter36s HU sU k.val targetU)).1 ++ afterU) := by
    rw [labelled_attempt_reads36s] at segmentU
    simpa only [List.append_assoc] using segmentU
  have segmentV_added : nativeHistory68 s0 store x v = beforeV ++
      (eval (nativeLabelHash36s HV) (labelledPrelude36s sV k.val targetV)).1 ++
      ((eval (nativeLabelHash36s HV) (labelledAfter36s HV sV k.val targetV)).1 ++ afterV) := by
    rw [labelled_attempt_reads36s] at segmentV
    simpa only [List.append_assoc] using segmentV
  let ctxU := entryContext35 HU dU s0.publicInput entryU
  let ctxV := entryContext35 HV dV s0.publicInput entryV
  let headU : List ((Occurrence33 × Bytes) × State) :=
    [(((k.val,Block33.statement,0),s0.publicInput.pubBytes),HU s0.publicInput.pubBytes),
     (((k.val,Block33.precommit,0),(ExtraFrame.precommit s0.publicInput.pubBytes dU.variant
       (HU s0.publicInput.pubBytes) entryU.sec.nonce).address),
       HU (ExtraFrame.precommit s0.publicInput.pubBytes dU.variant
         (HU s0.publicInput.pubBytes) entryU.sec.nonce).address)]
  let headV : List ((Occurrence33 × Bytes) × State) :=
    [(((k.val,Block33.statement,0),s0.publicInput.pubBytes),HV s0.publicInput.pubBytes),
     (((k.val,Block33.precommit,0),(ExtraFrame.precommit s0.publicInput.pubBytes dV.variant
       (HV s0.publicInput.pubBytes) entryV.sec.nonce).address),
       HV (ExtraFrame.precommit s0.publicInput.pubBytes dV.variant
         (HV s0.publicInput.pubBytes) entryV.sec.nonce).address)]
  have shapeU : (eval (nativeLabelHash36s HU) (labelledPrelude36s sU k.val targetU)).1 =
      headU ++ materialReads36s HU k.val dU.encoder dU.witness ctxU entryU.sec := by
    have reserved := entryU.reservation
    change reserve (HU sU.publicInput.pubBytes) entryU.sec.nonce
      (attemptData7 (backbone21 sU).data k.val targetU).store = some entryU.nextStore at reserved
    rw [labelledPrelude36s,labelled_prelude_reads36s,entryU.secrets]
    dsimp only
    rw [reserved]
    simpa only [labelled_material_reads36s,ctxU,entry_context_values36s,headU,dU,sU,
      (withCoins_public50 s0 (jointCoins62 u)).1]
  have shapeV : (eval (nativeLabelHash36s HV) (labelledPrelude36s sV k.val targetV)).1 =
      headV ++ materialReads36s HV k.val dV.encoder dV.witness ctxV entryV.sec := by
    have reserved := entryV.reservation
    change reserve (HV sV.publicInput.pubBytes) entryV.sec.nonce
      (attemptData7 (backbone21 sV).data k.val targetV).store = some entryV.nextStore at reserved
    rw [labelledPrelude36s,labelled_prelude_reads36s,entryV.secrets]
    dsimp only
    rw [reserved]
    simpa only [labelled_material_reads36s,ctxV,entry_context_values36s,headV,dV,sV,
      (withCoins_public50 s0 (jointCoins62 v)).1]
  have materialU : nativeHistory68 s0 store x u = (beforeU ++ headU) ++
      materialReads36s HU k.val dU.encoder dU.witness ctxU entryU.sec ++ ((eval (nativeLabelHash36s HU) (labelledAfter36s HU sU k.val targetU)).1 ++ afterU) := by
    rw [shapeU] at segmentU_added
    simpa only [List.append_assoc] using segmentU_added
  have materialV : nativeHistory68 s0 store x v = (beforeV ++ headV) ++
      materialReads36s HV k.val dV.encoder dV.witness ctxV entryV.sec ++ ((eval (nativeLabelHash36s HV) (labelledAfter36s HV sV k.val targetV)).1 ++ afterV) := by
    rw [shapeV] at segmentV_added
    simpa only [List.append_assoc] using segmentV_added
  have statementAddress (p : Bytes) : (ExtraFrame.statement p).address = p := rfl
  refine ⟨beforeU ++ headU,(eval (nativeLabelHash36s HU) (labelledAfter36s HU sU k.val targetU)).1 ++ afterU,
    beforeV ++ headV,(eval (nativeLabelHash36s HV) (labelledAfter36s HV sV k.val targetV)).1 ++ afterV,?_,?_,?_⟩
  · simpa only [ctxU,entry_context_values36s,PTOP.ComposeObligations26P.preludeContext26,answer,statementAddress,entryU,sourceU,HU,dU,sU] using materialU
  · simpa only [ctxV,entry_context_values36s,PTOP.ComposeObligations26P.preludeContext26,answer,statementAddress,entryV,sourceV,HV,dV,sV] using materialV
  · simp only [List.length_append,headU,headV,List.length_cons,List.length_nil,offset_added]

#print axioms native_publishing_material_segments70
end PTOP.AspisPrivacyCertificate62
