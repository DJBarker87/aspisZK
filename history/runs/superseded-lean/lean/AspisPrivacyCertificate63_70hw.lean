import AspisPrivacyCertificate63_70hv

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The precise remaining physical-base input is equality of actual threaded
RETRY prefix lengths. Native material entry, both exact attempt segments, all
sampler offsets and every chain index are supplied internally. ADDED
retry_length_added is still OPEN for later same-class publishing attempts;
this theorem neither adopts it as a final premise nor claims the full step. -/
theorem native_retry_length_chain_alignment70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u)
    (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (k : Fin 8) (pubU pubV : Publication)
    (publishedU_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU)
    (publishedV_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (retry_length_added :
      retryPrefixLength70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 0 store k.val =
      retryPrefixLength70 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 0 store k.val) :
    ∀ t : Fin 115, ∃ (i : Fin 28427056) (a b : (Occurrence33 × Bytes) × State),
      (nativeHistory68 s0 store x u)[i.val]? = some a ∧
      (nativeHistory68 s0 store x v)[i.val]? = some b ∧
      a.1.1 = (k.val,transcriptCoordinateX t.val) ∧ b.1.1 = (k.val,transcriptCoordinateX t.val) := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  obtain ⟨precheck,targetU,reachedU,⟨stageU⟩⟩ := native_published_stage63 sU store HU k.val pubU publishedU_added
  obtain ⟨_,targetV,reachedV,⟨stageV⟩⟩ := native_published_stage63 sV store HV k.val pubV publishedV_added
  obtain ⟨sourceU⟩ := prelude_source35 HU _ s0.publicInput stageU.ready stageU.accepted
  obtain ⟨sourceV⟩ := prelude_source35 HV _ s0.publicInput stageV.ready stageV.accepted
  let entryU : MaterialEntry35 HU (attemptData7 (backbone21 sU).data k.val targetU) s0.publicInput :=
    ⟨sourceU.sec,sourceU.nextStore,sourceU.secrets,sourceU.reservation⟩
  let entryV : MaterialEntry35 HV (attemptData7 (backbone21 sV).data k.val targetV) s0.publicInput :=
    ⟨sourceV.sec,sourceV.nextStore,sourceV.secrets,sourceV.reservation⟩
  obtain ⟨beforeU,afterU,countU,segmentU⟩ := native_reached_retry_prefix70 s0 store x u k.val targetU precheck reachedU
  obtain ⟨beforeV,afterV,countV,segmentV⟩ := native_reached_retry_prefix70 s0 store x v k.val targetV precheck reachedV
  have entryOffset : beforeU.length = beforeV.length := countU.trans (retry_length_added.trans countV.symm)
  exact native_entered_chain_alignment70 s0 store publish0 x u v guard_added precheck c2width_added
    goodU_added goodV_added k pubU pubV targetU targetV publishedU_added publishedV_added reachedU reachedV
    entryU entryV beforeU afterU beforeV afterV segmentU segmentV entryOffset overlap_added

#print axioms native_retry_length_chain_alignment70
end PTOP.AspisPrivacyCertificate62
