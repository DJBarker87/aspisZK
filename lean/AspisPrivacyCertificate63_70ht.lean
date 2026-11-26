import AspisPrivacyCertificate63_70hs

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] guarded33 attempt33

/-- The ENTIRE publishing chain has common physical indices when the call
publishes on its first attempt. Native prelude rejection streams, salt lengths
and entry offsets are all supplied; no equal-offset or matched-read premise
remains. Later publishing attempts still require the retry-prefix construction.
Current byte addresses, nonselection and answer equality are not concluded. -/
theorem native_initial_publishing_chain_alignment70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u)
    (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (pubU pubV : Publication)
    (publishedU_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published 0 pubU)
    (publishedV_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published 0 pubV)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    ∀ t : Fin 115, ∃ (i : Fin 28427056) (a b : (Occurrence33 × Bytes) × State),
      (nativeHistory68 s0 store x u)[i.val]? = some a ∧
      (nativeHistory68 s0 store x v)[i.val]? = some b ∧
      a.1.1 = (0,transcriptCoordinateX t.val) ∧ b.1.1 = (0,transcriptCoordinateX t.val) := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  obtain ⟨precheck,targetU,reachedU,⟨stageU⟩⟩ := native_published_stage63 sU store HU 0 pubU publishedU_added
  obtain ⟨_,targetV,reachedV,⟨stageV⟩⟩ := native_published_stage63 sV store HV 0 pubV publishedV_added
  have targetEqU : targetU = store := by
    obtain ⟨m,hm,sm⟩ := reached_threaded35 HU sU 8 0 store 0 targetU reachedU
    have m0 : m = 0 := by omega
    simpa only [m0,threadedStore21] using sm
  have targetEqV : targetV = store := by
    obtain ⟨m,hm,sm⟩ := reached_threaded35 HV sV 8 0 store 0 targetV reachedV
    have m0 : m = 0 := by omega
    simpa only [m0,threadedStore21] using sm
  subst targetU
  subst targetV
  obtain ⟨sourceU⟩ := prelude_source35 HU _ s0.publicInput stageU.ready stageU.accepted
  obtain ⟨sourceV⟩ := prelude_source35 HV _ s0.publicInput stageV.ready stageV.accepted
  let entryU : MaterialEntry35 HU (attemptData7 (backbone21 sU).data 0 store) s0.publicInput :=
    ⟨sourceU.sec,sourceU.nextStore,sourceU.secrets,sourceU.reservation⟩
  let entryV : MaterialEntry35 HV (attemptData7 (backbone21 sV).data 0 store) s0.publicInput :=
    ⟨sourceV.sec,sourceV.nextStore,sourceV.secrets,sourceV.reservation⟩
  have initial (H : Hash) (s : CallInputs21 C D) (n : Nat) :
      ∃ after, (eval (nativeLabelHash36s H) (call33 s (n+1) 0 store)).1 =
        (eval (nativeLabelHash36s H) (attempt33 s 0 store)).1 ++ after := by
    simp only [call33,eval_bind,eval_record33_36s]
    exact ⟨_,rfl⟩
  obtain ⟨afterU,segmentU⟩ := initial HU sU 7
  obtain ⟨afterV,segmentV⟩ := initial HV sV 7
  have nativeU : nativeHistory68 s0 store x u = [] ++
      (eval (nativeLabelHash36s HU) (attempt33 sU 0 store)).1 ++ afterU := by
    change (eval (nativeLabelHash36s HU) (guarded33 sU store)).1 = _
    rw [guarded33,if_pos precheck]
    simpa only [List.nil_append] using segmentU
  have nativeV : nativeHistory68 s0 store x v = [] ++
      (eval (nativeLabelHash36s HV) (attempt33 sV 0 store)).1 ++ afterV := by
    have precheckV : publicPrecheck21 sV = true := precheck
    change (eval (nativeLabelHash36s HV) (guarded33 sV store)).1 = _
    rw [guarded33,if_pos precheckV]
    simpa only [List.nil_append] using segmentV
  exact native_entered_chain_alignment70 s0 store publish0 x u v guard_added precheck c2width_added
    goodU_added goodV_added ⟨0,by omega⟩ pubU pubV store store publishedU_added publishedV_added
    reachedU reachedV entryU entryV [] afterU [] afterV nativeU nativeV rfl overlap_added

#print axioms native_initial_publishing_chain_alignment70
end PTOP.AspisPrivacyCertificate62
