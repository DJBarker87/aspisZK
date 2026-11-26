import AspisPrivacyCertificate63_69bu
import AspisPrivacyCertificate63_69bv

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Static exclusion from the separate leaf prefix, with arbitrary payloads. -/
theorem mask_ne_leaf_reads69 (x : AspisRR.Public) (c : Context) (root : State) (g : GamePublication) :
    ∀ e ∈ leafReads10 x g, e.1 ≠ (maskFrame c root).address := by
  intro e member_added
  obtain ⟨leaf,_,rfl⟩ := List.mem_map.mp member_added
  exact Ne.symm (mask_ne_leaf69 _ _ _ _ _)

/-- The complete ordered replay never contains a mask-seed address. This
is uniform in publication, reader and context. ADDED fact: public validity. -/
theorem mask_ne_replay69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (c : Context) (root : State) (p : Publication) (variant : Fin 256) (pv nonce : State)
    (tc : PTOP.ComposeChallenge40P.Reader40) (tr : Block33 → Nat → State) :
    ∀ e ∈ replayLogX x p variant pv nonce tc tr, e.1 ≠ (maskFrame c root).address := by
  intro e member_added
  simp only [replayLogX,List.mem_append] at member_added
  rcases member_added with ((transcript | leaves) | forest) | head
  · exact mask_ne_transcript69 x guard_added c root _ e transcript
  · exact mask_ne_leaf_reads69 x c root _ e leaves
  · exact mask_ne_forest_reads69 x tr c root p e forest
  · simp only [headReadsX,List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl | rfl
    · exact Ne.symm (mask_ne_shape69 x guard_added c root .precommit _
        (extra_shape35 x guard_added (.precommit x.pubBytes variant pv nonce) rfl) (by decide))
    · exact Ne.symm (mask_ne_shape69 x guard_added c root .binding _
        (extra_shape35 x guard_added (.attemptBinding _ _ _) trivial) (by decide))

#print axioms mask_ne_leaf_reads69
#print axioms mask_ne_replay69
end PTOP.AspisPrivacyCertificate62
