import AspisPrivacyCertificate63_69cf
import AspisPrivacyCertificate63_69cg

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A precommit address in the full replay necessarily carries the published
nonce. ADDED local facts are public validity, aligned records, replay
membership and address equality; no execution comparison is assumed. -/
theorem precommit_replay_nonce69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (variant variant' : Fin 256) (digest nonce pv publishedNonce : State) (p : Publication)
    (tc : PTOP.ComposeChallenge40P.Reader40) (tr : Block33 → Nat → State)
    (records_added : ∀ r ∈ p.records, r.payload.length % 4 = 0) (e : Bytes × State)
    (member_added : e ∈ replayLogX x p variant' pv publishedNonce tc tr)
    (address_added : e.1 = (ExtraFrame.precommit x.pubBytes variant digest nonce).address) :
    nonce = publishedNonce := by
  simp only [replayLogX,List.mem_append] at member_added
  rcases member_added with ((transcript | leaves) | forest) | head
  · exact False.elim (precommit_ne_transcript69 x guard_added variant digest nonce _ records_added e transcript address_added)
  · obtain ⟨leaf,_,rfl⟩ := List.mem_map.mp leaves
    exact False.elim (precommit_ne_leaf69 x variant digest nonce _ _ _ address_added.symm)
  · exact False.elim (precommit_ne_forest_reads69 x tr variant digest nonce p e forest address_added)
  · simp only [headReadsX,List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl | rfl
    · exact ((precommit_inputs35 x.pubBytes variant variant' digest nonce pv publishedNonce).mp address_added.symm).2.2
    · exact False.elim (precommit_ne_shape69 x guard_added variant digest nonce .binding _
        (extra_shape35 x guard_added (.attemptBinding _ _ _) trivial) (by decide) address_added.symm)

#print axioms precommit_replay_nonce69
end PTOP.AspisPrivacyCertificate62
