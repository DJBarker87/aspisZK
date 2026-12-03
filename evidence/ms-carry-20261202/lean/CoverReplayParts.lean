import CoverNativeNodes
import CoverHeadCoins
import ComposeReplayXm0

/-! Parent-node and head coverage reduce the entire replay obligation to its
transcript segment and its opened-leaf segment. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeFactor33P PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- The path forest repeats only the opened leaves and arbitrary node shapes. -/
theorem forest_cover_of_leaves {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : publicEntry (pubView s store) pc)
    (pub : Publication) (tc : PTOP.ComposeChallenge40P.Reader40) (tr : Block33 → Nat → State)
    (leaves : ∀ z ∈ leafReads10 s.publicInput ⟨pub,transcriptAnswersX tc⟩, z.1 ∈ AD57 s store) :
    ∀ z ∈ forestReadsX s.publicInput tr pub, z.1 ∈ AD57 s store := by
  have leaf (l : OpenedLeaf8) (hl : l ∈ openedLeaves10 pub) :
      frameAddress s.publicInput (.leaf l.tag l.payload l.salt) ∈ AD57 s store := by
    apply leaves (_,l.digest)
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have path (p : TreeOpening8) (block : Block33) (base : Nat)
      (hp : p.leaf ∈ openedLeaves10 pub) :
      ∀ z ∈ pathReadsX s.publicInput tr block base p, z.1 ∈ AD57 s store := by
    intro z hz
    simp only [pathReadsX,List.mem_cons] at hz
    rcases hz with he | hz
    · rw [he]
      exact leaf p.leaf hp
    · exact parent_addresses_of_entry s store hpre guard pc entry tr block base _ _ _ _ z hz
  intro z hz
  obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
  have member (l : OpenedLeaf8) (hl : l ∈ [q.c1.leaf,q.c2.leaf,q.folded.leaf]) :
      l ∈ openedLeaves10 pub := List.mem_flatMap.mpr ⟨q,hq,hl⟩
  simp only [queryPathsX,List.mem_append] at hz
  rcases hz with (ha | hb) | hc
  · exact path q.c1 .prefixTranscript 0 (member _ (by simp)) z ha
  · exact path q.c2 .prefixTranscript (2*2^18+6) (member _ (by simp)) z hb
  · exact path q.folded .opening (10+2*2^18) (member _ (by simp)) z hc

/-- Exact residual split: only transcript and opened-leaf address membership
remain. Native public precheck, source guard and entry are original/derived
conditions; nonce nonzero/freshness is derived for every published attempt. -/
theorem replay_cover_of_transcript_leaves {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : publicEntry (pubView s store) pc)
    (pub : Publication) (pv nonce : State) (hn : nonzero nonce)
    (fresh : ¬ ∃ old ∈ store, old.2 = nonce)
    (tc : PTOP.ComposeChallenge40P.Reader40) (tr : Block33 → Nat → State)
    (transcript : ∀ z ∈ transcriptLogX s.publicInput pub tc, z.1 ∈ AD57 s store)
    (leaves : ∀ z ∈ leafReads10 s.publicInput ⟨pub,transcriptAnswersX tc⟩, z.1 ∈ AD57 s store) :
    ∀ z ∈ replayLogX s.publicInput pub s.variant pv nonce tc tr, z.1 ∈ AD57 s store := by
  apply replayLogX_member_of_parts
  · exact transcript
  · exact leaves
  · exact forest_cover_of_leaves s store hpre guard pc entry pub tc tr leaves
  · exact head_addresses_of_entry s store hpre pc entry nonce hn fresh pv tr

end ManySpend.Cover
end
#print axioms ManySpend.Cover.forest_cover_of_leaves
#print axioms ManySpend.Cover.replay_cover_of_transcript_leaves
