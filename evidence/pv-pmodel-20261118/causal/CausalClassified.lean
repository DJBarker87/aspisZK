import CausalOwned
import CausalGuard

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
open AspisRR.Round84
attribute [local instance] Classical.propDecidable

def bodyPrelude {Seed : Type} (data : Seed → AttemptData) (seed : Seed) (x : Public) (H : Hash) : Prelude.Result :=
  let d := data seed
  prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store

/-- Each retained consumer body is stated on this code's evaluated call. -/
theorem guarded_bodies {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) :
    let ev := eval (complete h.table H) (honestCodeGuarded data seed x h)
    AspisRR.Round49.WellFormedCommit x h ev.2.privateRun ∧
    AspisRR.Round50.WellFormedTree x h ev.2.privateRun ∧
    AspisRR.Round86.CompletedRootsBody x h ev.2.privateRun ∧
    AspisRR.Round68.RunSavesStructured ev.2.privateRun ∧
    AspisRR.Round77.LogTranscriptChained x ev.1 ∧
    AspisRR.Round89.SourceHeights ev.2.privateRun ∧ PrefixFrames x ev.1 := by
  let d := data seed
  let K := complete h.table H
  let p := bodyPrelude data seed x K
  by_cases pub : SourcePublic x
  · rw [guarded_pass data seed x h pub,causal_eval]
    exact ⟨joined_wellformed_commit x h H (nonceId d.coins.1) d.coins p,
      joined_wellformed_tree x h H (nonceId d.coins.1) d.coins p,
      joined_completed_roots x h H (nonceId d.coins.1) d.coins p,
      joined_saves_structured x h K (nonceId d.coins.1) d.coins p,
      transcript_chained x pub K (nonceId d.coins.1) d.coins p
        (prelude_operands ⟨x,d.variant⟩ d.witness d.coins K (eraseEncoder d.encoder) d.available d.store)
        (prelude_widths ⟨x,d.variant⟩ d.witness d.coins K d.encoder d.available d.store),
      joined_source_heights x h K (nonceId d.coins.1) d.coins p,
      typed_prefix_frames ⟨x,d.variant⟩ pub d.witness d.coins K d.encoder d.available d.store (nonceId d.coins.1)⟩
  · rw [guarded_fail_eval data seed x h K pub]
    obtain ⟨hc,ht,hr,hs,hh⟩ := rejected_bodies x h
    refine ⟨hc,ht,hr,hs,?_,hh,?_⟩
    · simp [AspisRR.Round77.LogTranscriptChained]
    · simp [PrefixFrames]

theorem guarded_wellformed4 {Seed : Type} (data : Seed → AttemptData) :
    AspisRR.Round86.HonestCodeWellFormed4' (honestCodeGuarded data) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    have b := guarded_bodies data seed x h H
    exact ⟨b.1,b.2.1⟩
  · intro seed x h H
    exact (guarded_bodies data seed x h H).2.2.1
  · intro seed x h H
    exact (guarded_bodies data seed x h H).2.2.2.1
  · intro seed x h H
    exact (guarded_bodies data seed x h H).2.2.2.2.1

theorem guarded_reads {Seed : Type} (data : Seed → AttemptData) :
    AspisRR.Round89.HonestReadsClassified (honestCodeGuarded data) := by
  intro seed x h H i a v
  dsimp only
  intro hit
  by_cases pub : SourcePublic x
  · rw [guarded_pass data seed x h pub,causal_eval] at hit ⊢
    let d := data seed
    let K := complete h.table H
    let p := bodyPrelude data seed x K
    obtain ⟨k,hk⟩ := joined_owned x pub h H (nonceId d.coins.1) d.coins p
      (prelude_operands ⟨x,d.variant⟩ d.witness d.coins K (eraseEncoder d.encoder) d.available d.store)
      (prelude_widths ⟨x,d.variant⟩ d.witness d.coins K d.encoder d.available d.store) i a v hit
    refine ⟨k,⟨hk,joined_source_heights x h K (nonceId d.coins.1) d.coins p⟩,?_⟩
    intro j hj
    exact read_kind_unique x h _ _ i a v j k hj.1 hk
  · rw [guarded_fail_eval data seed x h (complete h.table H) pub] at hit
    simp at hit

/-- The inventory is singleton first; the code premise quantifies over every seed/public/history/oracle. -/
theorem guarded_classified {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) :
    AspisRR.Round95.HonestRunsClassified (honestCodeGuarded data)
      [⟨x,h,(eval (complete h.table H) (honestCodeGuarded data seed x h)).2,[]⟩] :=
  ⟨⟨guarded_wellformed4 data,guarded_reads data⟩,AspisRR.Round95.singleton_satisfier _⟩

#print axioms guarded_bodies
#print axioms guarded_wellformed4
#print axioms guarded_reads
#print axioms guarded_classified
end PVSim.Causal
end
