import AspisPublicationPublicFrames

noncomputable section
open Classical
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open PTOP.ComposeWidths35P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate62
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Each semantic row is separated by alignment, even though its state-first
address may begin with an arbitrary oracle-answer byte. -/
theorem row_not_public (x : AspisRR.Public) (width : x.pubBytes.length % 4 = 0)
    (z : Row4) (aligned : z.payload.length % 4 = 0) :
    ∀ e ∈ z.reads x, ¬ PublicShape e.1 := by
  intro e he
  simp only [Row4.reads,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact semantic_not_public _ _ _ _ aligned
  · exact nonstatement_not_public _ width .squeeze _ (squeeze_shape35 _ _) (by decide)
  · exact nonstatement_not_public _ width .advance _ (advance_shape35 _ _) (by decide)

theorem block_not_public (z : Block5) (aligned : z.payload.length % 4 = 0) :
    ∀ e ∈ z.reads, ¬ PublicShape e.1 := by
  intro e he
  simp only [Block5.reads,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact opening_not_public _ _ _ aligned
  · intro h; have len := h.1; rw [(phase_lengths35 z.absorbed).2.2.1] at len; omega
  · intro h; have len := h.1; rw [(phase_lengths35 z.absorbed).2.2.2] at len; omega

theorem pair_not_public (z : Pair5) : ∀ e ∈ z.reads, ¬ PublicShape e.1 := by
  intro e he
  simp only [Pair5.reads,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · intro h; have len := h.1; rw [(phase_lengths35 z.before).2.2.1] at len; omega
  · intro h; have len := h.1; rw [(phase_lengths35 z.before).2.2.2] at len; omega

theorem scanner_not_public (z : QueryReceipt5) (aligned : z.payload.length % 4 = 0) :
    ∀ e ∈ z.reads, ¬ PublicShape e.1 := by
  intro e he
  simp only [QueryReceipt5.reads,List.mem_cons,List.mem_flatMap] at he
  rcases he with rfl | ⟨q,_,he⟩
  · exact opening_not_public _ _ _ aligned
  · exact pair_not_public q e he

theorem transcript_not_public (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (g : GamePublication) (records : ∀ r ∈ g.pub.records, r.payload.length % 4 = 0) :
    ∀ e ∈ transcriptReads10 x g, ¬ PublicShape e.1 := by
  intro e he
  have width := (public_guard35 x guard).1
  simp only [transcriptReads10,List.mem_append,List.mem_singleton,List.mem_flatMap] at he
  rcases he with ((((start | semantic) | openingStart) | opening) | scanner) | rho
  · subst e
    exact nonstatement_not_public _ width .semanticStart _ (semantic_start_shape35 x _) (by decide)
  · obtain ⟨row,_,he⟩ := semantic
    exact row_not_public x width _ (semantic_payload_aligned69 g records row) e he
  · subst e
    exact nonstatement_not_public _ width .openingStart _ (opening_start_shape35 _ _ _) (by decide)
  · obtain ⟨row,_,he⟩ := opening
    exact block_not_public _ (lookup_payload_aligned69 g records row) e he
  · exact scanner_not_public _ (lookup_payload_aligned69 g records 31) e scanner
  · exact block_not_public _ rfl e rho

theorem parent_not_public (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (siblings : List State) :
    ∀ level pos current e, e ∈ parentReadsX x tr block base level pos current siblings → ¬ PublicShape e.1 := by
  induction siblings with
  | nil => simp only [parentReadsX,List.not_mem_nil,false_implies,implies_true]
  | cons sibling rest ih =>
    intro level pos current e he
    simp only [parentReadsX,List.mem_cons] at he
    rcases he with rfl | he
    · split <;> exact nonstatement_not_public 0 (by decide) .parent _ (parent_shape35 _ _ _) (by decide)
    · exact ih _ _ _ e he

theorem path_not_public (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (p : TreeOpening8) :
    ∀ e ∈ pathReadsX x tr block base p, ¬ PublicShape e.1 := by
  intro e he
  simp only [pathReadsX,List.mem_cons] at he
  rcases he with rfl | he
  · exact leaf_not_public _ _ _
  · exact parent_not_public x tr block base p.siblings _ _ _ e he

theorem forest_not_public (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (p : PVSim.Causal.Publication) : ∀ e ∈ forestReadsX x tr p, ¬ PublicShape e.1 := by
  intro e he
  simp only [forestReadsX,List.mem_flatMap,queryPathsX,List.mem_append] at he
  obtain ⟨q,_,(he | he) | he⟩ := he
  · exact path_not_public x tr _ _ _ e he
  · exact path_not_public x tr _ _ _ e he
  · exact path_not_public x tr _ _ _ e he

/-- EVERY extended replay point is outside the public-point grammar of
EVERY call. Only record alignment and the selected input guard are needed. -/
theorem replay_not_public (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (p : PVSim.Causal.Publication) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (tc : PTOP.ComposeChallenge40P.Reader40) (tr : Block33 → Nat → State)
    (records : ∀ r ∈ p.records, r.payload.length % 4 = 0) :
    ∀ e ∈ replayLogX x p variant pv nonce tc tr, ¬ PublicShape e.1 := by
  intro e he
  have width := (public_guard35 x guard).1
  simp only [replayLogX,List.mem_append] at he
  rcases he with ((ht | hl) | hf) | hh
  · exact transcript_not_public x guard _ records e ht
  · obtain ⟨leaf,_,rfl⟩ := List.mem_map.mp hl
    exact leaf_not_public _ _ _
  · exact forest_not_public x tr p e hf
  · simp only [headReadsX,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl | rfl
    · exact nonstatement_not_public _ width .precommit _
        (extra_shape35 x guard (.precommit _ _ _ _) rfl) (by decide)
    · exact nonstatement_not_public _ width .binding _
        (extra_shape35 x guard (.attemptBinding _ _ _) trivial) (by decide)

#print axioms row_not_public
#print axioms block_not_public
#print axioms pair_not_public
#print axioms scanner_not_public
#print axioms transcript_not_public
#print axioms parent_not_public
#print axioms path_not_public
#print axioms forest_not_public
#print axioms replay_not_public
end ManySpend2.AspisPublication
