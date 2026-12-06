import AspisPrivacyCertificate63_69bt

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Static scanner-pair separation, independent of scanner success. -/
theorem mask_ne_pair_reads69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (c : Context) (root : State) (z : Pair5) :
    ∀ e ∈ z.reads, e.1 ≠ (maskFrame c root).address := by
  intro e member_added
  simp only [Pair5.reads,List.mem_cons,List.not_mem_nil,or_false] at member_added
  rcases member_added with rfl | rfl
  · exact Ne.symm (mask_ne_marker69 c root _ 1 (by decide) (by simp [OpeningFrame5.address,after_state35]))
  · exact Ne.symm (mask_ne_marker69 c root _ 2 (by decide) (by simp [OpeningFrame5.address,after_state35]))

/-- Static scanner-list separation, including exhausted scanners. -/
theorem mask_ne_scanner_reads69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (c : Context) (root : State) (z : QueryReceipt5) :
    ∀ e ∈ z.reads, e.1 ≠ (maskFrame c root).address := by
  intro e member_added
  simp only [QueryReceipt5.reads,List.mem_cons,List.mem_flatMap] at member_added
  rcases member_added with rfl | ⟨q,_,member_added⟩
  · exact Ne.symm (mask_ne_marker69 c root _ 0 (by decide) (source_opening_marker35 _ _ _))
  · exact mask_ne_pair_reads69 x guard_added c root q e member_added

/-- The full reconstructed transcript excludes mask-seed reads, for ANY
publication payloads and answers. The sole ADDED fact is public validity. -/
theorem mask_ne_transcript69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (c : Context) (root : State) (g : GamePublication) :
    ∀ e ∈ transcriptReads10 x g, e.1 ≠ (maskFrame c root).address := by
  intro e member_added
  simp only [transcriptReads10,List.mem_append,List.mem_singleton,List.mem_flatMap] at member_added
  rcases member_added with ((((start | semantic) | openingStart) | opening) | scanner) | rho
  · subst e
    exact Ne.symm (mask_ne_shape69 x guard_added c root .semanticStart _ (semantic_start_shape35 x _) (by decide))
  · obtain ⟨row,_,member_added⟩ := semantic
    exact mask_ne_semantic_reads69 x guard_added c root _ e member_added
  · subst e
    exact Ne.symm (mask_ne_shape69 x guard_added c root .openingStart _ (opening_start_shape35 _ _ _) (by decide))
  · obtain ⟨row,_,member_added⟩ := opening
    exact mask_ne_opening_reads69 x guard_added c root _ e member_added
  · exact mask_ne_scanner_reads69 x guard_added c root _ e scanner
  · exact mask_ne_opening_reads69 x guard_added c root _ e rho

#print axioms mask_ne_pair_reads69
#print axioms mask_ne_scanner_reads69
#print axioms mask_ne_transcript69
end PTOP.AspisPrivacyCertificate62
