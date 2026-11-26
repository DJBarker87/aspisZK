import AspisPrivacyCertificate63_69ce

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Scalar length separation; ADDED fact is a local unaligned byte length. -/
theorem precommit_ne_notfour69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (variant : Fin 256) (digest nonce : State) (a : Bytes) (length_added : a.length % 4 ≠ 0) :
    (ExtraFrame.precommit x.pubBytes variant digest nonce).address ≠ a := by
  intro equal_added
  have length_eq_added := congrArg List.length equal_added
  rw [(extra_lengths35 x.pubBytes variant variant digest digest nonce digest digest digest 0).2.1] at length_eq_added
  have public_added := (public_guard35 x guard_added).1
  omega

theorem precommit_ne_opening_reads69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (variant : Fin 256) (digest nonce : State) (z : Block5) (payload_added : z.payload.length % 4 = 0) :
    ∀ e ∈ z.reads, e.1 ≠ (ExtraFrame.precommit x.pubBytes variant digest nonce).address := by
  intro e member_added
  simp only [Block5.reads,List.mem_cons,List.not_mem_nil,or_false] at member_added
  rcases member_added with rfl | rfl | rfl
  · exact Ne.symm (precommit_ne_opening_absorb69 x guard_added variant digest nonce _ _ _ payload_added)
  · exact Ne.symm (precommit_ne_notfour69 x guard_added variant digest nonce _ (by rw [(phase_lengths35 z.absorbed).2.2.1]; decide))
  · exact Ne.symm (precommit_ne_notfour69 x guard_added variant digest nonce _ (by rw [(phase_lengths35 z.absorbed).2.2.2]; decide))

theorem precommit_ne_pair_reads69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (variant : Fin 256) (digest nonce : State) (z : Pair5) :
    ∀ e ∈ z.reads, e.1 ≠ (ExtraFrame.precommit x.pubBytes variant digest nonce).address := by
  intro e member_added
  simp only [Pair5.reads,List.mem_cons,List.not_mem_nil,or_false] at member_added
  rcases member_added with rfl | rfl
  · exact Ne.symm (precommit_ne_notfour69 x guard_added variant digest nonce _ (by rw [(phase_lengths35 z.before).2.2.1]; decide))
  · exact Ne.symm (precommit_ne_notfour69 x guard_added variant digest nonce _ (by rw [(phase_lengths35 z.before).2.2.2]; decide))

theorem precommit_ne_scanner_reads69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (variant : Fin 256) (digest nonce : State) (z : QueryReceipt5) (payload_added : z.payload.length % 4 = 0) :
    ∀ e ∈ z.reads, e.1 ≠ (ExtraFrame.precommit x.pubBytes variant digest nonce).address := by
  intro e member_added
  simp only [QueryReceipt5.reads,List.mem_cons,List.mem_flatMap] at member_added
  rcases member_added with rfl | ⟨q,_,member_added⟩
  · exact Ne.symm (precommit_ne_opening_absorb69 x guard_added variant digest nonce _ _ _ payload_added)
  · exact precommit_ne_pair_reads69 x guard_added variant digest nonce q e member_added

/-- Reconstructed transcript reads exclude every precommit. ADDED local
record alignment is supplied for actual publications by native_records_aligned69. -/
theorem precommit_ne_transcript69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (variant : Fin 256) (digest nonce : State) (g : GamePublication)
    (records_added : ∀ r ∈ g.pub.records, r.payload.length % 4 = 0) :
    ∀ e ∈ transcriptReads10 x g, e.1 ≠ (ExtraFrame.precommit x.pubBytes variant digest nonce).address := by
  intro e member_added
  simp only [transcriptReads10,List.mem_append,List.mem_singleton,List.mem_flatMap] at member_added
  rcases member_added with ((((start | semantic) | openingStart) | opening) | scanner) | rho
  · subst e
    exact Ne.symm (precommit_ne_shape69 x guard_added variant digest nonce .semanticStart _ (semantic_start_shape35 x _) (by decide))
  · obtain ⟨row,_,member_added⟩ := semantic
    exact precommit_ne_semantic_reads69 x guard_added variant digest nonce _
      (semantic_payload_aligned69 g records_added row) e member_added
  · subst e
    exact Ne.symm (precommit_ne_shape69 x guard_added variant digest nonce .openingStart _ (opening_start_shape35 _ _ _) (by decide))
  · obtain ⟨row,_,member_added⟩ := opening
    exact precommit_ne_opening_reads69 x guard_added variant digest nonce _
      (lookup_payload_aligned69 g records_added row) e member_added
  · exact precommit_ne_scanner_reads69 x guard_added variant digest nonce _
      (lookup_payload_aligned69 g records_added 31) e scanner
  · exact precommit_ne_opening_reads69 x guard_added variant digest nonce _ rfl e rho

#print axioms precommit_ne_notfour69
#print axioms precommit_ne_opening_reads69
#print axioms precommit_ne_pair_reads69
#print axioms precommit_ne_scanner_reads69
#print axioms precommit_ne_transcript69
end PTOP.AspisPrivacyCertificate62
