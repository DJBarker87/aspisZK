import AspisRRBlitzB2aW3Terminal

/-! Bounded transcript byte grammar. Row bounds are essential: an arbitrary
natural-number label in the old grammar is not the forty-row protocol. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisOneTx AspisRR.BlitzB2a AspisRR.Round220
open AspisRR.RoundKS14 AspisRR.RoundKS5

/-- The five frame families of the forty-row transcript, with its actual row
range. Provider conformance supplies this grammar, not a security conclusion. -/
def TranscriptFrame40 (x : AspisRR.Public) (q : Bytes) : Prop :=
  (∃ root, q = AspisRR.Fixed.semanticStartAddress x root) ∨
  (∃ s row payload, row < 40 ∧ q = RawTranscriptFrameBytes.absorb s row payload) ∨
  (∃ s, q = AspisRR.Fixed.challengeInput s) ∨
  (∃ s, q = AspisRR.Fixed.advanceInput s) ∨
  (∃ s, q = RawTranscriptFrameBytes.reseed x.tag s)

theorem frame40_frame (x : AspisRR.Public) (q : Bytes) (h : TranscriptFrame40 x q) :
    TranscriptFrame x q := by
  rcases h with h | ⟨s,row,payload,_,he⟩ | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨s,row,payload,he⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem frame40_bytes (x : AspisRR.Public) (q : Bytes) (h : TranscriptFrame40 x q) :
    (q.getD 0 0).val = 85 ∨ q.length = 33 ∨ q.length = 62 ∨
      (160 ≤ (q.getD 33 0).val ∧ (q.getD 33 0).val < 200) := by
  rcases h with ⟨root,rfl⟩ | ⟨s,row,payload,hr,rfl⟩ | ⟨s,rfl⟩ | ⟨s,rfl⟩ | ⟨s,rfl⟩
  · exact Or.inl (by simp [AspisRR.Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
      RawTranscriptFrameBytes.semanticDomain])
  · right; right; right
    have he := absorb_label s row payload
    rw [List.getD_eq_getElem?_getD,he]
    simp only [Option.getD_some,RawTranscriptFrameBytes.label,UnifiedLabels.label,Fin.val_mk]
    omega
  · exact Or.inr (Or.inl (by simp [AspisRR.Fixed.challengeInput,bytes_length]))
  · exact Or.inr (Or.inl (advance_length s))
  · exact Or.inr (Or.inr (Or.inl (reseed_length x.tag s)))

theorem leaf_length_lower (p : Parsed) (hlen : p.wire.length = 55815)
    (tree pos : Nat) (hpos : pos < 22) : 128 ≤ (leaf p tree pos).length := by
  have hopen : (opening p pos).length = 832 := by
    unfold opening
    exact slice_length _ _ _ (by omega)
  unfold leaf
  split_ifs <;> simp [BinMerkle32Leaf.leafInput,slice,List.length_take,List.length_drop,hopen]

theorem terminal_not_frame40 (a : Bytes) (h : TerminalAddress a) (x : AspisRR.Public) :
    ¬ TranscriptFrame40 x a := by
  intro frame
  have hf := frame40_bytes x a frame
  rcases h with ⟨p,hlen,hscan,kind,pos,hpos,rfl⟩ | ⟨l,r,rfl⟩
  · have hfirst := leaf_first_byte p kind pos
    have hlabel := leaf_label_lt p hlen hscan kind pos hpos
    have hlength := leaf_length_lower p hlen kind pos hpos
    rcases hf with h | h | h | h <;> omega
  · have hfirst : ((separatedNode (OracleDecisionMultiTree.children l r)).getD 0 0).val = 18 := by
      simp [separatedNode,AspisRR.RoundKS9.nodeC]
    have hlength : (separatedNode (OracleDecisionMultiTree.children l r)).length = 66 := by
      simp [separatedNode,AspisRR.RoundKS9.nodeC,bytes_length]
    have hlabel : ((separatedNode (OracleDecisionMultiTree.children l r)).getD 33 0).val = 255 := by
      simp [separatedNode,AspisRR.RoundKS9.nodeC,List.getD_eq_getElem?_getD,
        List.getElem?_append_right,bytes_length]
    rcases hf with h | h | h | h <;> omega

/-- Terminal-only shown transcript contact is impossible under the provider's
bounded grammar, for every effective oracle and every input. -/
theorem frame40_read_is_row (D : AspisRR.RealKSBridge.Decoder)
    (H : Bytes → State) (i : OraclePortStoredExperimentC4.Input) (a : Bytes)
    (read : a ∈ (verifierLog D H i).map Prod.fst) (x : AspisRR.Public)
    (frame : TranscriptFrame40 x a) : a ∈ (rowsLog D H i).map Prod.fst := by
  by_contra outside
  exact terminal_not_frame40 a (terminal_contact D H i a read outside) x frame

end AspisRR.BlitzB2aW3
#check AspisRR.BlitzB2aW3.frame40_frame
#print axioms AspisRR.BlitzB2aW3.frame40_frame
#check AspisRR.BlitzB2aW3.frame40_bytes
#print axioms AspisRR.BlitzB2aW3.frame40_bytes
#check AspisRR.BlitzB2aW3.leaf_length_lower
#print axioms AspisRR.BlitzB2aW3.leaf_length_lower
#check AspisRR.BlitzB2aW3.terminal_not_frame40
#print axioms AspisRR.BlitzB2aW3.terminal_not_frame40
#check AspisRR.BlitzB2aW3.frame40_read_is_row
#print axioms AspisRR.BlitzB2aW3.frame40_read_is_row
