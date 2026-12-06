import AspisPrivacyCertificate63_70hc

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.Fixed
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.deprecated false

/-- The SINGLE chain address formula is attached to the actual transcript
reconstruction, for every step. This is membership, not native physical index
alignment or nonselection, and assumes no relation between publications. -/
theorem transcript_chain_read_member70 (x : AspisRR.Public) (g : GamePublication) (t : Fin 115) :
    (transcriptChainAddress70 x g t,g.answer10 t.val) ∈ transcriptReads10 x g := by
  let e := (transcriptChainAddress70 x g t,g.answer10 t.val)
  have sem_member (r : Nat) (rb : r < 27) (hm : e ∈ (semanticRow10 g r).reads x) :
      e ∈ transcriptReads10 x g := by
    simp only [transcriptReads10,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (List.mem_flatMap.mpr ⟨r,List.mem_range.mpr rb,hm⟩)))))
  have open_member (r : Nat) (rb : 27 ≤ r ∧ r < 31) (hm : e ∈ (openingRow10 g r).reads) :
      e ∈ transcriptReads10 x g := by
    simp only [transcriptReads10,List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨r,List.mem_range'_1.mpr rb,hm⟩)))
  have scan_member (hm : e ∈ (scanner10 g).reads) : e ∈ transcriptReads10 x g := by
    simp only [transcriptReads10,List.mem_append]
    exact Or.inl (Or.inr hm)
  have rho_member (hm : e ∈ (rhoRow10 g).reads) : e ∈ transcriptReads10 x g := by
    simp only [transcriptReads10,List.mem_append]
    exact Or.inr hm
  change e ∈ _
  by_cases z : t.val = 0
  · simp only [e,transcriptChainAddress70,if_pos z,z,transcriptReads10,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
  by_cases sem : t.val ≤ 81
  · apply sem_member ((t.val-1)/3) (by omega)
    rcases (show (t.val-1)%3 = 0 ∨ (t.val-1)%3 = 1 ∨ (t.val-1)%3 = 2 by omega) with ph | ph | ph
    · simp only [e,transcriptChainAddress70,if_neg z,if_pos sem,if_pos ph,semanticRow10,Row4.reads,
        List.mem_cons,List.not_mem_nil,or_false]
      apply Or.inl
      congr 2 <;> omega
    · simp only [e,transcriptChainAddress70,if_neg z,if_pos sem,
        if_neg (show (t.val-1)%3 ≠ 0 by omega),if_pos ph,semanticRow10,Row4.reads,
        List.mem_cons,List.not_mem_nil,or_false]
      apply Or.inr; apply Or.inl
      congr 2 <;> omega
    · simp only [e,transcriptChainAddress70,if_neg z,if_pos sem,
        if_neg (show (t.val-1)%3 ≠ 0 by omega),if_neg (show (t.val-1)%3 ≠ 1 by omega),
        semanticRow10,Row4.reads,List.mem_cons,List.not_mem_nil,or_false]
      apply Or.inr; apply Or.inr
      congr 2 <;> omega
  by_cases start : t.val = 82
  · simp only [e,transcriptChainAddress70,if_neg z,if_neg sem,if_pos start,start,transcriptReads10,
      List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
  by_cases opening : t.val ≤ 94
  · apply open_member ((t.val-83)/3+27) (by omega)
    rcases (show (t.val-83)%3 = 0 ∨ (t.val-83)%3 = 1 ∨ (t.val-83)%3 = 2 by omega) with ph | ph | ph
    · simp only [e,transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_pos opening,if_pos ph,
        openingRow10,Block5.reads,List.mem_cons,List.not_mem_nil,or_false]
      apply Or.inl
      congr 2 <;> omega
    · simp only [e,transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_pos opening,
        if_neg (show (t.val-83)%3 ≠ 0 by omega),if_pos ph,
        openingRow10,Block5.reads,List.mem_cons,List.not_mem_nil,or_false]
      apply Or.inr; apply Or.inl
      congr 2 <;> omega
    · simp only [e,transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_pos opening,
        if_neg (show (t.val-83)%3 ≠ 0 by omega),if_neg (show (t.val-83)%3 ≠ 1 by omega),
        openingRow10,Block5.reads,List.mem_cons,List.not_mem_nil,or_false]
      apply Or.inr; apply Or.inr
      congr 2 <;> omega
  by_cases scan : t.val = 95
  · apply scan_member
    simp only [e,transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_neg opening,if_pos scan,
      scanner10,QueryReceipt5.reads,List.mem_cons]
    exact Or.inl (by rw [scan])
  by_cases pairs : t.val ≤ 111
  · apply scan_member
    simp only [scanner10,QueryReceipt5.reads,List.mem_cons]
    apply Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨scannerPair10 g ((t.val-96)/2),List.mem_map.mpr ⟨(t.val-96)/2,List.mem_range.mpr (by omega),rfl⟩,?_⟩
    by_cases ph : (t.val-96)%2 = 0
    · simp only [e,transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_neg opening,
        if_neg scan,if_pos pairs,if_pos ph,scannerPair10,Pair5.reads,List.mem_cons,List.not_mem_nil,or_false]
      apply Or.inl
      congr 2 <;> omega
    · simp only [e,transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_neg opening,
        if_neg scan,if_pos pairs,if_neg ph,scannerPair10,Pair5.reads,List.mem_cons,List.not_mem_nil,or_false]
      apply Or.inr
      congr 2 <;> omega
  · apply rho_member
    by_cases r0 : t.val = 112
    · simp only [e,transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_neg opening,
        if_neg scan,if_neg pairs,if_pos r0,rhoRow10,Block5.reads,List.mem_cons,List.not_mem_nil,or_false]
      exact Or.inl (by rw [r0]; rfl)
    by_cases r1 : t.val = 113
    · simp only [e,transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_neg opening,
        if_neg scan,if_neg pairs,if_neg r0,if_pos r1,rhoRow10,Block5.reads,List.mem_cons,List.not_mem_nil,or_false]
      exact Or.inr (Or.inl (by rw [r1]; rfl))
    · have r2 : t.val = 114 := by have := t.isLt; omega
      simp only [e,transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_neg opening,
        if_neg scan,if_neg pairs,if_neg r0,if_neg r1,rhoRow10,Block5.reads,List.mem_cons,List.not_mem_nil,or_false]
      exact Or.inr (Or.inr (by rw [r2]; rfl))

#print axioms transcript_chain_read_member70
end PTOP.AspisPrivacyCertificate62
