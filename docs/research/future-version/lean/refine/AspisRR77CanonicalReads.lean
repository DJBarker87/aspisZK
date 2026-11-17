import AspisRR77CanonicalState

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round77
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1

/-- An address receipt is lifted using the evaluated Program's consistency. -/
theorem pair_of_read {O : Type} (H : Bytes → State) (P : Program Bytes State O)
    (a : Bytes) (read : a ∈ (eval H P).1.map Prod.fst) : (a,H a) ∈ (eval H P).1 := by
  obtain ⟨av,mem,addr⟩ := List.mem_map.mp read
  have value := FS.eval_consistent H P av mem
  have eq : av = (a,H a) := Prod.ext addr (value.trans (congrArg H addr))
  rwa [← eq]

theorem row_reads (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (r : Nat)
    (nonzero : r ≠ 0) (notQuery : r ≠ 31)
    (b : SelectedTranscriptParams.Message)
    (shape : LiteralTranscript.erase (pf r) = .payload b) :
    let a := RawTranscriptFrameBytes.absorb (actualState D H x pf r) r b.val
    let tr := (eval H ((LiteralByteProtocol.protocol D).chain H x pf r).toProgram).1
    (a,H a) ∈ tr ∧
      (Fixed.advanceInput (H a),H (Fixed.advanceInput (H a))) ∈ tr ∧
      (r = 26 → (RawTranscriptFrameBytes.reseed x.tag (H (Fixed.advanceInput (H a))),
        H (RawTranscriptFrameBytes.reseed x.tag (H (Fixed.advanceInput (H a))))) ∈ tr) := by
  intro a tr
  have statement := AspisRows40.Literal.transcript_statement (LiteralByteProtocol.protocol D) H x pf r
  have hs : (LiteralTranscript.erasePrefix
      ((LiteralByteProtocol.protocol D).transcript H x pf r)).statement = x := statement
  change _ ∧ _ ∧ _
  dsimp only [tr]
  change _ ∧ _ ∧ (r = 26 → _)
  have erased := sampler_erased r ((LiteralByteProtocol.protocol D).transcript H x pf r) (pf r) b shape
  change LiteralByteSampler.samp r _ (pf r) = _ at erased
  change _ ∈ (eval H (LiteralByteSampler.samp r _ (pf r)).toProgram).1 ∧ _
  rw [erased,LiteralByteSampler.eval_eq]
  unfold LiteralTranscript.samp
  change _ ∈ (mapView Addr.toBytes
    (eval (fun z => H z.toBytes) (UnifiedSampler.samp SelectedTranscriptParams.params _ r
      (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H x pf r))
      (.payload b)).toProgram)).1 ∧ _
  by_cases reseed : r = 26
  · subst r
    rw [UnifiedSampler.row_reseed,DuplexSamplers.reseeded_eval]
    simp only [mapView,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil]
    simp only [OpeningReseedFrame.addr,UnifiedSampler.absorb,absorbA,advanceA,
      Addr.toBytes_ofBytes] at *
    refine ⟨Or.inl rfl,Or.inr (Or.inr (Or.inl rfl)),?_⟩
    intro _
    rw [hs]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [UnifiedSampler.row_ordinary _ _ r nonzero reseed notQuery,DuplexSamplers.plain_eval]
    simp only [mapView,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil]
    refine ⟨Or.inl ?_,Or.inr (Or.inr (Or.inl ?_)),?_⟩
    · rfl
    · rfl
    · intro eq; exact False.elim (reseed eq)

#print axioms pair_of_read
#print axioms row_reads
end AspisRR.Round77
end
