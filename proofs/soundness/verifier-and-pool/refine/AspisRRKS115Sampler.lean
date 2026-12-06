import AspisRRKS112PlainChain
import AspisRRKS112ReseedChain
import R1LiteralByteSampler

/-! Actual sampler reads and their targeted state-carrying exits. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS115
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

private theorem mapped_eval {Cv : Type} {L : Nat} (H : Bytes → State)
    (s : Sampler (Addr L) State (TranscriptView.Challenge Cv)) :
    eval H (ProgramSamplerMap.map Addr.toBytes s).toProgram =
      mapView Addr.toBytes (eval (fun a => H a.toBytes) s.toProgram) := by
  unfold ProgramSamplerMap.map
  rw [ProgramSamplerMap.toProgram_fromProgram]
  exact eval_rename _ _ _

/-- The exit addresses are actual reads, not merely byte-format candidates.
The initial row uses the row-zero absorb; row 26 uses the reseed; all other
non-query rows use the ordinary advance. -/
theorem sampler_exit {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD : 5 ≤ p.D) (H : Bytes → State) (row : Nat)
    (P : UnifiedSampler.Prefix M Cv L) (m : TranscriptView.Message M)
    (valid : UnifiedSampler.messageValid row m) (notQuery : row ≠ 31) :
    let s := ProgramSamplerMap.map Addr.toBytes (UnifiedSampler.samp p hD row P m)
    ∃ a mid b, firstCell s = some a ∧
      AspisRR.RoundKS111.targetChain H a (mid ++ [b]) ∧
      (∀ x ∈ a :: (mid ++ [b]), x ∈ (eval H s.toProgram).1.map Prod.fst) ∧
      (eval H s.toProgram).2.2 = H b := by
  dsimp only
  cases row with
  | zero =>
    cases m with
    | payload msg => contradiction
    | initial root =>
      rw [UnifiedSampler.row_zero]
      let init := PublicInitFrame.addr P.statement.pubBytes P.statement.initFits root
      let begin := PublicInitFrame.row0 p hD (H init.toBytes)
      let advance := advanceA p (H begin.toBytes)
      refine ⟨init.toBytes, [begin.toBytes], advance.toBytes, rfl, ?_, ?_, ?_⟩
      · exact ⟨⟨4, AspisRR.RoundKS112.absorb_target p _ 160 PublicInitFrame.emptyRecord hD⟩,
          ⟨⟨4, AspisRR.RoundKS112.advance_target p _⟩, trivial⟩⟩
      · rw [mapped_eval, DuplexSamplers.initial_eval]
        intro x hx
        simp only [mapView, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp [init, begin, advance]
      · rw [mapped_eval, DuplexSamplers.initial_eval]
        rfl
  | succ i =>
    cases m with
    | initial root => contradiction
    | payload msg =>
      let a := UnifiedSampler.absorb p (i+1) P msg
      let advance := advanceA p (H a.toBytes)
      by_cases reseed : i+1 = 26
      · have hi : i = 25 := by omega
        subst i
        rw [UnifiedSampler.row_reseed]
        let r : Addr L := OpeningReseedFrame.addr P.statement.tag
          (by have := P.statement.initFits; omega) (H advance.toBytes)
        refine ⟨a.toBytes, [advance.toBytes], r.toBytes, rfl, ?_, ?_, ?_⟩
        · exact ⟨⟨4, AspisRR.RoundKS112.advance_target p _⟩,
            ⟨⟨2, AspisRR.RoundKS112.reseed_target _ _ _⟩, trivial⟩⟩
        · rw [mapped_eval, DuplexSamplers.reseeded_eval]
          intro x hx
          simp only [mapView, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp [a, advance, r]
        · rw [mapped_eval, DuplexSamplers.reseeded_eval]
          rfl
      · rw [UnifiedSampler.row_ordinary p hD (i+1) (by omega) reseed notQuery]
        refine ⟨a.toBytes, [], advance.toBytes, rfl, ?_, ?_, ?_⟩
        · exact ⟨⟨4, AspisRR.RoundKS112.advance_target p _⟩, trivial⟩
        · rw [mapped_eval, DuplexSamplers.plain_eval]
          intro x hx
          simp only [mapView, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false, List.nil_append] at hx ⊢
          rcases hx with rfl | rfl <;> simp [a, advance]
        · rw [mapped_eval, DuplexSamplers.plain_eval]
          rfl

#print axioms sampler_exit
end AspisRR.RoundKS115
end
