import AspisPrivacyCertificate59bP
import ComposeReadback47P
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59c.lean (sha256 cca84ae0b54c2117): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59cP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.ComposeChallenge40P PTOP.ComposeReadback47P
open ComposeWidths35P ComposeFactor33P ComposeTerminal31P CausalWitness20P T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

/-- Row zero has the empty payload; its first input is the answer to the start frame. -/
theorem transcript_row0_59 (x : AspisRR.Public) (g : GamePublication) :
    (frameAddress x (.semantic (g.answer10 0) 0 0 []), g.answer10 1) ∈ transcriptReads10 x g := by
  have hm : (frameAddress x (.semantic (g.answer10 0) 0 0 []), g.answer10 1) ∈
      (List.range 27).flatMap (fun r => (semanticRow10 g r).reads x) := by
    apply List.mem_flatMap.mpr
    refine ⟨0, by simp, ?_⟩
    simp [semanticRow10, semanticPayload10, Row4.reads]
  simp only [transcriptReads10, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))

/-- A successful semantic execution reads the first row at its initial state. -/
theorem semantic_row0_59 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (hsucc : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome =
      .success sem) :
    (frameAddress x (.semantic state 0 0 []), H (frameAddress x (.semantic state 0 0 []))) ∈
      (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1 := by
  obtain ⟨hs, hhs, hr⟩ := semantic_success_reads47 x H attempt coins store r state prior helper pad enc mask sem hsucc
  rw [hr]
  apply List.mem_append_left
  simp only [rowsCode3, eval_bind, eval, List.append_nil]
  exact List.mem_append_left _ (by simp [stepCode3, eval])

#print axioms transcript_row0_59
#print axioms semantic_row0_59
end PTOP.AspisPrivacyCertificate59cP
