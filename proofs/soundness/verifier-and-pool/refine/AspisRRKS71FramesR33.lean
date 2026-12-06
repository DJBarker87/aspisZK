import AspisRRKS22Clean
import AspisOneTxRun

/-! Transcript frame facts for an arbitrary parameterised decision. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKS71R33
open AspisOneTx.Run AspisRR.RoundKS14
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx
open AspisAcceptance (AspisChecks)

abbrev input (P : Prover) (H : Bytes → State) := (eval H P).2
abbrev reached40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :=
  LiteralTranscript.erasePrefix
    ((AspisRows40.Protocol.protocol D).transcript H (input P H).statement (input P H).proof 40)
abbrev terminal40 (P : Prover) (H : Bytes → State) := LiteralTranscript.erase ((input P H).proof 40)
abbrev run40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :=
  eval H (AspisR33.HitMass.original D (decision node) P)

theorem chain_reads40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (j : Nat) (hj : j < 33) (a : Bytes)
    (ha : a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H (input P H).statement
      (input P H).proof j).toProgram).1.map Prod.fst) :
    a ∈ (run40 node D P H).1.map Prod.fst := by
  have he := AspisR33.chain_first33 D (AspisRows40.Protocol.protocol D).extract
    (input P H).stored H (input P H).statement (input P H).proof j hj
  change a ∈ (eval H ((LiteralByteProtocol.protocol D (AspisRows40.Protocol.protocol D).extract).chain H
    (input P H).statement (input P H).proof j).toProgram).1.map Prod.fst at ha
  rw [← he] at ha
  change a ∈ (eval H (AspisR33.HitMass.original D (decision node) P)).1.map Prod.fst
  rw [AspisR33.HitMass.original_eval]
  change a ∈ ((eval H P).1 ++ (eval H (AspisR33.Decision.verifier D (input P H).stored
    ((decision node) (input P H).stored) (input P H).statement (input P H).proof)).1).map Prod.fst
  rw [AspisR33.Decision.verifier_eval]
  dsimp only
  simp only [List.map_append,List.mem_append]
  refine Or.inr (Or.inl ?_)
  obtain ⟨x, hx, hxa⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨x, List.mem_flatten.mpr ⟨_, List.mem_map.mpr
    ⟨j, List.mem_range.mpr (by omega), rfl⟩, hx⟩, hxa⟩

theorem view_run40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    view (run40 node D P H) = ((run40 node D P H).1,
      (((input P H).statement,(input P H).proof),(run40 node D P H).2.2)) := by
  change view (eval H (AspisR33.HitMass.original D (decision node) P)) = _
  simp only [view, AspisR33.HitMass.original_eval]

theorem frame_eq40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (n : Nat) (hn : n ≤ 33) :
    RawCutWordsFromView.frameFromView D (view (run40 node D P H)) n =
      RawCutWordsFromView.frame D H (input P H).statement (input P H).proof n := by
  rw [view_run40]
  dsimp only [RawCutWordsFromView.frameFromView, RawCutWordsFromView.frame, Protocol.chain]
  rw [transcript_eq_of_chains D H _ _ _ n (fun j hj a ha =>
    OracleProgramReplay.oracleOf_eq H _ (FS.eval_consistent H _) a
      (chain_reads40 node D P H j (by omega) a ha))]

theorem firstCell_mem40 (H : Bytes → State)
    (s : Sampler Bytes State LiteralTranscript.Challenge) (a : Bytes)
    (ha : firstCell s = some a) : a ∈ (eval H s.toProgram).1.map Prod.fst := by
  cases s with
  | done c => cases ha
  | ask i k =>
      simp only [FS2.firstCell, Option.some.injEq] at ha
      subst i
      exact List.mem_cons_self ..
  | multi c cs nd k =>
      simp only [FS2.firstCell, Option.some.injEq] at ha
      subst c
      exact List.mem_cons_self ..

/-- Every sampler frame below 40 (in particular the three commitment frames)
was read in the run. -/
theorem frame_read40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (row : Nat) (bound : row < 33) :
    Read (run40 node D P H).1 (RawCutWordsFromView.frameFromView D (view (run40 node D P H)) row) := by
  rw [frame_eq40 node D P H row (by omega)]
  have hbounded : firstCell (LiteralTranscript.samp row
      ((LiteralByteProtocol.protocol D).transcript H (input P H).statement (input P H).proof row)
      ((LiteralByteProtocol.protocol D).msg (input P H).proof row)) ≠ none :=
    UnifiedSampler.firstCell_some _ _ _ _ _
  have hmap {I J A C : Type} [DecidableEq I] [Inhabited A]
      (label : I → J) (s : Sampler I A C) :
      firstCell (ProgramSamplerMap.map label s) = (firstCell s).map label := by
    cases s <;> rfl
  have hn : firstCell ((LiteralByteProtocol.protocol D).chain H
      (input P H).statement (input P H).proof row) ≠ none := by
    change firstCell (ProgramSamplerMap.map Addr.toBytes _) ≠ none
    rw [hmap]
    simpa using hbounded
  unfold RawCutWordsFromView.frame
  cases h : firstCell ((LiteralByteProtocol.protocol D).chain H
      (input P H).statement (input P H).proof row) with
  | none => exact False.elim (hn h)
  | some a =>
    simp only [Option.getD_some]
    exact chain_reads40 node D P H row bound a (firstCell_mem40 H _ a h)


#print axioms chain_reads40
#print axioms view_run40
#print axioms firstCell_mem40
#print axioms frame_read40
#print axioms frame_eq40
end AspisRR.RoundKS71R33
end
