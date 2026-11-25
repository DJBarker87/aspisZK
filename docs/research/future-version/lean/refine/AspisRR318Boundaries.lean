import AspisRR318Count

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round318
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316




open AspisRR.Round317 (campOriginsAt campOriginsAt_separated)

/-- A short name for the actual marked execution prefix. -/
abbrev markedPrefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Nat) :=
  originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
    Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i

/-- Every later entry carries the corresponding marked prefix and verifier pass. -/
theorem campaign_tail_marked_boundaries {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (markedPrefix tape C D d i)).2 = some inp → i+m < k →
    ∀ j, j < m → ∃ next,
      (originEval H (markedPrefix tape C D d (i+1+j))).2 = some next ∧
      (eval H (campOriginsAt D d (originProdNKAt tape C D d fallback) m
        ((originEval H (markedPrefix tape C D d i)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts)).2.1[j]? =
        some ((originEval H (markedPrefix tape C D d (i+1+j))).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d next)).1,
          (next, (eval H (AspisR33.HitMass.verifier D d next)).2)) := by
  intro m
  induction m with
  | zero => intro i verdicts inp hv hi hk j hj; omega
  | succ m ih =>
      intro i verdicts inp hv hi hk j hj
      obtain ⟨tail, next, he, ht, hn, hf⟩ :=
        marked_nextAt tape C D d fallback H i verdicts inp hv hi (by omega)
      cases j with
      | zero =>
          refine ⟨next, by simpa using hn, ?_⟩
          simp only [campOriginsAt, eval_bind, recordOrigin_eval, he,
            OracleProgramRecording.eval_record, eval, List.append_nil,
            List.getElem?_cons_zero, Nat.add_zero]
          rw [← List.append_assoc, ht]
      | succ j =>
          obtain ⟨x, hx, hc⟩ := ih (i+1)
            (verdicts ++ [(next, (eval H (AspisR33.HitMass.verifier D d next)).2)]) next
            (by simp [hv]) hn (by omega) j (by omega)
          have hidx : i+1+1+j = i+1+(j+1) := by omega
          rw [hidx] at hx hc
          refine ⟨x, hx, ?_⟩
          simp only [campOriginsAt, eval_bind, recordOrigin_eval, he,
            OracleProgramRecording.eval_record, eval, List.append_nil,
            List.getElem?_cons_succ]
          rw [← List.append_assoc, ht]
          exact hc

/-- Each campaign entry is its actual marked prefix followed by its verifier. -/
theorem campaign_marked_boundaryAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      (originEval H (markedPrefix tape C D d j)).2 = some inp ∧
      (eval H (campOriginsAt D d (originProdNKAt tape C D d fallback) k [] [])).2.1[j]? =
        some ((originEval H (markedPrefix tape C D d j)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D d inp)).2)) := by
  cases k with
  | zero => omega
  | succ m =>
      obtain ⟨first, hf⟩ := originSegmentAt_present tape C D d 0 H (by omega)
      cases j with
      | zero =>
          refine ⟨first, hf, ?_⟩
          simp only [campOriginsAt, eval_bind, recordOrigin_eval, originProdNKAt,
            replayOrigin, originEval_bind, originEval, eval, List.length_nil,
            List.append_nil, List.nil_append, hf, Option.getD_some,
            OracleProgramRecording.eval_record, List.getElem?_cons_zero]
      | succ j =>
          obtain ⟨inp, hi, hc⟩ := campaign_tail_marked_boundaries tape C D d fallback H m 0
            [(first, (eval H (AspisR33.HitMass.verifier D d first)).2)] first
            (by simp) hf (by omega) j (by omega)
          refine ⟨inp, by simpa [Nat.add_comm] using hi, ?_⟩
          simp only [campOriginsAt, eval_bind, recordOrigin_eval, originProdNKAt,
            replayOrigin, originEval_bind, originEval, eval, List.length_nil,
            List.append_nil, List.nil_append, hf, Option.getD_some,
            OracleProgramRecording.eval_record, List.getElem?_cons_succ]
          simpa [Nat.add_comm] using hc

/-- Instantiation at the final campaign's item-29 decision, without a single-pass premise. -/
theorem campaign_marked_boundary_separated {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      (originEval H (markedPrefix tape C D (RoundKS14.decision RoundKS14.separatedNode) j)).2 = some inp ∧
      (eval H (RoundKS2.camp D (RoundKS14.decision RoundKS14.separatedNode)
        (prodNKAt tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2[j]? =
        some ((originEval H (markedPrefix tape C D (RoundKS14.decision RoundKS14.separatedNode) j)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D (RoundKS14.decision RoundKS14.separatedNode) inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D (RoundKS14.decision RoundKS14.separatedNode) inp)).2)) := by
  obtain ⟨inp, hi, hc⟩ := campaign_marked_boundaryAt tape C D
    (RoundKS14.decision RoundKS14.separatedNode) fallback H j hj
  rw [campOriginsAt_separated] at hc
  have hp := congrArg Prod.snd (campOrigins_projection D
    (originProdNKAt tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) H k [] [])
  rw [erase_originProdNKAt] at hp
  dsimp only at hp
  rw [hp] at hc
  exact ⟨inp, hi, hc⟩

#print axioms campaign_tail_marked_boundaries
#print axioms campaign_marked_boundaryAt
#print axioms campaign_marked_boundary_separated
end AspisRR.Round318
end
