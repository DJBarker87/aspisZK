import AspisRR299Campaign

/-! The initial campaign boundary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round300
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.Round297 AspisRR.Round298 AspisRR.Round299

/-- The actual campaign starts at the first counted boundary. -/
theorem campaign_initial_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (m : Nat) (hk : 0 < k) :
    ∃ inp,
      (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial 0)).2 = some inp ∧
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        (m+1) [] [])).2.head? =
        some ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial 0)).1 ++
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2)) := by
  obtain ⟨inp, hi⟩ := countedSegment_present (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D C 0
    Round168.Fixed.initial 0 H hk
  have he := prodNK_eval_prefix tape C D fallback H []
    (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial 0)).1 [] inp rfl hi
  refine ⟨inp, hi, ?_⟩
  simp only [RoundKS2.camp, eval_bind, OracleProgramRecording.eval_record,
    AspisR33.HitMass.original_eval, he, eval, List.append_nil, List.nil_append,
    List.head?_cons]

/-- Every subsequent campaign entry is the corresponding counted boundary. -/
theorem campaign_tail_boundaries {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i + 1 →
    (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp →
    i + m < k →
    ∀ j, j < m → ∃ next,
      (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1+j))).2 = some next ∧
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback) m
        ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1 ++
         (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1) verdicts)).2[j]? =
        some ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1+j))).1 ++
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)).1,
          (next, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)).2)) := by
  intro m
  induction m with
  | zero => intro i verdicts inp hv hi hk j hj; omega
  | succ m ih =>
    intro i verdicts inp hv hi hk j hj
    obtain ⟨rest, next, he, hn, hp⟩ := prodNK_next_boundary tape C D fallback H i verdicts inp hv hi (by omega)
    cases j with
    | zero =>
      refine ⟨next, ?_, ?_⟩
      · simpa using hp
      · simp only [RoundKS2.camp, eval_bind, OracleProgramRecording.eval_record,
          AspisR33.HitMass.original_eval, he, eval, List.append_nil,
          List.getElem?_cons_zero, Nat.add_zero]
        rw [hn]
        simp only [List.append_assoc]
    | succ j =>
      obtain ⟨x, hx, hc⟩ := ih (i+1)
        (verdicts ++ [(next, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)).2)]) next
        (by simp [hv]) hp (by omega) j (by omega)
      have hidx : i+1+1+j = i+1+(j+1) := by omega
      rw [hidx] at hx hc
      refine ⟨x, hx, ?_⟩
      · simp only [RoundKS2.camp, eval_bind, OracleProgramRecording.eval_record,
          AspisR33.HitMass.original_eval, he, eval, List.append_nil,
          List.getElem?_cons_succ]
        rw [hn] at hc
        simpa only [List.append_assoc] using hc

/-- The campaign starting empty returns every counted submission boundary in order. -/
theorem campaign_boundaries {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial j)).2 = some inp ∧
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[j]? =
        some ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial j)).1 ++
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2)) := by
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨first, hf⟩ := countedSegment_present (Round196.sampleN tape)
      (Round196.callCodeN tape) Round155.tape Round155.tape D C 0
      Round168.Fixed.initial 0 H (by omega)
    have he := prodNK_eval_prefix tape C D fallback H []
      (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial 0)).1 [] first rfl hf
    cases j with
    | zero =>
      refine ⟨first, hf, ?_⟩
      simp only [RoundKS2.camp, eval_bind, OracleProgramRecording.eval_record,
        AspisR33.HitMass.original_eval, he, eval, List.append_nil, List.nil_append,
        List.getElem?_cons_zero]
    | succ j =>
      obtain ⟨inp, hi, hc⟩ := campaign_tail_boundaries tape C D fallback H m 0
        [(first, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 first)).2)] first
        (by simp) hf (by omega) j (by omega)
      refine ⟨inp, ?_, ?_⟩
      · simpa [Nat.add_comm] using hi
      · simp only [RoundKS2.camp, eval_bind, OracleProgramRecording.eval_record,
          AspisR33.HitMass.original_eval, he, eval, List.append_nil, List.nil_append,
          List.getElem?_cons_succ]
        simpa [Nat.add_comm] using hc

/-- The submission and verdict returned by the campaign occur at the same index in genNK. -/
theorem campaign_submission {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[j]? =
        some ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial j)).1 ++
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2)) ∧
      (run H (genNK tape C D)).2.1.subs[j]? =
        some (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2) := by
  obtain ⟨inp, hi, hc⟩ := campaign_boundaries tape C D fallback H j hj
  obtain ⟨pre, tail, hp, hs⟩ := countedSegment_submission (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D C 0 [] [] 0
    Round168.Fixed.initial [] j H inp hi
  refine ⟨inp, hc, ?_⟩
  simp only [List.nil_append] at hs
  change (run H (gameNK (Round196.sampleN tape) (Round196.callCodeN tape)
    Round155.tape Round155.tape D C 0 [] [] 0 Round168.Fixed.initial [])).2.1.subs[j]? = _
  rw [hs, ← hp]
  simp

#print axioms campaign_submission
#print axioms campaign_boundaries
#print axioms campaign_tail_boundaries
#print axioms campaign_initial_boundary
end AspisRR.Round300
end
