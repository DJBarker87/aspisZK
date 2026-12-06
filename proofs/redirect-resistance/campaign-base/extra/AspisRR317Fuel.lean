import AspisRR316FirstCount

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round317
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316

/-- Adversary reads after the indexed submission, including the post-final suffix. -/
def remainingAsks {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    {n k : Nat} → CampNK n k → Nat → History → Nat → Nat
  | _, _, .stop, _, _, _ => 0
  | _, _, .ask a f, j, h, i => remainingAsks sample code nc pc D H (f (H a)) j
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ i
  | _, _, .call f, j, h, i =>
      let xh := (eval H (track (sample j (nc j)) h)).2
      let rh := (eval H (track (code (pc j) xh.1 xh.2) xh.2)).2
      remainingAsks sample code nc pc D H (f rh.1.reply) (j+1)
        ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1.reply]⟩ i
  | _, _, .submit P f, j, h, i =>
      let ih := (eval H (track P h)).2
      let vh := (eval H (track (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 ih.1) ih.2)).2
      match i with
      | 0 => askReads sample code nc pc D H (f vh.1) j vh.2
      | i+1 => remainingAsks sample code nc pc D H (f vh.1) j vh.2 i

theorem first_ask_fuel {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    askCount (originEval H (originSegment sample code nc pc D C j h 0)).1 +
      remainingAsks sample code nc pc D H C j h 0 = askReads sample code nc pc D H C j h := by
  induction C generalizing j h with
  | stop => rfl
  | ask a f ih =>
      simp only [originSegment, originEval, askCount, remainingAsks, askReads]
      rw [if_pos trivial, Nat.add_assoc, ih]
  | call f ih =>
      simp only [originSegment, originEval_bind, originEval_mark, track_eval,
        askCount_append, askCount_honest, zero_add, remainingAsks, askReads]
      exact ih _ _ _
  | submit P f ih =>
      simp only [originSegment, originEval_bind, originEval_mark, track_eval,
        originEval, List.append_nil, askCount_verifier, remainingAsks, askReads]

#print axioms first_ask_fuel
end AspisRR.Round317
end
