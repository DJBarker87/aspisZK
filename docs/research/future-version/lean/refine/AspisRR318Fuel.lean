import AspisRR318Prover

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
/-- Adversary reads after the indexed submission, including the post-final suffix. -/
def remainingAsksAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    {n k : Nat} → CampNK n k → Nat → History → Nat → Nat
  | _, _, .stop, _, _, _ => 0
  | _, _, .ask a f, j, h, i => remainingAsksAt sample code nc pc D d H (f (H a)) j
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ i
  | _, _, .call f, j, h, i =>
      let xh := (eval H (track (sample j (nc j)) h)).2
      let rh := (eval H (track (code (pc j) xh.1 xh.2) xh.2)).2
      remainingAsksAt sample code nc pc D d H (f rh.1.reply) (j+1)
        ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1.reply]⟩ i
  | _, _, .submit P f, j, h, i =>
      let ih := (eval H (track P h)).2
      let vh := (eval H (track (AspisR33.HitMass.verifier D d ih.1) ih.2)).2
      match i with
      | 0 => askReadsAt sample code nc pc D d H (f vh.1) j vh.2
      | i+1 => remainingAsksAt sample code nc pc D d H (f vh.1) j vh.2 i

theorem first_ask_fuelAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    askCount (originEval H (originSegmentAt sample code nc pc D d C j h 0)).1 +
      remainingAsksAt sample code nc pc D d H C j h 0 = askReadsAt sample code nc pc D d H C j h := by
  induction C generalizing j h with
  | stop => rfl
  | ask a f ih =>
      simp only [originSegmentAt, originEval, askCount, remainingAsksAt, askReadsAt]
      rw [if_pos trivial, Nat.add_assoc, ih]
  | call f ih =>
      simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval,
        askCount_append, askCount_honest, zero_add, remainingAsksAt, askReadsAt]
      exact ih _ _ _
  | submit P f ih =>
      simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval,
        originEval, List.append_nil, askCount_verifier, remainingAsksAt, askReadsAt]


#print axioms first_ask_fuelAt

end AspisRR.Round318
end
