import AspisRR312Replay
import AspisRR296Segment

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round312
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC2

/-- Mark direct and submission-program reads as asks and honest-call reads as honest. -/
def originSegment {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) :
    {n k : Nat} → CampNK n k → Nat → History → Nat → OriginProgram (Option Input)
  | _, _, .stop, _, _, _ => .done none
  | _, _, .ask a f, j, h, i => .ask a fun v =>
      originSegment sample code nc pc D (f v) j
        ⟨put h.table a v, h.log ++ [(a,v)], h.replies⟩ i
  | _, _, .call f, j, h, i =>
      bindOrigin (markOrigin false (track (sample j (nc j)) h)) fun xh =>
        bindOrigin (markOrigin false (track (code (pc j) xh.1 xh.2) xh.2)) fun rh =>
          originSegment sample code nc pc D (f rh.1.reply) (j+1)
            ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1.reply]⟩ i
  | _, _, .submit P f, j, h, i =>
      bindOrigin (markOrigin true (track P h)) fun ih =>
        match i with
        | 0 => .done (some ih.1)
        | i+1 => bindOrigin (markOrigin true (track (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 ih.1) ih.2)) fun vh =>
            originSegment sample code nc pc D (f vh.1) j vh.2 i

theorem erase_originSegment {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) :
    eraseOrigin (originSegment sample code nc pc D C j h i) =
      countedSegment sample code nc pc D C j h i := by
  induction C generalizing j h i with
  | stop => rfl
  | ask a f ih => simp only [originSegment, eraseOrigin, countedSegment]; congr 1; funext v; exact ih v _ _ _
  | call f ih =>
      simp only [originSegment, erase_bindOrigin, erase_markOrigin, countedSegment]
      congr 1; funext xh; congr 1; funext rh; exact ih _ _ _ _
  | submit P f ih =>
      simp only [originSegment, erase_bindOrigin, erase_markOrigin, countedSegment]
      congr 1; funext xh
      cases i with
      | zero => rfl
      | succ i =>
          simp only [erase_bindOrigin, erase_markOrigin]
          congr 1; funext vh; exact ih _ _ _ _

#print axioms erase_originSegment
end AspisRR.Round312
end
