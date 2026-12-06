import AspisRR189End
import AspisR33CleanWords

/-! Round 190, step 1: the Aspis R33 terminal verifier is a function of the ERASED
proof messages. This is the congruence needed to compare the single-pass
verifier run of the redirect-resistance game (raw submitted proof) with the
recorded knowledge-soundness experiment `AspisR33.exp`, which first canonicalises
the submitted proof. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round190
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33

theorem derived33_erase (stored : Bytes) (P P' : LiteralTranscript.Prefix)
    (h : LiteralTranscript.erasePrefix P' = LiteralTranscript.erasePrefix P) :
    derived33 stored P' = derived33 stored P := by
  unfold derived33 read33
  rw [h]

theorem rows_erase (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (pf pf' : LiteralByteProtocol.Proof)
    (same : ∀ i, LiteralTranscript.erase (pf' i) = LiteralTranscript.erase (pf i)) :
    ∀ (k i : Nat) (P P' : LiteralTranscript.Prefix),
      LiteralTranscript.erasePrefix P' = LiteralTranscript.erasePrefix P →
      bind (rowsR33 (pr D) stored pf' k i P')
        (fun Q => d (LiteralTranscript.erasePrefix Q) (LiteralTranscript.erase (pf' 40))) =
      bind (rowsR33 (pr D) stored pf k i P)
        (fun Q => d (LiteralTranscript.erasePrefix Q) (LiteralTranscript.erase (pf 40))) := by
  intro k
  induction k with
  | zero =>
    intro i P P' hp
    simp only [rowsR33, AspisV8R19.OracleProgramOps.bind, hp, same 40]
  | succ k ih =>
    intro i P P' hp
    have hm : LiteralTranscript.erase ((pr D).msg stored pf' i P') =
        LiteralTranscript.erase ((pr D).msg stored pf i P) := by
      by_cases h : i = 33
      · simp only [pr, protocolR33, h, ite_true]
        rw [derived33_erase stored P P' hp]
      · simp only [pr, protocolR33, h, ite_false]
        exact same i
    have hs : LiteralByteSampler.samp i P' ((pr D).msg stored pf' i P') =
        LiteralByteSampler.samp i P ((pr D).msg stored pf i P) := by
      unfold LiteralByteSampler.samp LiteralTranscript.samp
      rw [hp, hm]
    change bind (bind (LiteralByteSampler.samp i P' ((pr D).msg stored pf' i P')).toProgram _) _ =
      bind (bind (LiteralByteSampler.samp i P ((pr D).msg stored pf i P)).toProgram _) _
    rw [hs, program_bind_assoc, program_bind_assoc]
    congr 1
    funext c
    apply ih
    rw [LiteralTranscript.erasePrefix_ext, LiteralTranscript.erasePrefix_ext, hp, hm]

/-- The R33 terminal verifier program depends on the proof only through the
erased messages. -/
theorem verifier_erase (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (pub : LiteralTranscript.Public)
    (pf pf' : LiteralByteProtocol.Proof)
    (same : ∀ i, LiteralTranscript.erase (pf' i) = LiteralTranscript.erase (pf i)) :
    Decision.verifier D stored d pub pf' = Decision.verifier D stored d pub pf := by
  unfold Decision.verifier
  exact rows_erase D stored d pf pf' same 40 0 _ _ rfl

theorem hitmass_verifier_canon (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Input) :
    HitMass.verifier D d (canonInput i) = HitMass.verifier D d i := by
  unfold HitMass.verifier
  exact verifier_erase D i.stored (d i.stored) i.statement _ _
    (fun j => R16CanonReduction.erase_proof i.proof j)

#print axioms derived33_erase
#print axioms rows_erase
#print axioms verifier_erase
#print axioms hitmass_verifier_canon
end AspisRR.Round190
end
