import AspisHonestConcreteFullCompleteG32

/-!
# CpAlign Part 2(c): G32 Stored-Proof Header Extraction (`CpAlignHeader`)

Discharges `wire_len` (`inp.stored.length = 55815`) and `wire_prefix_magic`
(`inp.stored.take 8 = AspisOneTx.summedMagic`) directly from G32's acceptance predicate
`AspisRefine.CompleteV2.Accepts D H inp` (hence directly from `wAttemptFull_accepts`).
Zero extra hypotheses; pure axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisRefine.CompleteV2

/-- Any input accepted by G32's verifier (`Accepts D H inp`) has a valid 55,815-byte summed
stored proof starting with `AspisOneTx.summedMagic` (`"ASPIS\0\0\2"`). -/
theorem accepts_stored_header
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (inp : Input)
    (hacc : Accepts D H inp) :
    inp.stored.length = 55815 ∧
    inp.stored.take 8 = AspisOneTx.summedMagic ∧
    ∃ p : OraclePortCompactDraft.Parsed, AspisOneTx.parseSummed inp.stored = some p := by
  unfold Accepts AcceptsAt AspisR33.HitMass.verifier at hacc
  rw [AspisR33.Decision.verifier_eval] at hacc
  dsimp only at hacc
  set tr := LiteralTranscript.erasePrefix
    (AspisR33.transcriptR33 (AspisR33.pr D) inp.stored H inp.statement inp.proof 40)
  unfold AspisRR.RoundKS14.decision at hacc
  split_ifs at hacc with hguard
  · cases hpr : AspisOneTx.parseReachedS inp.stored tr with
    | none =>
      rw [hpr] at hacc
      simp [eval] at hacc
    | some p =>
      have hps : AspisOneTx.parseSummed inp.stored = some p :=
        (AspisOneTx.parsedS inp.stored tr p hpr).1
      have hsum : AspisOneTx.acceptsSummed inp.stored = true :=
        (AspisOneTx.parseSummed_header inp.stored p hps).1
      have ⟨hlen, hmagic, _, _⟩ := (AspisOneTx.acceptsSummed_iff inp.stored).mp hsum
      exact ⟨hlen, hmagic, p, hps⟩
  · simp [eval] at hacc

theorem accepts_wire_len
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (inp : Input) (hacc : Accepts D H inp) :
    inp.stored.length = 55815 :=
  (accepts_stored_header D H inp hacc).1

theorem accepts_wire_prefix_magic
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (inp : Input) (hacc : Accepts D H inp) :
    inp.stored.take 8 = AspisOneTx.summedMagic :=
  (accepts_stored_header D H inp hacc).2.1

#print axioms accepts_stored_header
#print axioms accepts_wire_len
#print axioms accepts_wire_prefix_magic

end CpAlign
end
