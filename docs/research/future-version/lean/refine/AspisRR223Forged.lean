import AspisRR196_193Classify
import AspisRR222Accept

/-! Round 223, item 1 (restatement) on the endpoint's fixture.

Round 222's `genN_forged_rows_chained` is stated for `AspisRR.Round191.genN`, the round 191 fixture
(call index encoded in a salt byte).  The endpoint theorems of rounds 196 to 218
(`RR_end_N_comp_F`, `ProverFirstPaid`) are about `AspisRR.Round196.genN`, the fixture with the
client's per-call derivation.  This module states the forged-row theorem for the round 196
`genN`, with the payload function fixed to `PL` of the forged proof (round 222 had
`∃ pl`), and adds the link from `PL` to the messages of the forged proof (the clause of
`verifier_rows_chained`).  The proof is that of round 222 with `Round196.run_experiment_full`.

The round 191 fixture is not used. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round223
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisR1.OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round222

/-- The `N`-call game before the terminal verifier (round 196 fixture). -/
def gameN {n : Nat} (tape : Nat → State) (C : CampN n) : Trace SRun Outcome :=
  VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
    (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial

theorem genN_eq {n : Nat} (tape : Nat → State) (C : CampN n) (D : LiteralByteProtocol.Decoder) :
    genN tape C D = VisitTrace.experiment D AspisR33.dV_aspisR33 (gameN tape C) := rfl

/-- The experiment's output is the outcome of the game and the verifier's decision. -/
theorem genN_result {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (genN tape C D)).2.1 =
      ((run H (gameN tape C)).2.1,
       (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
        (run H (gameN tape C)).2.1.forgery)).2) := by
  simp only [genN, gameN, VisitTrace.experiment, Round97.run_seq, Round155.run_lift, run]

/-- ITEM 1, restated on the round 196 fixture.  In `genN`, if the terminal decision accepts, the log
is `before ++ (rows ++ T)` with `before` the log of the game, the first root is the message of row 0,
`PL` of the forged proof is the framed message bytes, and every read of the forged proof's rows, at
its index in the whole log, is a `RowRead` over the whole log with payload function `PL` and
public data the forged statement. -/
theorem genN_forged_rows_chained_PL {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ha : ((run H (genN tape C D)).2.1).2 = true) :
    let o := (run H (gameN tape C)).2.1
    let before := (run H (gameN tape C)).1
    let rows := (eval H (AspisR33.rowsR33 (AspisR33.pr D) o.forgery.stored o.forgery.proof 40 0
      ⟨o.forgery.statement, []⟩)).1
    ∃ (root : State) (T : List (Bytes × State)),
      (run H (genN tape C D)).1 = before ++ (rows ++ T) ∧
      LiteralTranscript.erase (MS D o.forgery.stored H o.forgery.statement o.forgery.proof 0) =
        .initial root ∧
      (∀ i, i < 40 → ∀ m,
        LiteralTranscript.erase (MS D o.forgery.stored H o.forgery.statement o.forgery.proof i) =
          .payload m →
        PL D o.forgery.stored H o.forgery.statement o.forgery.proof i = m.val) ∧
      ∀ i a u, i < rows.length → (run H (genN tape C D)).1[before.length + i]? = some (a,u) →
        RowRead o.forgery.statement (run H (genN tape C D)).1 root
          (PL D o.forgery.stored H o.forgery.statement o.forgery.proof) (before.length + i) a u := by
  intro o before rows
  have hres := genN_result tape C D H
  have hlog := (run_experiment_full D H (gameN tape C)).1
  rw [genN_eq] at ha ⊢
  have hacc : (eval H (AspisR33.Decision.verifier D o.forgery.stored
      (AspisR33.dV_aspisR33 o.forgery.stored) o.forgery.statement o.forgery.proof)).2 = true := by
    have := hres
    rw [genN_eq] at this
    rw [this] at ha
    exact ha
  obtain ⟨root, T, h0, hV, hC, hR, hL, hP⟩ :=
    accepted_verifier_chained D o.forgery.stored H o.forgery.statement o.forgery.proof hacc before
  have shape := accepted_rowShape D o.forgery.stored H o.forgery.statement o.forgery.proof hacc
  obtain ⟨root', h0', hpl, _⟩ :=
    verifier_rows_chained D o.forgery.stored H o.forgery.statement o.forgery.proof shape
  have hroot : root' = root := by
    have := h0'.symm.trans h0
    injection this
  subst hroot
  refine ⟨root', T, ?_, h0, hpl, ?_⟩
  · rw [hlog]
    unfold verLog AspisR33.HitMass.verifier
    rw [hV]
  · intro i a u hi h
    have e : (run H (VisitTrace.experiment D AspisR33.dV_aspisR33 (gameN tape C))).1 =
        before ++ (eval H (AspisR33.Decision.verifier D o.forgery.stored
          (AspisR33.dV_aspisR33 o.forgery.stored) o.forgery.statement o.forgery.proof)).1 := by
      rw [hlog]; rfl
    rw [e] at h ⊢
    exact hP i a u hi h

#print axioms genN_result
#print axioms genN_forged_rows_chained_PL
end AspisRR.Round223
end
