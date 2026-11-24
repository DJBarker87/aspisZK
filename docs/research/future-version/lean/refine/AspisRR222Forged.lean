import AspisRR222Accept
import AspisRR193Classify

/-! Round 222, item 2 (first half): the forged transcript's row frames in the `N`-call experiment.

In `genN` the log is the earlier blocks (honest samplers and calls, adversary reads) followed by
the terminal verifier's log on the forged input `o.forgery` (`AspisRR.Round193.run_experiment_full`).
If the experiment's decision is accepted, the forged input has the shape `accepted_rowShape`
needs, so `accepted_verifier_chained` applies to the verifier's part of the log: every read of the
forged proof's rows, at its index in the whole log, is a step of a `ChainAt` chain over the WHOLE
log from the initial frame of the forged proof (public data `o.forgery.statement`, first root
`root`), or a squeeze at a challenge phase.  This gives the forged row frames as chains in the
same log as the honest calls' chains, which is what `AspisRR.Round220.frame_binding` compares.

Not done here: the classification of honest-origin first reads of these frames. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round222
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace AspisRR.Round191
open PVSim.Round23 PVSim.Round23.Provenance
open AspisR1.OraclePortStoredExperimentC4

/-- The experiment's output is the outcome of the game and the verifier's decision. -/
theorem genN_result {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (genN tape C D)).2.1 =
      ((run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1,
       (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
        (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
          (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1.forgery)).2) := by
  simp only [genN, VisitTrace.experiment, Round97.run_seq, Round155.run_lift, run]

/-- The `N`-call game before the terminal verifier. -/
def gameN {n : Nat} (tape : Nat → State) (C : CampN n) : Trace SRun Outcome :=
  VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
    (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial

theorem genN_eq {n : Nat} (tape : Nat → State) (C : CampN n) (D : LiteralByteProtocol.Decoder) :
    genN tape C D = VisitTrace.experiment D AspisR33.dV_aspisR33 (gameN tape C) := rfl

/-- ITEM 2, first half.  In `genN`, if the terminal decision accepts, the log is `before ++ V`
where `before` is the log of the game and `V` the verifier's log on the forged input, and every
read of the forged proof's rows, at its index in the whole log, is a step of a `ChainAt` chain over
the whole log (public data: the forged statement), or a squeeze at a challenge phase. -/
theorem genN_forged_rows_chained {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ha : ((run H (genN tape C D)).2.1).2 = true) :
    let o := (run H (gameN tape C)).2.1
    let before := (run H (gameN tape C)).1
    let rows := (eval H (AspisR33.rowsR33 (AspisR33.pr D) o.forgery.stored o.forgery.proof 40 0
      ⟨o.forgery.statement, []⟩)).1
    ∃ (root : State) (pl : Nat → Bytes) (T : List (Bytes × State)),
      (run H (genN tape C D)).1 = before ++ (rows ++ T) ∧
      LiteralTranscript.erase (MS D o.forgery.stored H o.forgery.statement o.forgery.proof 0) =
        .initial root ∧
      ∀ i a u, i < rows.length → (run H (genN tape C D)).1[before.length + i]? = some (a,u) →
        RowRead o.forgery.statement (run H (genN tape C D)).1 root pl (before.length + i) a u := by
  intro o before rows
  have hres := genN_result tape C D H
  have hlog := (Round193.run_experiment_full D H (gameN tape C)).1
  rw [genN_eq] at ha ⊢
  have hacc : (eval H (AspisR33.Decision.verifier D o.forgery.stored
      (AspisR33.dV_aspisR33 o.forgery.stored) o.forgery.statement o.forgery.proof)).2 = true := by
    have := hres
    rw [genN_eq] at this
    rw [this] at ha
    exact ha
  obtain ⟨root, T, h0, hV, hC, hR, hL, hP⟩ :=
    accepted_verifier_chained D o.forgery.stored H o.forgery.statement o.forgery.proof hacc before
  refine ⟨root, PL D o.forgery.stored H o.forgery.statement o.forgery.proof, T, ?_, h0, ?_⟩
  · rw [hlog]
    unfold Round193.verLog AspisR33.HitMass.verifier
    rw [hV]
  · intro i a u hi h
    have e : (run H (VisitTrace.experiment D AspisR33.dV_aspisR33 (gameN tape C))).1 =
        before ++ (eval H (AspisR33.Decision.verifier D o.forgery.stored
          (AspisR33.dV_aspisR33 o.forgery.stored) o.forgery.statement o.forgery.proof)).1 := by
      rw [hlog]; rfl
    rw [e] at h ⊢
    exact hP i a u hi h

#print axioms genN_result
#print axioms genN_forged_rows_chained
end AspisRR.Round222
end
