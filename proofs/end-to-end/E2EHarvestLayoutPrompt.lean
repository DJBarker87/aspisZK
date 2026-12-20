import E2EHarvestLayoutReads
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.Night.Sha
open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep


open AspisRefine.Payment AspisRefine.Pool.Combined32
open AspisE2E.PortH.G1.ReplyCut AspisV8R19.OracleProgramOps

private theorem lift_ok {α β : Type} (digest : Parts → Result DigestBytes)
    (r : Result α) (k : α → Trace β) (b : β)
    (run : outcome digest (Trace.bind (Trace.lift r) k) = .ok b) :
    ∃ a, r = .ok a ∧ outcome digest (k a) = .ok b := by
  rw [outcome_bind, outcome_lift] at run
  exact AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run

theorem prepared_layout (H : Oracle) (c : TerminalCall Unit)
    (inputs : pair_forest.TerminalInputsV1) (ready : TerminalPrepared Unit)
    (run : outcome (sharedDigest H)
      (prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial) = .ok ready)
    (ok : ∀ e, ready.1.1 ≠ .Err e) : ∃ layout, Placed c inputs layout := by
  rw [prepareTrace32Reads, outcome_bind] at run
  obtain ⟨⟨status, after, calls⟩, first, last⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  rw [outcome_lift] at last
  have same : status = ready.1.1 := congrArg (fun x : TerminalPrepared Unit => x.1.1)
    (Result.ok_injective last)
  unfold prepareTerminal at first
  obtain ⟨_,_,h⟩ := lift_ok _ _ _ _ first
  obtain ⟨native,identity,h⟩ := lift_ok _ _ _ _ h
  obtain ⟨res,planned,h⟩ := lift_ok _ _ _ _ h
  cases res with
  | Ok layout => exact ⟨layout,native,identity,planned⟩
  | Err e =>
    obtain ⟨cf,branch,h⟩ := lift_ok _ _ _ _ h
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
    subst cf
    obtain ⟨err,residual,last⟩ := lift_ok _ _ _ _ h
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at residual
    subst err
    have bad : status = .Err e := (congrArg Prod.fst (Result.ok_injective last)).symm
    exact absurd (same.symm.trans bad) (ok e)

private def chosen (dc : DataCells) (lc : LamportCells) (c : TerminalCall Unit)
    (inputs : pair_forest.TerminalInputsV1) (ready : TerminalPrepared Unit) :=
  Classical.choose (verifyPrepared_canonical_cut dc lc c.pool c.accounts inputs c.slot c.host ready)

theorem prompt_requires_layout (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (c : TerminalCall Unit) (inputs : pair_forest.TerminalInputsV1)
    (present : (eval H (loadedPoolCut c dc lc inputs)).2.context ≠ none) :
    ∃ layout, Placed c inputs layout := by
  simp only [loadedPoolCut, eval_bind, eval, oracleProgram_eval] at present
  generalize eq : (eval (fun parts => Result.ok (bytesOf (H (flatten parts))))
    (prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial)).2 = r at present
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨ready,run⟩ | ⟨e,run⟩ | run
  · rw [run] at present
    change ((fromVerifierCut dc lc (chosen dc lc c inputs ready)).after
      (finishPreparedTerminal c.inst c.accounts inputs ready)).context ≠ none at present
    rw [FeedbackCut.context_after] at present
    apply prepared_layout H c inputs ready (eq.trans run)
    intro err rejected
    cases cut : chosen dc lc c inputs ready with
    | stop result => rw [cut] at present; exact present rfl
    | call ix infos k =>
      have done : verifyPrepared dc lc c.pool c.accounts inputs c.slot c.host ready H =
          .ok ((.Err err,ready.1.2,c.host),ready.2) := by rw [verifyPrepared, rejected]
      obtain ⟨_,_,_,eq,_⟩ :=
        (Classical.choose_spec (verifyPrepared_canonical_cut dc lc c.pool c.accounts inputs
          c.slot c.host ready)).2.1 ix infos k H _ _ cut done
      have len := congrArg List.length eq
      simp only [List.length_append,List.length_cons,List.length_nil] at len
      omega
  · rw [run] at present
    exact absurd rfl present
  · rw [run] at present
    exact absurd rfl present

#print axioms prepared_layout
#print axioms prompt_requires_layout
end AspisE2E.PortH.Night.Sha
