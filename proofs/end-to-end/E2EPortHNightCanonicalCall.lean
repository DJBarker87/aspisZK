import E2EPortHNightCanonicalTerminal
import E2EPortHNightShaCampaign

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Pool.Combined32
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

private def loadedProgram {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells)
    (inputs : pair_forest.TerminalInputsV1)
    (h : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)) :
    ReadProgram (TerminalAnswer R) :=
  Classical.choose (Classical.choose_spec (terminal_loaded_canonical_history c dc lc inputs h))

private theorem loadedProgram_history {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (inputs : pair_forest.TerminalInputsV1)
    (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)) :
    ∃ tail : ShaHistory,
      (eval H (loadedProgram c dc lc inputs loaded)).1 = c.preparation H inputs ++ tail ∧
      tail.length ≤ 1585 := by
  let prep := prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial
  let witness := terminal_loaded_canonical_history c dc lc inputs loaded
  let select := Classical.choose witness
  have hist := ((Classical.choose_spec (Classical.choose_spec witness)).2.1 H).1
  change (eval H (loadedProgram c dc lc inputs loaded)).1 =
    (eval H (readBind (oracleProgram prep) (fun a => (select a).reads dc lc))).1 at hist
  have pool := congrArg Prod.fst (oracleProgram_eval prep H)
  change (eval H (oracleProgram prep)).1 = c.preparation H inputs at pool
  rw [hist, readBind_eval]
  rcases ep : eval H (oracleProgram prep) with ⟨prefixReads, status⟩
  rw [ep] at pool
  rcases AspisE2E.PoolCostF.result_trichotomy status with ⟨a, rfl⟩ | ⟨err, rfl⟩ | rfl
  · exact ⟨(eval H ((select a).reads dc lc)).1, congrArg (· ++ _) pool,
      ((select a).reads_exact dc lc H).2.1⟩
  · exact ⟨[], pool.trans (List.append_nil _).symm, Nat.zero_le _⟩
  · exact ⟨[], pool.trans (List.append_nil _).symm, Nat.zero_le _⟩

/-- Interpretation of the terminal with the actual preparation read program
followed by its selected canonical verifier cut. Loading failures issue no SHA. -/
def TerminalCall.canonicalProgram {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) : ReadProgram (TerminalAnswer R) := by
  classical
  exact if h : ∃ inputs, pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs) then
    loadedProgram c dc lc (Classical.choose h) (Classical.choose_spec h)
  else
    .done (do
      let loaded ← pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data
      match loaded with
      | .Err err => .ok ((.Err err, c.runtime, c.host), c.initial)
      | .Ok _ => .div)

private theorem TerminalCall.canonicalProgram_loaded {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) (inputs : pair_forest.TerminalInputsV1)
    (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)) :
    c.canonicalProgram dc lc = loadedProgram c dc lc inputs loaded := by
  classical
  have existsLoaded : ∃ i, pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok i) :=
    ⟨inputs, loaded⟩
  rw [TerminalCall.canonicalProgram, dite_eq_left existsLoaded]
  have same : Classical.choose existsLoaded = inputs := by
    have eq := Result.ok_injective ((Classical.choose_spec existsLoaded).symm.trans loaded)
    cases eq
    rfl
  congr

theorem TerminalCall.canonicalProgram_spec {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) (H : Oracle) :
    (eval H (c.canonicalProgram dc lc)).2 = c.run dc lc H ∧
    ∃ verifier : ShaHistory, (eval H (c.canonicalProgram dc lc)).1 = c.poolHistory H ++ verifier ∧
      (c.poolHistory H).length ≤ 2 ∧ verifier.length ≤ 1585 := by
  classical
  let load := pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data
  rcases AspisE2E.PoolCostF.result_trichotomy load with ⟨status, loaded⟩ | ⟨err, loaded⟩ | loaded
  · cases status with
    | Ok inputs =>
      rw [c.canonicalProgram_loaded dc lc inputs loaded, TerminalCall.poolHistory]
      change _ ∧ ∃ verifier : ShaHistory,
        _ = (match load.match with
          | .ok (.Ok i) => c.preparation H i
          | _ => []) ++ verifier ∧
        (match load.match with
          | .ok (.Ok i) => c.preparation H i
          | _ => []).length ≤ 2 ∧ verifier.length ≤ 1585
      rw [loaded]
      have run := ((Classical.choose_spec (Classical.choose_spec
        (terminal_loaded_canonical_history c dc lc inputs loaded))).1 H).1
      obtain ⟨tail, eq, bound⟩ := loadedProgram_history c dc lc H inputs loaded
      refine ⟨run, tail, eq, ?_, bound⟩
      change (c.preparation H inputs).length ≤ 2
      unfold TerminalCall.preparation
      rw [List.length_map]
      exact prepareTrace32Reads_count _ _ _ _ _ _ _ _
    | Err err =>
      have absent : ¬ ∃ i, load = .ok (.Ok i) := by
        rintro ⟨i, h⟩
        cases Result.ok_injective (loaded.symm.trans h)
      unfold TerminalCall.canonicalProgram TerminalCall.poolHistory TerminalCall.run terminalWithDigest
      rw [dite_eq_right absent]
      dsimp only [load] at loaded
      simp only [loaded, bind_ok]
      exact ⟨rfl, [], rfl, Nat.zero_le _, Nat.zero_le _⟩
  · have absent : ¬ ∃ i, load = .ok (.Ok i) := by
      rintro ⟨i, h⟩
      exact QueryForm.fail_ne_ok _ _ (loaded.symm.trans h)
    unfold TerminalCall.canonicalProgram TerminalCall.poolHistory TerminalCall.run terminalWithDigest
    rw [dite_eq_right absent]
    dsimp only [load] at loaded
    simp only [loaded, bind_fail]
    exact ⟨rfl, [], rfl, Nat.zero_le _, Nat.zero_le _⟩
  · have absent : ¬ ∃ i, load = .ok (.Ok i) := by
      rintro ⟨i, h⟩
      exact QueryForm.div_ne_ok _ (loaded.symm.trans h)
    unfold TerminalCall.canonicalProgram TerminalCall.poolHistory TerminalCall.run terminalWithDigest
    rw [dite_eq_right absent]
    dsimp only [load] at loaded
    simp only [loaded, bind_div]
    exact ⟨rfl, [], rfl, Nat.zero_le _, Nat.zero_le _⟩

/-- The canonical programs for both supported call forms. -/
def ShaCall.canonicalProgram {R : Type} (dc : DataCells) (lc : LamportCells) :
    (c : ShaCall R) → Program Bytes State c.Answer
  | .terminal c => c.canonicalProgram dc lc
  | .direct ix infos => canonicalReplyReads dc lc ix infos

theorem ShaCall.canonicalProgram_spec {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (c : ShaCall R) :
    (eval H (c.canonicalProgram dc lc)).2 = c.run dc lc H ∧
    ∃ verifier : ShaHistory, (eval H (c.canonicalProgram dc lc)).1 = c.poolHistory H ++ verifier ∧
      (c.poolHistory H).length ≤ 2 * c.isPool.toNat ∧ verifier.length ≤ 1585 := by
  cases c with
  | terminal c =>
    exact c.canonicalProgram_spec dc lc H
  | direct ix infos =>
    have exactReply := canonicalReplyReads_exact dc lc ix infos H
    exact ⟨exactReply.1, _, rfl, Nat.le_refl _, exactReply.2.1⟩

/-- At a reached loaded cut, the charged verifier suffix is exactly the
ordered Stage2 history from the selected snapshot. -/
theorem TerminalCall.canonicalProgram_stage {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) (inputs : pair_forest.TerminalInputsV1)
    (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)) :
    let prep := prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial
    let select := Classical.choose (terminal_loaded_canonical_history c dc lc inputs loaded)
    ∀ H a ix infos next owned clock,
      outcome (sharedDigest H) prep = .ok a →
      select a = .call ix infos next →
      paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) →
      (eval H (c.canonicalProgram dc lc)).1.drop (c.poolHistory H).length =
        (eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)).1 := by
  intro prep select H a ix infos next owned clock ready atCut snapshot
  have stage := ((Classical.choose_spec (Classical.choose_spec
    (terminal_loaded_canonical_history c dc lc inputs loaded))).2.1 H).2
  rw [c.canonicalProgram_loaded dc lc inputs loaded]
  unfold TerminalCall.poolHistory
  rw [loaded]
  exact stage a ix infos next owned clock ready atCut snapshot

/-- A returned loaded terminal exposes the log of the very selector used
by its canonical program. The cut and snapshot do not need to be supplied. -/
theorem TerminalCall.canonicalProgram_loaded_returned {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) (inputs : pair_forest.TerminalInputsV1)
    (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)) :
    let prep := prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial
    let select := Classical.choose (terminal_loaded_canonical_history c dc lc inputs loaded)
    ∀ H (answer : TerminalAnswer R),
      (eval H (c.canonicalProgram dc lc)).2 = .ok answer →
      ∃ a, outcome (sharedDigest H) prep = .ok a ∧
        ReturnedCutLog H dc lc c.initial a.2 answer.2 (select a) := by
  intro prep select H answer run
  rw [c.canonicalProgram_loaded dc lc inputs loaded] at run
  exact (Classical.choose_spec (Classical.choose_spec
    (terminal_loaded_canonical_history c dc lc inputs loaded))).2.2 H answer.1 answer.2 run

/-- A direct attempt contributes a returned record exactly when its
snapshot and ABI adapter return. Rejected Stage2 verdicts have a record. -/
theorem direct_canonicalProgram_returned_iff {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (reply : Reply) :
    let run := eval H ((ShaCall.direct (R := R) ix infos).canonicalProgram dc lc)
    run.2 = .ok reply ↔
      ∃ owned clock,
        paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
        let stage := eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)
        run.1 = stage.1 ∧ observedReply ix.program_id stage.2 = .ok reply := by
  intro run
  have abi := canonicalReplyReads_exact dc lc ix infos H
  have value : run.2 = (ShaCall.direct (R := R) ix infos).run dc lc H := abi.1
  rw [value, ShaCall.run, verifier_reply_observed]
  constructor
  · intro returned
    obtain ⟨⟨owned, clock⟩, snapshot, response⟩ :=
      AspisE2E.PoolCostF.bind_ok_inv' _ _ _ returned
    have history := abi.2.2
    rw [snapshot] at history
    refine ⟨owned, clock, snapshot, history, ?_⟩
    rw [(stage2Reads_spec H _).1]
    exact response
  · rintro ⟨owned, clock, snapshot, _, returned⟩
    rw [snapshot, bind_ok]
    exact (congrArg (observedReply ix.program_id)
      (stage2Reads_spec H ⟨ix.program_id, owned, ix.data.slice, clock⟩).1).symm.trans returned

#print axioms TerminalCall.canonicalProgram_spec
#print axioms ShaCall.canonicalProgram_spec
#print axioms TerminalCall.canonicalProgram_stage
#print axioms TerminalCall.canonicalProgram_loaded_returned
#print axioms direct_canonicalProgram_returned_iff

end AspisE2E.PortH.Night.Sha
