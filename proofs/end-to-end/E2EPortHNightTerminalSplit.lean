import E2EPortHNightSharedTerminal

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

structure TerminalCall (R : Type) where
  inst : processor.PoolCpiRuntimeV1 R
  pool : solana_pubkey.Pubkey
  accounts : Slice solana_account_info.AccountInfo
  data : Slice U8
  slot : U64
  rent : solana_rent.Rent
  runtime : R
  host : Unit
  initial : List (Entry32 R)

abbrev TerminalAnswer (R : Type) :=
  (core.result.Result Unit solana_program_error.ProgramError × R × Unit) × List (Entry32 R)

abbrev ShaHistory := List (Bytes × State)

def TerminalCall.run {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells)
    (H : Oracle) : Result (TerminalAnswer R) :=
  terminalWithDigest (sharedDigest H) (oracleSpec dc lc H) c.inst c.pool c.accounts c.data
    c.slot c.rent c.runtime c.host c.initial

def TerminalCall.preparation {R : Type} (c : TerminalCall R)
    (H : Oracle) (inputs : pair_forest.TerminalInputsV1) : ShaHistory :=
  (eval (sharedDigest H)
    (prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial)).1.map
      (fun row => (flatten row.1, H (flatten row.1)))

/-- Count the loaded preparation and verifier as two consecutive slices.
The requests in the first slice are the actual hashv arguments of the
instrumented Pool preparation, even when the outcome is an outer error. -/
theorem TerminalCall.split_program {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) :
    ∃ p : ReadProgram (TerminalAnswer R),
      (∀ H, (eval H p).2 = c.run dc lc H) ∧
      ∀ H,
        match (pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data).match with
        | .ok (.Ok inputs) =>
          ∃ verifier : ShaHistory, (eval H p).1 = c.preparation H inputs ++ verifier ∧
            (c.preparation H inputs).length ≤ 2 ∧ verifier.length ≤ 1585
        | _ => (eval H p).1 = [] := by
  let load := pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data
  rcases AspisE2E.PoolCostF.result_trichotomy load with ⟨r, loaded⟩ | ⟨e, loaded⟩ | loaded
  · cases r with
    | Err e =>
      refine ⟨.done (.ok ((.Err e, c.runtime, c.host), c.initial)), ?_, ?_⟩
      · intro H
        unfold TerminalCall.run terminalWithDigest
        change _ = (load >>= _)
        rw [loaded, bind_tc_eq, bind_ok]
        rfl
      · intro H
        change match load.match with
          | .ok (.Ok inputs) => _
          | _ => _
        rw [loaded]
        rfl
    | Ok inputs =>
      obtain ⟨k, p, verify, result, history, poolReads, _⟩ :=
        terminalLoaded_program dc lc c.inst c.pool c.accounts inputs c.slot c.rent
          c.runtime c.host c.initial
      refine ⟨p, ?_, ?_⟩
      · intro H
        unfold TerminalCall.run terminalWithDigest
        change _ = (load >>= _)
        rw [loaded, bind_tc_eq, bind_ok]
        exact (result H).1
      · intro H
        change match load.match with
          | .ok (.Ok inputs) => _
          | _ => _
        rw [loaded]
        let prep := prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial
        have prefixEq : (eval H (oracleProgram prep)).1 = c.preparation H inputs := poolReads H
        have prefixBound : (c.preparation H inputs).length ≤ 2 := by
          unfold TerminalCall.preparation
          rw [List.length_map]
          exact prepareTrace32Reads_count _ _ _ _ _ _ _ _
        rw [history H, readBind_eval]
        rcases hp : eval H (oracleProgram prep) with ⟨before, r⟩
        have hb : before = c.preparation H inputs := by
          rw [hp] at prefixEq
          exact prefixEq
        rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl
        · rcases hk : eval H (k a) with ⟨after, reply⟩
          refine ⟨after, ?_, prefixBound, ?_⟩
          · change before ++ (eval H (k a)).1 = c.preparation H inputs ++ after
            rw [hk, hb]
          · have b := (verify a H).2
            rw [hk] at b
            exact b
        · exact ⟨[], hb.trans (List.append_nil _).symm, prefixBound, Nat.zero_le _⟩
        · exact ⟨[], hb.trans (List.append_nil _).symm, prefixBound, Nat.zero_le _⟩
  · refine ⟨.done (.fail e), ?_, ?_⟩
    · intro H
      unfold TerminalCall.run terminalWithDigest
      change _ = (load >>= _)
      rw [loaded, bind_tc_eq, bind_fail]
      rfl
    · intro H
      change match load.match with
        | .ok (.Ok inputs) => _
        | _ => _
      rw [loaded]
      rfl
  · refine ⟨.done .div, ?_, ?_⟩
    · intro H
      unfold TerminalCall.run terminalWithDigest
      change _ = (load >>= _)
      rw [loaded, bind_tc_eq, bind_div]
      rfl
    · intro H
      change match load.match with
        | .ok (.Ok inputs) => _
        | _ => _
      rw [loaded]
      rfl

/-- Exact preparation reads, with an empty prefix if loading never reached
preparation. -/
def TerminalCall.poolHistory {R : Type} (c : TerminalCall R) (H : Oracle) : ShaHistory :=
  match (pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data).match with
  | .ok (.Ok inputs) => c.preparation H inputs
  | _ => []

def TerminalCall.program {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells) :
    ReadProgram (TerminalAnswer R) :=
  Classical.choose (c.split_program dc lc)

theorem TerminalCall.program_run {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) (H : Oracle) :
    (eval H (c.program dc lc)).2 = c.run dc lc H :=
  (Classical.choose_spec (c.split_program dc lc)).1 H

theorem TerminalCall.program_history {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) (H : Oracle) :
    ∃ verifier : ShaHistory, (eval H (c.program dc lc)).1 = c.poolHistory H ++ verifier ∧
      (c.poolHistory H).length ≤ 2 ∧ verifier.length ≤ 1585 := by
  have split := (Classical.choose_spec (c.split_program dc lc)).2 H
  change (match (pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data).match with
    | .ok (.Ok inputs) =>
      ∃ verifier : ShaHistory, (eval H (c.program dc lc)).1 = c.preparation H inputs ++ verifier ∧
        (c.preparation H inputs).length ≤ 2 ∧ verifier.length ≤ 1585
    | _ => (eval H (c.program dc lc)).1 = []) at split
  unfold TerminalCall.poolHistory
  cases status : (pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data).match with
  | ok inner =>
    cases inner with
    | Ok inputs => simpa only [status] using split
    | Err err =>
      rw [status] at split
      exact ⟨[], split, Nat.zero_le _, Nat.zero_le _⟩
  | vis effect next =>
    rw [status] at split
    exact ⟨[], split, Nat.zero_le _, Nat.zero_le _⟩
  | div =>
    rw [status] at split
    exact ⟨[], split, Nat.zero_le _, Nat.zero_le _⟩

#print axioms TerminalCall.split_program
#print axioms TerminalCall.program_run
#print axioms TerminalCall.program_history

end AspisE2E.PortH.Night.Sha
