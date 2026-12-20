import E2EPortHG1Replay32

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS

set_option autoImplicit false
noncomputable section

variable {R : Type} {a b : TerminalSpec}

private theorem settle_same (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (plan : Option pair_forest.TerminalWithdrawalPlanV1) :
    Replay32 a b (settleTrace32 inst r accounts master start plan)
      (settleTrace32 inst r accounts master start plan) := by
  unfold settleTrace32
  cases plan with
  | none => apply Replay32.plain_same
  | some p =>
    cases p with
    | Spl _ => apply Replay32.lift_same
    | Native _ =>
      repeat' first
        | apply Replay32.plain_same
        | apply Replay32.emit_same
        | apply Replay32.bind
        | intro x

private theorem fee_same (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool) (plan : pair_forest.TerminalWithdrawalPlanV1) :
    Replay32 a b (feeTrace32 inst r accounts master start withdrawal plan)
      (feeTrace32 inst r accounts master start withdrawal plan) := by
  unfold feeTrace32
  cases plan with
  | Spl _ => apply Replay32.lift_same
  | Native _ =>
    cases withdrawal <;> dsimp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      repeat' first
        | apply Replay32.plain_same
        | apply Replay32.emit_same
        | apply Replay32.bind
        | intro x

/-- Return-data writes have no Entry32 record. Replay the successful write
with exactly the same bytes and state. The oracle target satisfies this
condition by definition. -/
theorem terminalTrace32S_replay (a b : TerminalSpec)
    (write : ∀ host bytes after, a.srd host bytes = .ok after → b.srd host bytes = .ok after)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r : R) (host : Unit) :
    Replay32 a b (terminalTrace32S a inst pool accounts data slot rent r host)
      (terminalTrace32S b inst pool accounts data slot rent r host) := by
  unfold terminalTrace32S
  refine Replay32.bind Replay32.plain_same ?_
  rintro (inputs | err)
  case Err => exact Replay32.plain_same
  dsimp only [prepareTrace32]
  refine Replay32.bind Replay32.lift_same ?_
  rintro ⟨prepared, r1⟩
  cases prepared with
  | Err _ => exact Replay32.plain_same
  | Ok p =>
    obtain ⟨layout, marker, withdrawal, fee, created⟩ := p
    dsimp only
    refine Replay32.bind (verifyTrace32S_replay _ _ _ _ _ _ _ _) ?_
    rintro ⟨verified, host1⟩
    cases verified with
    | Err _ => exact Replay32.plain_same
    | Ok verified =>
      dsimp only
      refine Replay32.bind Replay32.plain_same ?_
      intro ai
      refine Replay32.bind (settle_same _ _ _ _ _ _) ?_
      rintro ⟨settled, r2⟩
      cases settled with
      | Err _ => exact Replay32.plain_same
      | Ok _ =>
        cases fee
        case' some plan =>
          dsimp only
          refine Replay32.bind (fee_same _ _ _ _ _ _ _) ?_
          rintro ⟨paid, r3⟩
          refine Replay32.bind Replay32.plain_same ?_
          intro cf
          cases cf
          case Break => exact Replay32.bind Replay32.plain_same (fun _ => Replay32.plain_same)
        all_goals
          dsimp only [terminalWrites32]
          refine Replay32.bind Replay32.plain_same ?_
          intro image
          refine Replay32.bind Replay32.lift_same ?_
          intro written
          cases written with
          | Err _ => exact Replay32.plain_same
          | Ok _ =>
            exact Replay32.bind Replay32.plain_same (fun bytes =>
              Replay32.bind (Replay32.plain (write host1 bytes)) (fun _ => Replay32.plain_same))

/-- The target uses the world-H verifier and its return-data operation.
Only agreement on newly logged verifier replies is required by Replay32.run. -/
theorem terminalTrace32S_oracle (a : TerminalSpec)
    (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r : R) (host : Unit) :
    Replay32 a (oracleSpec dc lc H) (terminalTrace32S a inst pool accounts data slot rent r host)
      (terminalTrace32S (oracleSpec dc lc H) inst pool accounts data slot rent r host) :=
  terminalTrace32S_replay a _ (by intro s bytes after _; cases s; cases after; rfl)
    inst pool accounts data slot rent r host

#print axioms terminalTrace32S_replay
#print axioms terminalTrace32S_oracle
end
end AspisE2E.PortH.G1
