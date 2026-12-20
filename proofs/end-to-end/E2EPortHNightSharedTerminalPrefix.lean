import E2EPortHNightSharedPrepareVerify

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Payment
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.MemoizedProgramLaw

private abbrev Prepared (R : Type) :=
  (core.result.Result (pair_forest.PairForestSpendLayoutV1 ×
    nullifier.PlannedPairForestNullifierMarkerV1 × Option pair_forest.TerminalWithdrawalPlanV1 ×
    Option pair_forest.TerminalWithdrawalPlanV1 × Option Usize)
    solana_program_error.ProgramError × R) × List (Entry32 R)

private abbrev Verified (R : Type) :=
  (core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError × R × Unit) ×
    List (Entry32 R)

def sharedDigest (H : Oracle) (parts : Parts) : Result DigestBytes :=
  .ok (bytesOf (H (flatten parts)))

/-- Continue after the actual preparation result and its CPI log. In the
error case the prepared runtime and log are returned without verification. -/
def verifyPrepared {R : Type} (dc : DataCells) (lc : LamportCells) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (slot : U64) (host : Unit) (prepared : Prepared R) (H : Oracle) : Result (Verified R) :=
  match prepared.1.1 with
  | .Err err => .ok ((.Err err, prepared.1.2, host), prepared.2)
  | .Ok (layout, _, _, _, _) => do
    let ((answer, hostOut), log) ← verifyTrace32S (oracleSpec dc lc H) pool accounts inputs
      layout slot host prepared.2
    .ok ((answer, prepared.1.2, hostOut), log)

private theorem verifyPrepared_reads {R : Type} (dc : DataCells) (lc : LamportCells)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (slot : U64) (host : Unit) (prepared : Prepared R) :
    ∃ p : ReadProgram (Verified R),
      Realizes p 1585 (verifyPrepared dc lc pool accounts inputs slot host prepared) ∧
      (∀ err, prepared.1.1 = .Err err → ∀ H, (eval H p).1 = []) := by
  unfold verifyPrepared
  split
  · rename_i err _
    exact ⟨.done (.ok ((.Err err, prepared.1.2, host), prepared.2)),
      fun _ => ⟨rfl, Nat.zero_le _⟩, fun _ _ _ => rfl⟩
  · rename_i layout _ _ _ _ accepted
    obtain ⟨p, hp⟩ := hasReads_after
      (fun ((answer, hostOut), log) => (Result.ok ((answer, prepared.1.2, hostOut), log) : Result (Verified R)))
      (verifyTrace32_program dc lc pool accounts inputs layout slot host prepared.2)
    refine ⟨p, hp, ?_⟩
    intro err rejected
    rw [accepted] at rejected
    cases rejected

/-- One causal program for the real preparation trace followed by its
actual verifier path, interpreting both sets of explicit SHA requests in
one world. A failed preparation keeps its exact reads and makes no Stage2
reads. The private verifier reads remain a separate suffix. -/
theorem prepareVerify_program {R : Type} (dc : DataCells) (lc : LamportCells)
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R) (host : Unit) (initial : List (Entry32 R)) :
    let prep := prepareTrace32Reads inst pool accounts inputs rent runtime initial
    ∃ k : Prepared R → ReadProgram (Verified R),
      (∀ a, Realizes (k a) 1585 (verifyPrepared dc lc pool accounts inputs slot host a)) ∧
      Realizes (readBind (oracleProgram prep) k) 1587 (fun H => do
        let a ← outcome (sharedDigest H) prep
        verifyPrepared dc lc pool accounts inputs slot host a H) ∧
      (∀ H, (eval H (oracleProgram prep)).1 =
        (eval (sharedDigest H) prep).1.map (fun row => (flatten row.1, H (flatten row.1)))) ∧
      (∀ a err, a.1.1 = .Err err → ∀ H, (eval H (k a)).1 = []) := by
  intro prep
  let tails := verifyPrepared_reads (R := R) dc lc pool accounts inputs slot host
  let k := fun a => Classical.choose (tails a)
  have tail a := (Classical.choose_spec (tails a)).1
  have head : Realizes (oracleProgram prep) 2 (fun H => outcome (sharedDigest H) prep) := by
    intro H
    rw [oracleProgram_eval]
    refine ⟨rfl, ?_⟩
    rw [List.length_map]
    exact prepareTrace32Reads_count (sharedDigest H) inst pool accounts inputs rent runtime initial
  exact ⟨k, tail, realizes_bind head tail,
    fun H => congrArg Prod.fst (oracleProgram_eval prep H),
    fun a => (Classical.choose_spec (tails a)).2⟩

#print axioms prepareVerify_program

end AspisE2E.PortH.Night.Sha
