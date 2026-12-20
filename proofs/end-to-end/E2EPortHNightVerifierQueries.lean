import E2EPortHNightQueryFormVerifierC
import E2EPortHNightVerifierObservation

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisRefine
open AspisRefine.Payment AspisRefine.Stage2
open AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisE2E.PortH.Night.QueryForm

/-- Ordered queries and answers, including repeated requests. -/
def hcHistory {Q A R : Type} (H : Q → A) : HonestCall.Program Q A R → List (Q × A)
  | .done _ => []
  | .ask q next => (q, H q) :: hcHistory H (next (H q))

theorem hcHistory_map {Q A R S : Type} (H : Q → A) (f : R → S)
    (p : HonestCall.Program Q A R) :
    hcHistory H (hcMap f p) = hcHistory H p := by
  induction p with
  | done _ => rfl
  | ask q next ih => simp only [hcMap, hcHistory, ih]

theorem hcHistory_length {Q A R : Type} (H : Q → A) (p : HonestCall.Program Q A R) :
    (hcHistory H p).length = hcQueries H p := by
  induction p with
  | done _ => rfl
  | ask q next ih => simp only [hcHistory, hcQueries, List.length_cons, ih, Nat.add_comm]

/-- A Stage2 program computes the full observed outcome for every oracle.
Applying the CPI result adapter changes only its leaves. -/
theorem verifier_reply_program (dc : DataCells) (lc : LamportCells)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (c : EntryContext)
    (snapshot : paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (c.accounts, c.current_slot))
    (pid : c.program_id = ix.program_id) (data : c.data = ix.data.slice) :
    ∃ p : HonestCall.Program Bytes State
        (Result (core.result.Result Observation AspisX1.solana_program_error.ProgramError)),
      let reply := hcMap (observedReply ix.program_id) p
      (∀ H, hcEval H p = observed (dig H) c) ∧
      (∀ H, hcEval H reply = (oracleSpec dc lc H).vr.invoke_for_return_data_v1 () ix infos) ∧
      (∀ H, hcHistory H reply = hcHistory H p) ∧
      (∀ H, hcQueries H reply ≤ 1585) := by
  obtain ⟨p, evalP, bound⟩ := QueryForm.X1.observed_program c
  refine ⟨p, evalP, ?_, fun H => hcHistory_map H _ p, fun H => ?_⟩
  · intro H
    rw [hcEval_map, evalP, verifier_reply_observed, snapshot, bind_ok]
    cases c
    dsimp only at pid data
    subst_vars
    rfl
  · rw [hcQueries_map]
    exact bound H

/-- Attach the bounded reply program to the verifier indexed after the
terminal preparation prefix. The program is uniform in the oracle for
the fixed CPI arguments of this occurrence. -/
theorem terminalTrace32Reads_verifier_program {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime after : R)
    (host hostOut : Unit) (initial out : List (Entry32 R))
    (run : outcome sdkDigest (terminalTrace32Reads (oracleSpec dc lc H) inst
      pool accounts data slot rent runtime host initial) = .ok ((.Ok (), after, hostOut), out)) :
    ∃ inputs layout marker plan fee created runtime1 preparedLog ix infos ret,
      ∃ c : EntryContext, ∃ p : HonestCall.Program Bytes State
          (Result (core.result.Result Observation AspisX1.solana_program_error.ProgramError)),
      let reply := hcMap (observedReply ix.program_id) p
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      eval sdkDigest (prepareTrace32Reads inst pool accounts inputs rent runtime initial) =
        ((eval sdkDigest (terminalTrace32Reads (oracleSpec dc lc H) inst pool accounts data
            slot rent runtime host initial)).1,
          .ok ((.Ok (layout, marker, plan, fee, created), runtime1), preparedLog)) ∧
      out[preparedLog.length]? =
        some (.verifier (.invoke_for_return_data () () ix infos (.Ok (some (ix.program_id, ret))))) ∧
      c.program_id = ix.program_id ∧ c.data = ix.data.slice ∧
      paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (c.accounts, c.current_slot) ∧
      hcEval H reply = .ok (.Ok (some (ix.program_id, ret)), ()) ∧
      (∀ H', hcEval H' p = observed (dig H') c) ∧
      (∀ H', hcEval H' reply = (oracleSpec dc lc H').vr.invoke_for_return_data_v1 () ix infos) ∧
      (∀ H', hcHistory H' reply = hcHistory H' p) ∧
      (∀ H', hcQueries H' reply ≤ 1585) ∧
      (eval sdkDigest (terminalTrace32Reads (oracleSpec dc lc H) inst pool accounts data
        slot rent runtime host initial)).1.length + (hcHistory H reply).length ≤ 1587 := by
  obtain ⟨inputs, layout, marker, plan, fee, created, runtime1, prep, ix, infos, ret,
    owned, clock, o, loaded, prepared, indexed, snapshot, obs, _, copied⟩ :=
      terminalTrace32Reads_verifier_observed metas dc lc H inst pool accounts data slot rent
        runtime after host hostOut initial out run
  let c : EntryContext := ⟨ix.program_id, owned, ix.data.slice, clock⟩
  obtain ⟨p, evalP, evalR, hist, bound⟩ := verifier_reply_program dc lc ix infos c snapshot rfl rfl
  refine ⟨inputs, layout, marker, plan, fee, created, runtime1, prep, ix, infos, ret,
    c, p, loaded, prepared, indexed, rfl, rfl, snapshot, ?_, evalP, evalR, hist, bound, ?_⟩
  · rw [hcEval_map, evalP H, show observed (dig H) c = .ok (.Ok o) from obs]
    simp only [observedReply, mapStage, bind_ok, copied]
  · rw [hcHistory_length]
    have direct := terminalTrace32Reads_count sdkDigest (oracleSpec dc lc H) inst
      pool accounts data slot rent runtime host initial
    exact Nat.add_le_add direct (bound H)

#print axioms hcHistory_map
#print axioms hcHistory_length
#print axioms verifier_reply_program
#print axioms terminalTrace32Reads_verifier_program

end AspisE2E.PortH.Night.Sha
