import E2EPortHNightCanonicalVerify
import E2EPortHG1Replay32

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- If the exact cut reaches a CPI and verification returns, the cut's
arguments must be those of the unique returned record. Changing only the
claimed cut to divergence would otherwise preserve the returned trace by
the existing replay theorem. -/
theorem verifyTrace32_cut_call_indexed {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (v after : Unit) (before out : List (Entry32 R))
    (answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (next : Reply →
      Result ((core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError × Unit) ×
        List (Entry32 R)))
    (implements : ∀ host,
      (VerifierCut.call ix infos next).run host =
        verifyTrace32S { oracleSpec dc lc H with vr := host } pool accounts inputs layout slot v before)
    (run : verifyTrace32S (oracleSpec dc lc H) pool accounts inputs layout slot v before =
      .ok ((answer, after), out)) :
    ∃ ret owned clock,
      out = before ++ [.verifier (.invoke_for_return_data () () ix infos ret)] ∧
      out[before.length]? = some (.verifier (.invoke_for_return_data () () ix infos ret)) ∧
      paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
      observedReply ix.program_id (eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)).2 =
        .ok (ret, ()) := by
  classical
  let alt : VerifierHost := ⟨fun u i a =>
    if (i, a) = (ix, infos) then .div else (oracleSpec dc lc H).vr.invoke_for_return_data_v1 u i a⟩
  let source := oracleSpec dc lc H
  let dest : TerminalSpec := { source with vr := alt }
  have diverges : verifyTrace32S dest pool accounts inputs layout slot v before = .div := by
    rw [← implements alt]
    simp only [VerifierCut.run, alt, ↓reduceIte, bind_div]
  have excludes (segment : List (Entry32 R))
      (same : G1.ReplyOn32 source dest segment) (outEq : out = before ++ segment) : False := by
    have replay := G1.verifyTrace32S_replay (R := R) source dest pool accounts inputs layout slot v
    have returns := G1.Replay32.run replay same (outEq ▸ run)
    rw [diverges] at returns
    exact QueryForm.div_ne_ok _ returns
  rcases verifyTrace32_observed_delta dc lc H pool accounts inputs layout slot v after
    before out answer run with empty | ⟨i, a, ret, owned, clock, logEq, atLog, snapshot, observed⟩
  · exact False.elim (excludes [] (by simp [G1.ReplyOn32]) (by simpa using empty))
  · have argEq : (i, a) = (ix, infos) := by
      by_contra h
      apply excludes _ _ logEq
      intro i' a' ret' mem response
      simp only [List.mem_singleton] at mem
      cases mem
      simpa only [dest, alt, h, ↓reduceIte] using response
    cases Prod.mk.inj argEq with
    | intro ei ea =>
      subst i
      subst a
      exact ⟨ret, owned, clock, logEq, atLog, snapshot,
        by rw [(stage2Reads_spec H _).1]; exact observed⟩

/-- A host-independent stop in the exact cut can return only its
incoming log. Replaying the same stop with a diverging host rules out
every returned invocation. -/
theorem verifyTrace32_cut_stop_log {R : Type} (sp : TerminalSpec)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (host after : Unit) (before out : List (Entry32 R))
    (answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError)
    (implements : ∀ vr, verifyTrace32S { sp with vr := vr } pool accounts inputs layout slot host before =
      .ok ((answer, after), out)) :
    out = before := by
  let noReply : TerminalSpec := { sp with vr := ⟨fun _ _ _ => .div⟩ }
  exact verifyTrace32_no_returning_host noReply
    (fun _ _ ret => QueryForm.div_ne_ok (ret, ())) pool accounts inputs layout
    slot host after before out answer (implements noReply.vr)

#print axioms verifyTrace32_cut_stop_log
#print axioms verifyTrace32_cut_call_indexed

end AspisE2E.PortH.Night.Sha
