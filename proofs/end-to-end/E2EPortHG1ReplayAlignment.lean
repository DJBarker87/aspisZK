import E2EPortHG1ReplayReply
import E2EPortHM1Trace

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Combined32 AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisE2E.NativeJoin AspisE2E.OracleRow AspisE2E.CostK AspisE2E.Close
open AspisR1 OraclePortStoredExperimentC4 FS FS2 AspisBlitzRustCampW2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw

set_option autoImplicit false
noncomputable section

variable (dc : DataCells) (lc : LamportCells) (H : AspisRefine.Oracle)
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))

/-- Restrict a predicate to successful verifier replies observed on this
source run. In particular there is no obligation on uncalled inputs. -/
def OnReplies (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (P : VerifierAcceptance) : Prop :=
  ∀ ix infos ret, .verifier (.invoke_for_return_data () () ix infos (.Ok ret)) ∈ log →
    solanaSpec.vr.invoke_for_return_data_v1 () ix infos = .ok (.Ok ret, ()) →
    P ix infos ret

/-- The concrete form-6 instance suffices when available. The general SDK
boundary with an arbitrary invocation does not give this instance. -/
theorem onReplies_of_concrete_boundary (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response)) :
    OnReplies log (ConcreteVerifierAccepts dc lc) := by
  intro ix infos ret _ h
  rw [solanaSpec_boundary _ boundary () ix infos] at h
  obtain ⟨r, hr, he⟩ := bind_ok_inv _ _ _ h
  have heq : r = .Ok ret := (Prod.mk.inj (Result.ok_injective he)).1
  subst r
  exact verifierInvocation_accepts _ _ _ _ _ _ hr

/-- On a successful source execution with concrete attributed replies,
matching the full replies is equivalent to acceptance on the corresponding
world-H snapshots. No oracle-host Pool outcome occurs in the hypotheses. -/
theorem replyOn32_iff_snapshot
    (h : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log))
    (source : OnReplies log (ConcreteVerifierAccepts dc lc)) :
    ReplyOn32 solanaSpec (oracleSpec dc lc H) log ↔
    OnReplies log (fun ix infos _ => SnapshotAccepted dc lc H ix infos) := by
  constructor
  · intro agree ix infos ret hm ha
    exact (oracle_reply_iff dc lc H ix infos ret (source ix infos ret hm ha)).mp
      (agree ix infos _ hm ha)
  · intro accepted ix infos ans hm ha
    cases ans with
    | Err _ =>
      exact False.elim (M1.processTraceAt7S_cpiOk env pool accounts data log h _ hm)
    | Ok ret =>
      exact (oracle_reply_iff dc lc H ix infos ret (source ix infos ret hm ha)).mpr
        (accepted ix infos ret hm ha)

/-- Single-world specialization. The digest equation is only for this H. -/
theorem replyOn32_real
    (digest : AspisContracts.RuntimeSha256Value.digest H)
    (h : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log))
    (source : OnReplies log (ConcreteVerifierAccepts dc lc)) :
    ReplyOn32 solanaSpec (oracleSpec dc lc H) log := by
  apply (replyOn32_iff_snapshot dc lc H env pool accounts data log h source).mpr
  intro ix infos ret hm ha
  obtain ⟨owned, slot, bytes, _, hs, he, _⟩ := source ix infos ret hm ha
  exact ⟨owned, slot, bytes, hs, by rw [oracleVerifier_eq_stage2_owned_at_Hreal H digest]; exact he⟩

/-- An accepted submission must match all four context fields, including
the actual owned accounts and clock. Plain campaign membership is insufficient. -/
theorem replyOn32_of_campaign
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (h : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log))
    (source : OnReplies log (ConcreteVerifierAccepts dc lc))
    (accepted : OnReplies log (fun ix infos _ =>
      ∃ owned slot, paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, slot) ∧
        ∃ run ∈ campaignRunsV D d adv k H,
          run.context = ⟨ix.program_id, owned, ix.data.slice, slot⟩ ∧ run.reply = true)) :
    ReplyOn32 solanaSpec (oracleSpec dc lc H) log := by
  apply (replyOn32_iff_snapshot dc lc H env pool accounts data log h source).mpr
  intro ix infos ret hm ha
  obtain ⟨owned, slot, hs, run, hr, hc, yes⟩ := accepted ix infos ret hm ha
  apply snapshotAccepted_of_verdict dc lc H ix infos owned slot hs
  rw [← hc, ← campaignRunsV_reply D d adv k H run hr]
  exact yes

#print axioms onReplies_of_concrete_boundary
#print axioms replyOn32_iff_snapshot
#print axioms replyOn32_real
#print axioms replyOn32_of_campaign
end
end AspisE2E.PortH.G1
