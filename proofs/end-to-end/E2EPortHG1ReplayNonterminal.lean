import E2EPortHG1ReplayNoVerifier
import E2EPoolPoseidonBridge

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisE2E.OracleRow AspisE2E.NativeJoin

set_option autoImplicit false
noncomputable section

private theorem absent_map {R α : Type} {m : Trace R α} {v : α} {log : List (Entry R)}
    (hn : NoNewVerifier m) (h : m [] = .ok (v, log)) (c : VerifierRecord Unit) :
    .verifier c ∉ log.map liftEntry30 := by
  intro hc
  obtain ⟨e, he, hx⟩ := List.mem_map.mp hc
  cases e with
  | pool _ => cases hx
  | WRITE _ _ _ _ _ => cases hx
  | verifier x => exact List.not_mem_nil (hn _ _ _ h x he)

variable (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)

/-- On a successful Pool run every verifier record implies the terminal
magic tag. No hypothesis about a terminal loader error is required. -/
theorem verifier_record_requires_terminal (sp : TerminalSpec)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : processTraceAt7S sp env pool accounts data [] = .ok (.Ok (), log))
    (c : VerifierRecord Unit) (hc : .verifier c ∈ log) :
    data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8] := by
  cases processTraceAt7_casesS (sp := sp) env pool accounts data log h with
  | init _ _ _ ht he _ =>
    subst log
    exact False.elim (absent_map (initialize_no_verifier _ _ _ _ _ _) ht c hc)
  | checkpoint _ _ _ ht he _ =>
    subst log
    exact False.elim (absent_map (checkpoint_no_verifier _ _ _ _ _ _) ht c hc)
  | deposit _ _ _ ht he _ =>
    subst log
    exact False.elim (absent_map (deposit_no_verifier _ _ _ _ _ _) ht c hc)
  | terminal clock rent _ _ _ hp =>
    unfold processTerminalV at hp
    obtain ⟨⟨res, rt, host⟩, ht, he⟩ := bind_ok_inv _ _ _ hp
    have hres : res = .Ok () := (Prod.mk.inj (Result.ok_injective he)).1
    subst res
    obtain ⟨_, _, _, _, hLoad, _⟩ := terminal_entrypoint_verify_call _ sp.host
      pool accounts data clock.slot rent () rt () host ht
    exact AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hLoad

theorem replyOn32_nonterminal (a b : TerminalSpec)
    (tag : data.val.take 4 ≠ [65#u8, 83#u8, 81#u8, 56#u8])
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : processTraceAt7S a env pool accounts data [] = .ok (.Ok (), log)) :
    ReplyOn32 a b log := by
  intro ix infos ans hc
  exact False.elim (tag (verifier_record_requires_terminal env pool accounts data a log h _ hc))

/-- Source success alone suffices off the terminal tag at every H. -/
theorem procAtH_nonterminal
    (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (H : AspisRefine.Oracle)
    (tag : data.val.take 4 ≠ [65#u8, 83#u8, 81#u8, 56#u8])
    (source : processAt7 env pool accounts data = .ok (.Ok ())) :
    ProcAtH dc lc H env pool accounts data :=
  procAtH_of_solana dc lc H env pool accounts data source
    (replyOn32_nonterminal env pool accounts data solanaSpec _ tag)

#print axioms verifier_record_requires_terminal
#print axioms replyOn32_nonterminal
#print axioms procAtH_nonterminal
end
end AspisE2E.PortH.G1
