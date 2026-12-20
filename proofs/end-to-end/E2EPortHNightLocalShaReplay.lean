import E2EPortHNightSettlementSource

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.MemoizedProgramLaw

/-- Replay from one reached read history. Agreement on the queries in this
history forces the same continuations and retains every ordered occurrence. -/
theorem eval_eq_of_reached {Q A B : Type} (source target : Q → A) (p : Program Q A B)
    (agree : ∀ q a, (q, a) ∈ (eval source p).1 → target q = a) :
    eval target p = eval source p := by
  induction p with
  | done result => rfl
  | ask q next ih =>
    have head := agree q (source q) (List.mem_cons_self ..)
    have tail := ih (source q) fun q' a member =>
      agree q' a (List.mem_cons_of_mem _ member)
    simp only [eval, head, tail]

/-- The pinned terminal and the shared-digest terminal agree at one reached
preparation if each exact SDK slice-list call gives the observed result.
The host for verification and for final return data is the oracle host on
both sides. Agreement is needed only for the calls this preparation reaches. -/
theorem TerminalCall.run_eq_sdk_of_reached {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (inputs : pair_forest.TerminalInputsV1)
    (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs))
    (agree : ∀ parts answer, (parts, answer) ∈ (eval (sharedDigest H)
      (prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial)).1 →
      sdkDigest parts = answer) :
    c.run dc lc H =
      terminalTrace32S (oracleSpec dc lc H) c.inst c.pool c.accounts c.data
        c.slot c.rent c.runtime c.host c.initial := by
  rw [← terminalWithDigest_sdk]
  unfold TerminalCall.run terminalWithDigest
  rw [loaded, bind_ok, bind_ok]
  exact congrArg (fun prep => Aeneas.Std.bind prep _) (congrArg Prod.snd
    (eval_eq_of_reached (sharedDigest H) sdkDigest _ agree).symm)

#print axioms eval_eq_of_reached
#print axioms TerminalCall.run_eq_sdk_of_reached

end AspisE2E.PortH.Night.Sha
