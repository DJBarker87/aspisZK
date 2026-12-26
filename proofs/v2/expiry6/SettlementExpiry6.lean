import f10.Processor
import PoolExpiry6

/-!
# V2-PIN-6: an accepted Pool entrypoint run on an ASQ2 instruction carries a non-expired statement

`PoolExpiry6.lean` proves the statement for `process_pair_forest_terminal_w24`.  Here it is composed with
the exact dispatch theorem (`dispatch_pool_instruction_v1_exact`) and the entrypoint theorem
(`process_instruction_complete_dispatch`): if `processor.process_instruction` returns `Ok ()` on an
instruction whose prefix is `ASQ2`, the Clock sysvar read by the dispatch has a slot that does not exceed the
`expiry_slot` of the decoded payment statement.  `processAtW24`, the execution relation used by the
funds theorems, contains such a run for every spend.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace V2.Expiry6
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24 AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds3.WholeDispatch24 V2.Funds5 V2.Funds10

/-- The statement of the ASQ2 instruction `ix` is not expired at the slot of the Clock sysvar read of the
entrypoint. -/
def NotExpired (ix : Slice U8) : Prop :=
  ∃ (clock : solana_clock.Clock) (n : Usize) (reqBytes : Slice U8) (req : PairForestTerminalRequest24)
    (expiry : U32),
    AspisV2Pool.solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock) ∧
    aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok n ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      ix { «end» := n } = .ok reqBytes ∧
    PairForestTerminalRequest24.decode reqBytes = .ok (.Ok req) ∧
    PaymentPublic24.expiry_slot req.payment = .ok expiry ∧
    clock.slot.val ≤ expiry.val

/-- **Settlement implies non-expiry.** If the Pool entrypoint accepts an `ASQ2` instruction, the clock slot
it read is at most the `expiry_slot` of the payment statement in the instruction. -/
theorem process_instruction_asq2_not_expired {p : PK} {a : Slice AI} {ix : Slice U8}
    (top : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .asq2) : NotExpired ix := by
  obtain ⟨_, length, dispatched⟩ := process_instruction_complete_dispatch _ _ _ top
  have route := dispatch_pool_instruction_v1_exact _ _ _ length dispatched
  rw [magic] at route
  obtain ⟨clk, rent, u, hclk, _, hterm⟩ := route
  obtain ⟨n, reqBytes, req, expiry, hn, hrb, hdec, hexp, hle⟩ := terminal_accepted_not_expired _ hterm
  exact ⟨clk, n, reqBytes, req, expiry, hclk, hn, hrb, hdec, hexp, hle⟩

/-- The execution relation of the funds theorems (`processAtW24`) records an entrypoint run; whenever that run is
an `ASQ2` spend its statement is not expired. -/
theorem processAtW24_spend_not_expired {p : PK} {v : Vault} {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    {s t : PhysicalAccountState24} {e : Event} (run : processAtW24 p v cb cl s t e) :
    ∃ (a : Slice AI) (ix : Slice U8), processor.process_instruction p a ix = .ok (.Ok ()) ∧
      (classifyPoolMagic ix = .asq2 → NotExpired ix) := by
  obtain ⟨a, ix, top, _, _⟩ := run
  exact ⟨a, ix, top, process_instruction_asq2_not_expired top⟩

#print axioms terminal_accepted_not_expired
#print axioms terminal_expired_error
#print axioms process_instruction_asq2_not_expired
#print axioms processAtW24_spend_not_expired
end V2.Expiry6
