import funds5.Outer

/-!
# V2-PIN-6: the Pool settles an ASQ2 payment only while the clock slot is at most `expiry_slot`

Source: `process_pair_forest_terminal_w24` of the V2-PIN-6 Pool translation (`AspisV2Pool/Funs.lean`,
`3083671b`).  The function decodes the request, validates the account inputs
(`decode_and_validate_inputs_w24`), reads `PaymentPublic24.expiry_slot`, widens it to 64 bits and
compares it with the clock slot passed in.  When the slot is larger it returns
`PoolV1ProgramError.PaymentExpired` (converted to `ProgramError`) with the runtime value unchanged.
Every layout, custody, marker, CPI and write call follows that comparison.

Two statements, both over an arbitrary runtime `R` and CPI interface `inst`:

* `terminal_accepted_not_expired`: if the call returns `Ok ()` then the request decodes, the statement
  carries an expiry slot `e`, and `slot ≤ e` (as natural numbers).
* `terminal_expired_error`: if the call reaches the comparison (request length, decode and input
  validation succeeded) and `e < slot`, the call returns `Err PaymentExpired` and the returned runtime is
  the input runtime.

No axiom, no `sorry`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace V2.Expiry6
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds5

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : Std.bind m f = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  replace h := (std_bind_eq_ok_iff _ _ _).mp h
  exact h

private theorem branch_eq {α ε : Type}
    {r : core.result.Result α ε}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = Result.ok cf) :
    (∃ a, r = .Ok a ∧ cf = .Continue a) ∨
    (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok a => left; exact ⟨a, rfl, (Result.ok_injective h).symm⟩
  | Err e => right; exact ⟨e, rfl, (Result.ok_injective h).symm⟩

private theorem map_err_ok_inv {α β γ F : Type}
    {inst : core.ops.function.FnOnce F β γ} {f : F}
    {r : core.result.Result α β} {a : α}
    (h : core.result.Result.map_err inst r f = .ok (.Ok a)) :
    r = .Ok a := by
  cases r with
  | Ok x =>
    unfold core.result.Result.map_err at h
    exact congrArg core.result.Result.Ok (core.result.Result.Ok.inj (Result.ok_injective h))
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, h2⟩ := bind_ok_inv h
    cases Result.ok_injective h2

private theorem from_residual_ne_ok {β γ ε : Type}
    (inst : core.convert.From γ ε) (e : ε) (b : β) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      β inst (core.result.Result.Err (T := Never) e) ≠ Result.ok (core.result.Result.Ok b) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨_, _, h2⟩ := bind_ok_inv h
  cases Result.ok_injective h2

private theorem from_residual_pair_ne_ok {β γ ε δ : Type}
    (inst : core.convert.From γ ε) (e : ε) (b : β) (s d : δ) :
    (do
      let res ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        β inst (core.result.Result.Err (T := Never) e)
      Result.ok (res, s)) ≠ Result.ok (core.result.Result.Ok b, d) := by
  intro h
  obtain ⟨res, h1, h2⟩ := bind_ok_inv h
  have hok : res = .Ok b := (Prod.mk.inj (Result.ok_injective h2)).1
  subst hok
  exact from_residual_ne_ok inst e b h1

/-- Widening a `u32` slot to `u64` preserves its value. -/
theorem u32_cast_u64_val (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx : x.val < 2 ^ 32 := by
    have h := x.hBounds
    exact h
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hx (by decide))

/-- An accepted terminal call (`Ok ()`) ran on a statement whose expiry slot is not below the clock slot. -/
theorem terminal_accepted_not_expired {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) {p : PK} {a : Slice AI} {ix : Slice U8} {slot : U64}
    {rent : solana_rent.Rent} {runtime runtime' : R}
    (h : process_pair_forest_terminal_w24 inst p a ix slot rent runtime = .ok (.Ok (), runtime')) :
    ∃ n reqBytes req expiry,
      aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok n ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        ix { «end» := n } = .ok reqBytes ∧
      PairForestTerminalRequest24.decode reqBytes = .ok (.Ok req) ∧
      PaymentPublic24.expiry_slot req.payment = .ok expiry ∧
      slot.val ≤ expiry.val := by
  unfold process_pair_forest_terminal_w24 at h
  dsimp only at h
  obtain ⟨n, hn, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · cases Result.ok_injective h
  obtain ⟨reqBytes, hrb, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨dec, hdec, h⟩ := bind_ok_inv h
  obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
  obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv h
  rcases branch_eq hcf1 with ⟨req, hreq1, rfl⟩ | ⟨e1, _, rfl⟩
  · rw [hreq1] at hr1
    have hreq := hdec.trans (congrArg Result.ok (map_err_ok_inv hr1))
    obtain ⟨r2, h2, h⟩ := bind_ok_inv h
    obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv h
    rcases branch_eq hcf2 with ⟨⟨master, lane⟩, h2ok, rfl⟩ | ⟨e2, _, rfl⟩
    · obtain ⟨e, he, h⟩ := bind_ok_inv h
      obtain ⟨e64, he64, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases Result.ok_injective h
      · rename_i hle
        have hwide : e64 = UScalar.cast .U64 e := (Result.ok_injective he64).symm
        subst hwide
        refine ⟨n, reqBytes, req, e, hn, hrb, hreq, he, ?_⟩
        have hle' : ¬ (UScalar.cast .U64 e).val < slot.val := hle
        rw [u32_cast_u64_val] at hle'
        omega
    · exact absurd h (from_residual_pair_ne_ok _ e2 _ _ _)
  · exact absurd h (from_residual_pair_ne_ok _ e1 _ _ _)

/-- A terminal call that reaches the expiry comparison with `expiry < slot` returns `PaymentExpired`
and leaves the runtime unchanged; nothing after the comparison runs. -/
theorem terminal_expired_error {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) {p : PK} {a : Slice AI} {ix : Slice U8} {slot : U64}
    {rent : solana_rent.Rent} {runtime : R}
    {n : Usize} {reqBytes hints : Slice U8} {b0 b1 b2 b3 : U8}
    {req : PairForestTerminalRequest24} {master lane} {expiry : U32}
    (hn : aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok n)
    (hlen : Slice.len ix = Usize.wrapping_add n W24_BUMP_HINTS_BYTES)
    (hrb : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        ix { «end» := n } = .ok reqBytes)
    (hh : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        ix { start := n } = .ok hints)
    (h0 : Slice.index_usize hints 0#usize = .ok b0)
    (h1 : Slice.index_usize hints 1#usize = .ok b1)
    (h2 : Slice.index_usize hints 2#usize = .ok b2)
    (h3 : Slice.index_usize hints 3#usize = .ok b3)
    (hdec : PairForestTerminalRequest24.decode reqBytes = .ok (.Ok req))
    (hin : decode_and_validate_inputs_w24 p a req = .ok (.Ok (master, lane)))
    (hexp : PaymentPublic24.expiry_slot req.payment = .ok expiry)
    (hlt : expiry.val < slot.val) :
    ∃ pe, core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
        error.PoolV1ProgramError.PaymentExpired = .ok pe ∧
      process_pair_forest_terminal_w24 inst p a ix slot rent runtime
        = .ok (core.result.Result.Err pe, runtime) := by
  have hge : slot > UScalar.cast .U64 expiry := by
    show (UScalar.cast .U64 expiry).val < slot.val
    rw [u32_cast_u64_val]; exact hlt
  obtain ⟨pe, hpe⟩ : ∃ pe, core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
        error.PoolV1ProgramError.PaymentExpired = .ok pe :=
    by
      simp only [core.convert.IntoFrom.into,
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError.from,
        error.pool_v1_program_error_code, bind_ok]
      first | exact ⟨_, rfl⟩ | simp
  refine ⟨pe, hpe, ?_⟩
  unfold process_pair_forest_terminal_w24
  dsimp only
  rw [hn, bind_ok, lift, bind_ok, ite_eq_right (by simp [hlen]), hrb, bind_ok, hh, bind_ok,
    h0, bind_ok, h1, bind_ok, h2, bind_ok, h3, bind_ok, hdec, bind_ok, core.result.Result.map_err]
  simp only [bind_ok, hin, hexp, lift, hge, ↓reduceIte, hpe, try_branch_ok]
  rfl

#print axioms terminal_accepted_not_expired
end V2.Expiry6
