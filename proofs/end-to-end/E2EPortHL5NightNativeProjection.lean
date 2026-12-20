import E2EPortHL5NightTerminalCount

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Night
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32

/-- The extended log retains verifier records verbatim, including their order. -/
def verifierProjection32 {R : Type} (log : List (Entry32 R)) : List (VerifierRecord Unit) :=
  log.filterMap fun e => match e with
    | .verifier call => some call
    | _ => none

theorem verifierProjection32_append {R : Type} (a b : List (Entry32 R)) :
    verifierProjection32 (a ++ b) = verifierProjection32 a ++ verifierProjection32 b :=
  List.filterMap_append

theorem verifierProjection32_map {R : Type} (log : List (Entry R)) :
    verifierProjection32 (log.map liftEntry30) = verifierProjection log := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [verifierProjection32, verifierProjection, List.map_cons,
      List.filterMap_cons, liftEntry30] at ih ⊢ <;> rw [ih]

theorem liftTrace30_projection {R A : Type} {t : Trace R A}
    {initial out : List (Entry32 R)} {a : A}
    (h : liftTrace30 t initial = .ok (a, out)) :
    ∃ log, t [] = .ok (a, log) ∧
      verifierProjection32 out = verifierProjection32 initial ++ verifierProjection log := by
  obtain ⟨log, ht, rfl⟩ := liftTrace30_inv t initial out a h
  exact ⟨log, ht, by rw [verifierProjection32_append, verifierProjection32_map]⟩

theorem liftTrace30_no_verifier {R A : Type} {t : Trace R A}
    {initial out : List (Entry32 R)} {a : A}
    (h : liftTrace30 t initial = .ok (a, out))
    (empty : ∀ log, t [] = .ok (a, log) → verifierProjection log = []) :
    verifierProjection32 out = verifierProjection32 initial := by
  obtain ⟨log, ht, eq⟩ := liftTrace30_projection h
  rw [eq, empty log ht, List.append_nil]

private theorem transfer_projection {R : Type} {fromAcc toAcc : solana_account_info.AccountInfo}
    {amount : U64} {initial out : List (Entry32 R)}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : transferLamports32 fromAcc toAcc amount initial = .ok (answer, out)) :
    verifierProjection32 out = verifierProjection32 initial := by
  unfold transferLamports32 emit32 at h
  obtain ⟨result, _, eq⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective eq
  rw [verifierProjection32_append]
  exact List.append_nil _

/-- Includes the recorded transfer returning a Pool error. -/
theorem settleTrace32_projection {R : Type} {inst : processor.PoolCpiRuntimeV1 R}
    {r next : R} {accounts : Slice solana_account_info.AccountInfo}
    {master : solana_account_info.AccountInfo} {start : Usize}
    {plan : Option pair_forest.TerminalWithdrawalPlanV1}
    {initial out : List (Entry32 R)} {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : settleTrace32 inst r accounts master start plan initial = .ok ((answer, next), out)) :
    verifierProjection32 out = verifierProjection32 initial := by
  rcases plan with _ | (_ | _)
  · simp only [settleTrace32, MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain32, bind_ok] at h
    cases Result.ok_injective h
    rfl
  · exact liftTrace30_no_verifier h fun _ ht => collectPool_projection ht
  · unfold settleTrace32 at h
    simp only [Bind.bind, StateT.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain32,
      Aeneas.Std.lift, Aeneas.Std.bind_assoc, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨_, _⟩, ht, h⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h
    exact transfer_projection ht

theorem feeTrace32_projection {R : Type} {inst : processor.PoolCpiRuntimeV1 R}
    {r next : R} {accounts : Slice solana_account_info.AccountInfo}
    {master : solana_account_info.AccountInfo} {start : Usize} {withdrawal : Bool}
    {plan : pair_forest.TerminalWithdrawalPlanV1}
    {initial out : List (Entry32 R)} {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : feeTrace32 inst r accounts master start withdrawal plan initial = .ok ((answer, next), out)) :
    verifierProjection32 out = verifierProjection32 initial := by
  cases plan with
  | Spl p => exact liftTrace30_no_verifier h fun _ ht => collectPool_projection ht
  | Native p =>
    unfold feeTrace32 at h
    cases withdrawal <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, StateT.bind, MonadLift.monadLift,
        liftM, MonadLiftT.monadLift, plain32, Aeneas.Std.lift, Aeneas.Std.bind_assoc, bind_ok] at h
    all_goals
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨⟨_, _⟩, ht, h⟩ := bind_ok_inv _ _ _ h
      cases Result.ok_injective h
      exact transfer_projection ht

#print axioms liftTrace30_projection
#print axioms settleTrace32_projection
#print axioms feeTrace32_projection

end AspisE2E.PortH.L5.Night
