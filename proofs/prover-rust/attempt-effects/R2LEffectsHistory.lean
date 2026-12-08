import R2LEffectsLedgerModelTrace

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- A partial-correctness predicate: fail and divergence have no invented return. -/
def EffectReturns {A : Type} (P : A → Prop) (out : Result A) : Prop :=
  ∀ value, out = ok value → P value

theorem effect_returns_ok {A : Type} (P : A → Prop) (a : A) (ha : P a) :
    EffectReturns P (ok a) := by
  intro value h
  exact Result.ok_injective h ▸ ha

theorem effect_returns_bind {A B : Type} (P : B → Prop) (out : Result A)
    (next : A → Result B) (h : ∀ a, out = ok a → EffectReturns P (next a)) :
    EffectReturns P (Aeneas.Std.bind out next) := by
  intro value returned
  obtain ⟨a,ha,hb⟩ := (effect_bind_ok_iff out next value).mp returned
  exact h a ha value hb

theorem effect_returns_bind_all {A B : Type} (P : B → Prop) (out : Result A)
    (next : A → Result B) (h : ∀ a, EffectReturns P (next a)) :
    EffectReturns P (Aeneas.Std.bind out next) :=
  effect_returns_bind P out next (fun a _ => h a)

/-- An exact sequential run of returning reservations. Each step includes raw
filesystem errors and its native classifier; n counts records, not successes. -/
inductive LedgerHistoryRun {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (initial : LedgerModelState F Err Kind) : Nat → LedgerModelState F Err Kind → Prop
  | nil : LedgerHistoryRun fs initial 0 initial
  | step {n state next digest nonce reserved} :
      LedgerHistoryRun fs initial n state →
      LedgerModelStep fs state digest nonce reserved next →
      LedgerHistoryRun fs initial (n+1) next

/-- At most budget reservations, with exact state continuity between them. -/
def LedgerProgress {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (initial final : LedgerModelState F Err Kind) (budget : Nat) : Prop :=
  ∃ n, n ≤ budget ∧ LedgerHistoryRun fs initial n final

theorem ledger_history_length {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (initial final : LedgerModelState F Err Kind) (n : Nat)
    (run : LedgerHistoryRun fs initial n final) :
    final.history.length = initial.history.length + n := by
  induction run with
  | nil => omega
  | @step n state next digest nonce reserved prior step ih =>
      obtain ⟨out,last,kind,_,_,_,rfl⟩ := step
      simp only [ledgerModelAfter,List.length_append,List.length_singleton]
      omega

theorem ledger_history_append {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (initial middle final : LedgerModelState F Err Kind) (n m : Nat)
    (first : LedgerHistoryRun fs initial n middle)
    (second : LedgerHistoryRun fs middle m final) :
    LedgerHistoryRun fs initial (n+m) final := by
  induction second with
  | nil => simpa only [Nat.add_zero] using first
  | step prior step ih => exact LedgerHistoryRun.step ih step

theorem ledger_progress_refl {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (initial : LedgerModelState F Err Kind) (budget : Nat) :
    LedgerProgress fs initial initial budget := ⟨0,Nat.zero_le _,.nil⟩

theorem ledger_progress_mono {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (initial final : LedgerModelState F Err Kind) {n m : Nat}
    (run : LedgerProgress fs initial final n) (bound : n ≤ m) :
    LedgerProgress fs initial final m := by
  obtain ⟨k,hk,h⟩ := run
  exact ⟨k,Nat.le_trans hk bound,h⟩

theorem ledger_progress_trans {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (initial middle final : LedgerModelState F Err Kind) {n m : Nat}
    (first : LedgerProgress fs initial middle n) (second : LedgerProgress fs middle final m) :
    LedgerProgress fs initial final (n+m) := by
  obtain ⟨a,ha,hfirst⟩ := first
  obtain ⟨b,hb,hsecond⟩ := second
  exact ⟨a+b,Nat.add_le_add ha hb,ledger_history_append fs initial middle final a b hfirst hsecond⟩

theorem ledger_callback_progress {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (initial : LedgerModelState F Err Kind) (digest nonce : Array U8 32#usize) :
    EffectReturns (fun pair => LedgerProgress fs initial pair.2 1)
      ((ledgerModelStore fs).reserve initial digest nonce) := by
  rintro ⟨reserved,next⟩ returned
  exact ⟨1,Nat.le_refl _,LedgerHistoryRun.step .nil
    ((ledger_model_return_iff fs initial digest nonce reserved next).mp returned)⟩

end PTOP.R2L
end
