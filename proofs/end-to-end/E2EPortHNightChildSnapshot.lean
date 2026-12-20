import E2EPortHNightChildIndex
import AspisAdapterSnapshot

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std Aeneas.Std.Result AspisRefine.Payment

def slotOfClock : core.result.Result AspisX1.solana_clock.Clock
    AspisX1.solana_program_error.ProgramError → SlotResult
  | .Ok c => .Ok c.slot
  | .Err e => .Err e

/-- Invert all seven literal snapshots in order and recover the exact clock
read. Snapshot success alone permits a deferred byte-read error. -/
theorem paymentOwnedEntry_indexed
    (accounts : Slice AspisX1.solana_account_info.AccountInfo)
    (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount) (slot : SlotResult)
    (run : paymentOwnedEntry accounts = .ok (owned, slot)) :
    (∃ clk, AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok clk ∧
      slot = slotOfClock clk) ∧
    ∀ i : Fin 7, ∃ raw copy lo hi,
      Slice.index_usize accounts (UScalar.ofNatCore i.val (by scalar_tac)) = .ok raw ∧
      Slice.index_usize owned (UScalar.ofNatCore i.val (by scalar_tac)) = .ok copy ∧
      AspisX1.r1_pool_adapter.owned.snapshot raw lo hi = .ok copy := by
  unfold paymentOwnedEntry at run
  obtain ⟨_, _, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨_, _, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨_, _, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨a0, ha0, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨o0, ho0, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨a1, ha1, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨o1, ho1, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨a2, ha2, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨o2, ho2, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨a3, ha3, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨_, _, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨o3, ho3, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨a4, ha4, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨o4, ho4, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨a5, ha5, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨o5, ho5, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨a6, ha6, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨o6, ho6, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨clk, hClk, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  obtain ⟨hOwned, hSlot⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨⟨clk, hClk, hSlot.symm⟩, ?_⟩
  rw [← hOwned]
  intro i
  fin_cases i
  · exact ⟨a0, o0, _, _, ha0, rfl, ho0⟩
  · exact ⟨a1, o1, _, _, ha1, rfl, ho1⟩
  · exact ⟨a2, o2, _, _, ha2, rfl, ho2⟩
  · exact ⟨a3, o3, _, _, ha3, rfl, ho3⟩
  · exact ⟨a4, o4, _, _, ha4, rfl, ho4⟩
  · exact ⟨a5, o5, _, _, ha5, rfl, ho5⟩
  · exact ⟨a6, o6, _, _, ha6, rfl, ho6⟩

theorem paymentOwnedEntry_slot
    (accounts : Slice AspisX1.solana_account_info.AccountInfo)
    (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount) (slot : SlotResult)
    (clock : core.result.Result AspisX1.solana_clock.Clock AspisX1.solana_program_error.ProgramError)
    (run : paymentOwnedEntry accounts = .ok (owned, slot))
    (clockRead : AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok clock) :
    slot = slotOfClock clock := by
  obtain ⟨actual, hActual, hSlot⟩ := (paymentOwnedEntry_indexed accounts owned slot run).1
  exact hSlot.trans (congrArg slotOfClock (Result.ok_injective (hActual.symm.trans clockRead)))

#print axioms paymentOwnedEntry_indexed
#print axioms paymentOwnedEntry_slot

end AspisE2E.PortH.Night.Sha
