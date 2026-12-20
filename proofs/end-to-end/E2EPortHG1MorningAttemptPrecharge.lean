import E2EPortHG1MorningLoaderPrefix

/-! Bill each occurrence in the existing physical Pool preorder. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.AttemptPrecharge

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisE2E.OracleRow AspisE2E.PoolCostF AspisE2E.PoolCostF.PortS
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.G1.DepositOccurrences
open AspisE2E.PortH.G1.SourcePoolSteps AspisContracts.CoreSliceIteratorModel

/-- Use the measured charge on a returning counted result. When the
counter disappears, reserve the per-attempt budget. -/
def reserveCharge (counted : Result (Except Error PoolAnswer × Nat)) : Nat :=
  match counted.match with
  | .ok (_, charge) => charge
  | _ => 64

theorem retained_charge_le_reserve (outcome : Result PoolAnswer) (charge : Nat)
    (budget : charge ≤ 64) : charge ≤ reserveCharge (outc outcome charge) := by
  rcases result_trichotomy outcome with ⟨answer, rfl⟩ | ⟨err, rfl⟩ | rfl
  · simp only [outc_ok, reserveCharge, Result.match.ok, Nat.le_refl]
  · simp only [outc_fail, reserveCharge, Result.match.ok, Nat.le_refl]
  · simpa only [outc_div, reserveCharge, Result.match.div] using budget

private theorem reserveCharge_le (outcome : Result PoolAnswer) (charge : Nat)
    (budget : charge ≤ 64) : reserveCharge (outc outcome charge) ≤ 64 := by
  rcases result_trichotomy outcome with ⟨answer, rfl⟩ | ⟨err, rfl⟩ | rfl
  · simpa only [outc_ok, reserveCharge, Result.match.ok] using budget
  · simpa only [outc_fail, reserveCharge, Result.match.ok] using budget
  · simp only [outc_div, reserveCharge, Result.match.div, Nat.le_refl]

def callCharge (sp : TerminalSpec) (env : InvocationSyscalls7) : Execution21 → Nat
  | .call ix infos _ _ _ _ _ =>
      reserveCharge (processCountedAt sp env ix.program_id infos ix.data.slice 0)
  | _ => 0

theorem callCharge_le (sp : TerminalSpec) (env : InvocationSyscalls7)
    (view : FieldView2) (proj : FieldProjection2 view) (occurrence : Execution21) :
    callCharge sp env occurrence ≤ 64 := by
  cases occurrence with
  | atom => exact Nat.zero_le _
  | seq => exact Nat.zero_le _
  | call ix infos sg before after success body =>
      obtain ⟨charge, limit, matching⟩ :=
        processCountedAt_sim sp env view proj ix.program_id infos ix.data.slice 0
      change reserveCharge (processCountedAt sp env ix.program_id infos ix.data.slice 0) ≤ 64
      rw [matching]
      exact reserveCharge_le _ _ (by omega)

/-- Retained source reports can be billed at their actual completed charge
against the reservation for the same occurrence. -/
theorem reported_callCharge (sp : TerminalSpec) (env : InvocationSyscalls7)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (success : Bool) (body : Execution21) (report : DispatchPrefixReport)
    (run : processCountedAt sp env ix.program_id infos ix.data.slice 0 = outc report.outcome report.charge)
    (bound : report.charge ≤ 64) :
    report.charge ≤ callCharge sp env (.call ix infos sg before after success body) := by
  change report.charge ≤ reserveCharge (processCountedAt sp env ix.program_id infos ix.data.slice 0)
  rw [run]
  exact retained_charge_le_reserve report.outcome report.charge bound

/-- Same-occurrence cost for every returned row, including program rejection. -/
theorem returned_callCharge (sp : TerminalSpec) (view : FieldView2) (proj : FieldProjection2 view)
    (row : ReturnedPool sp) (sg : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (success : Bool) (body : Execution21) :
    callCharge sp row.env (.call row.instruction row.infos sg before after success body) =
      invocationCount sp row.env row.submission := by
  have run := (invocationCount_of_trace sp row.env view proj row.submission row.answer row.log row.run).1
  unfold ReturnedPool.submission at run
  change reserveCharge (processCountedAt sp row.env row.instruction.program_id row.infos
    row.instruction.data.slice 0) = invocationCount sp row.env row.submission
  rw [run]
  rfl

/-- Add one source reservation for each observed Pool occurrence. Indexing
environments by the preorder position retains repeated equal calls. -/
def physicalPrecharge (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7) (own : Nat) : Nat :=
  own + ∑ i, callCharge sp (env i) (observedPoolAttempts pool ts)[i.val]

theorem physicalPrecharge_le (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7)
    (chunks : poolChunksM31_12) (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (attemptBound : (observedPoolAttempts pool ts).length ≤ K) :
    physicalPrecharge sp pool ts env own ≤ Q_P + 64 * K := by
  obtain ⟨view, proj, _⟩ := full_implies_eight2 chunks
  have each : (∑ i, callCharge sp (env i) (observedPoolAttempts pool ts)[i.val]) ≤
      ∑ _i : Fin (observedPoolAttempts pool ts).length, 64 :=
    Finset.sum_le_sum fun i _ => callCharge_le sp (env i) view proj _
  have slots : (∑ _i : Fin (observedPoolAttempts pool ts).length, 64) =
      64 * (observedPoolAttempts pool ts).length := by simp [Nat.mul_comm]
  rw [slots] at each
  exact Nat.add_le_add ownBound (each.trans (Nat.mul_le_mul_left 64 attemptBound))

#print axioms reported_callCharge
#print axioms returned_callCharge
#print axioms physicalPrecharge_le

end AspisE2E.PortH.G1.AttemptPrecharge
