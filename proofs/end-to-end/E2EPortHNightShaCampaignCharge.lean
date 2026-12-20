import E2EPortHNightShaCampaign

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open AspisRefine AspisRefine.Payment AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

def ShaFrame.verifierHistory {R : Type} (H : Oracle) (f : ShaFrame R) : ShaHistory :=
  f.syscalls.drop (f.call.poolHistory H).length

private theorem frame_charge {R : Type} (H : Oracle) (f : ShaFrame R)
    (split : ∃ v : ShaHistory, f.syscalls = f.call.poolHistory H ++ v ∧
      (f.call.poolHistory H).length ≤ 2 * f.call.isPool.toNat ∧ v.length ≤ 1585) :
    f.syscalls = f.call.poolHistory H ++ f.verifierHistory H ∧
      (f.call.poolHistory H).length ≤ 2 * f.call.isPool.toNat ∧
      (f.verifierHistory H).length ≤ 1585 * (if (f.verifierHistory H).isEmpty then 0 else 1) := by
  obtain ⟨v, h, p, b⟩ := split
  have tail : f.verifierHistory H = v := by
    rw [ShaFrame.verifierHistory, h, List.drop_left]
  refine ⟨tail ▸ h, p, ?_⟩
  rw [tail]
  cases v with
  | nil => decide
  | cons read rest => simpa only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.mul_one] using b

private theorem sum_charges {R : Type} (H : Oracle) (log : List (ShaFrame R))
    (rows : ∀ f ∈ log, f.syscalls = f.call.poolHistory H ++ f.verifierHistory H ∧
      (f.call.poolHistory H).length ≤ 2 * f.call.isPool.toNat ∧
      (f.verifierHistory H).length ≤ 1585 * (if (f.verifierHistory H).isEmpty then 0 else 1)) :
    let own := (log.map (fun f => f.own.length)).sum
    let pool := (log.map (fun f => (f.call.poolHistory H).length)).sum
    let verifier := (log.map (fun f => (f.verifierHistory H).length)).sum
    let kP := (log.map (fun f => f.call.isPool.toNat)).sum
    let kV := (log.map (fun f => if (f.verifierHistory H).isEmpty then 0 else 1)).sum
    (log.flatMap (fun f => f.own ++ f.syscalls)).length = own + pool + verifier ∧
      pool ≤ 2 * kP ∧ verifier ≤ 1585 * kV := by
  induction log with
  | nil => simp
  | cons f rest ih =>
    obtain ⟨cut, sdk, stage⟩ := rows f (List.mem_cons_self ..)
    obtain ⟨length, sdkTail, stageTail⟩ := ih (fun g h => rows g (List.mem_cons_of_mem f h))
    dsimp only at length sdkTail stageTail ⊢
    simp only [List.flatMap_cons, List.length_append, cut, List.map_cons, List.sum_cons,
      Nat.mul_add]
    exact ⟨by omega, Nat.add_le_add sdk sdkTail, Nat.add_le_add stage stageTail⟩

/-- Split the count of every issued SHA request. The verifier multiplier
uses the number of positions with nonempty verifier read suffixes. A
zero-read verifier invocation can still have a returned record. -/
theorem shaCampaign_exact_charge {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n : Nat) (state : S) (own : ShaHistory) :
    let run := eval H (shaCampaign dc lc select step n state own)
    let ownReads := (run.2.map (fun f => f.own.length)).sum
    let poolReads := (run.2.map (fun f => (f.call.poolHistory H).length)).sum
    let verifierReads := (run.2.map (fun f => (f.verifierHistory H).length)).sum
    let kP := (run.2.map (fun f => f.call.isPool.toNat)).sum
    let kV := (run.2.map (fun f => if (f.verifierHistory H).isEmpty then 0 else 1)).sum
    run.1.length = ownReads + poolReads + verifierReads ∧
      poolReads ≤ 2 * kP ∧ verifierReads ≤ 1585 * kV := by
  obtain ⟨_, history, rows⟩ := shaCampaign_trace dc lc select step H n state own
  dsimp only at history ⊢
  rw [history]
  exact sum_charges H _ fun f mem => frame_charge H f (rows f mem).2

#print axioms shaCampaign_exact_charge

end AspisE2E.PortH.Night.Sha
