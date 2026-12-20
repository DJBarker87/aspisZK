import E2EPortH1Chain

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32

private def verifierRecord {R : Type} : Entry32 R → Option (VerifierRecord Unit)
  | .verifier call => some call
  | _ => none

def verifierRecords {R : Type} (log : List (Entry32 R)) : List (VerifierRecord Unit) :=
  log.filterMap verifierRecord

/-- An appended suffix containing no verifier events. -/
def NoVerifierAppend {R : Type} (initial out : List (Entry32 R)) : Prop :=
  ∃ suffix, out = initial ++ suffix ∧ verifierRecords suffix = []

theorem NoVerifierAppend.trans {R : Type} {a b c : List (Entry32 R)}
    (first : NoVerifierAppend a b) (second : NoVerifierAppend b c) :
    NoVerifierAppend a c := by
  obtain ⟨p, rfl, hp⟩ := first
  obtain ⟨q, rfl, hq⟩ := second
  refine ⟨p ++ q, List.append_assoc _ _ _, ?_⟩
  unfold verifierRecords at hp hq ⊢
  rw [List.filterMap_append, hp, hq]
  rfl

theorem NoVerifierAppend.refl {R : Type} (log : List (Entry32 R)) : NoVerifierAppend log log :=
  ⟨[], (List.append_nil _).symm, rfl⟩

private theorem collect_pool_append {R A S : Type} {f : Result (A × (S × List (CallRecord R)))}
    {initial out : List (Entry32 R)} {answer : A} {after : S}
    (run : liftTrace30 (collect f Entry.pool) initial = .ok ((answer, after), out)) :
    NoVerifierAppend initial out := by
  obtain ⟨log, run30, outEq⟩ := liftTrace30_inv _ _ _ _ run
  obtain ⟨calls, result, logEq⟩ := collect_inv _ _ [] log answer after run30
  refine ⟨log.map liftEntry30, outEq, ?_⟩
  simp only [logEq, List.nil_append, verifierRecords]
  clear result logEq
  induction calls with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem prepareTrace32_noVerifierAppend {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime after : R)
    (initial out : List (Entry32 R)) (answer : _)
    (run : prepareTrace32 inst pool accounts inputs rent runtime initial = .ok ((answer, after), out)) :
    NoVerifierAppend initial out :=
  collect_pool_append run

theorem settleTrace32_noVerifierAppend {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime after : R) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (initial out : List (Entry32 R))
    (run : settleTrace32 inst runtime accounts master start plan initial = .ok ((.Ok (), after), out)) :
    NoVerifierAppend initial out := by
  cases plan with
  | none =>
    obtain ⟨_, rfl⟩ := settleTrace32_none_inv inst runtime after accounts master start initial out run
    exact NoVerifierAppend.refl _
  | some plan =>
    cases plan with
    | Spl _ => exact collect_pool_append run
    | Native plan =>
      obtain ⟨_, va, da, _, _, _, logEq⟩ :=
        settleTrace32_native_inv inst runtime after accounts master start plan initial out run
      exact ⟨[.TRANSFER_LAMPORTS va da plan.amount (.Ok ())], logEq, rfl⟩

theorem feeTrace32_noVerifierAppend {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime after : R) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize) (withdrawal : Bool)
    (plan : pair_forest.TerminalWithdrawalPlanV1) (initial out : List (Entry32 R))
    (run : feeTrace32 inst runtime accounts master start withdrawal plan initial = .ok ((.Ok (), after), out)) :
    NoVerifierAppend initial out := by
  cases plan with
  | Spl _ => exact collect_pool_append run
  | Native plan =>
    obtain ⟨_, va, pa, _, _, _, logEq⟩ :=
      feeTrace32_native_inv inst runtime after accounts master start withdrawal plan initial out run
    exact ⟨[.TRANSFER_LAMPORTS va pa plan.amount (.Ok ())], logEq, rfl⟩

theorem terminalWrites32_noVerifierAppend {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1) (inputs : pair_forest.TerminalInputsV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) (initial out : List (Entry32 R))
    (run : terminalWrites32 accounts layout inputs.lane verified image created initial =
      .ok (.Ok (), out)) :
    NoVerifierAppend initial out := by
  obtain ⟨log, run30, outEq⟩ := liftTrace30_inv _ _ _ _ run
  obtain ⟨writes, logEq, isWrite⟩ := terminalWrites_log accounts layout inputs.lane verified image created [] log run30
  refine ⟨writes.map liftEntry30, by simpa only [logEq, List.nil_append] using outEq, ?_⟩
  clear logEq
  induction writes with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at isWrite
    cases e <;> simp only [Entry.isWrite, Bool.false_eq_true, false_and] at isWrite
    exact ih isWrite.2

/-- Only the verifier record is added, and its index is the length of the
completed preparation log. An arbitrary earlier log is permitted. -/
theorem verifier_at_append {R : Type} {initial before out : List (Entry32 R)}
    (call : VerifierRecord Unit) (p : NoVerifierAppend initial before)
    (q : NoVerifierAppend (before ++ [.verifier call]) out) :
    out[before.length]? = some (.verifier call) ∧
      verifierRecords out = verifierRecords initial ++ [call] := by
  obtain ⟨s, rfl, hs⟩ := q
  constructor
  · rw [List.append_assoc, List.getElem?_append_right (by rfl), Nat.sub_self]
    rfl
  · obtain ⟨r, rfl, hr⟩ := p
    unfold verifierRecords at hs hr ⊢
    simp only [List.filterMap_append, List.filterMap_cons, verifierRecord,
      List.filterMap_nil, hs, hr, List.append_nil]

#print axioms prepareTrace32_noVerifierAppend
#print axioms settleTrace32_noVerifierAppend
#print axioms feeTrace32_noVerifierAppend
#print axioms terminalWrites32_noVerifierAppend
#print axioms verifier_at_append

end AspisE2E.PortH.Night.Sha
