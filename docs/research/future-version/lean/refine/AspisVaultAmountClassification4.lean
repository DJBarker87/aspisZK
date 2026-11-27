import AspisVaultConservationStatement4
import AspisVaultAmountAccounting3

/-! One successful-instruction classification. No receipt completeness, custody
exclusion, history conservation, deployment, NULLIFIER or double-spend proof. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
attribute [local instance] Classical.propDecidable

/-- Processor-prefix case, including arbitrary suffixes; decimals are only
required to be present, with validation left to successful execution. -/
theorem transfer_prefix4 (r : Receipt1) (source dest : solana_pubkey.Pubkey)
    (tag : r.1.data.slice.val.head? = some (3#u8))
    (length : 9 ≤ r.1.data.slice.val.length)
    (src : metaKey1 r.1 0 = some source)
    (dst : metaKey1 r.1 1 = some dest) :
    decodedFlow4 r = some (false,some source,dest,
      littleEndian1 ((r.1.data.slice.val.drop 1).take 8)) := by
  by_cases exactLength : r.1.data.slice.val.length = 9
  · simp [decodedFlow4, instructionOp3, decodedFlow1, tag, exactLength, src, dst]
  · have notShort : ¬ r.1.data.slice.val.length < 9 := by omega
    simp [decodedFlow4, instructionOp3, decodedFlow1, fallbackOp3, tag, exactLength, notShort, src, dst]

/-- Processor-prefix case, including arbitrary suffixes; decimals are only
required to be present, with validation left to successful execution. -/
theorem transferChecked_prefix4 (r : Receipt1) (source dest : solana_pubkey.Pubkey)
    (tag : r.1.data.slice.val.head? = some (12#u8))
    (length : 10 ≤ r.1.data.slice.val.length)
    (src : metaKey1 r.1 0 = some source)
    (dst : metaKey1 r.1 2 = some dest) :
    decodedFlow4 r = some (false,some source,dest,
      littleEndian1 ((r.1.data.slice.val.drop 1).take 8)) := by
  by_cases exactLength : r.1.data.slice.val.length = 10
  · simp [decodedFlow4, instructionOp3, decodedFlow1, tag, exactLength, src, dst]
  · have notShort : ¬ r.1.data.slice.val.length < 10 := by omega
    simp [decodedFlow4, instructionOp3, decodedFlow1, fallbackOp3, tag, exactLength, notShort, src, dst]

/-- Processor-prefix case, including arbitrary suffixes; decimals are only
required to be present, with validation left to successful execution. -/
theorem mint_prefix4 (r : Receipt1) (dest : solana_pubkey.Pubkey)
    (tag : r.1.data.slice.val.head? = some (7#u8))
    (length : 9 ≤ r.1.data.slice.val.length)
    (dst : metaKey1 r.1 1 = some dest) :
    decodedFlow4 r = some (true,none,dest,
      littleEndian1 ((r.1.data.slice.val.drop 1).take 8)) := by
  by_cases exactLength : r.1.data.slice.val.length = 9
  · simp [decodedFlow4, instructionOp3, decodedFlow1, tag, exactLength, dst]
  · have notShort : ¬ r.1.data.slice.val.length < 9 := by omega
    simp [decodedFlow4, instructionOp3, decodedFlow1, fallbackOp3, tag, exactLength, notShort, dst]

/-- Processor-prefix case, including arbitrary suffixes; decimals are only
required to be present, with validation left to successful execution. -/
theorem mintChecked_prefix4 (r : Receipt1) (dest : solana_pubkey.Pubkey)
    (tag : r.1.data.slice.val.head? = some (14#u8))
    (length : 10 ≤ r.1.data.slice.val.length)
    (dst : metaKey1 r.1 1 = some dest) :
    decodedFlow4 r = some (true,none,dest,
      littleEndian1 ((r.1.data.slice.val.drop 1).take 8)) := by
  by_cases exactLength : r.1.data.slice.val.length = 10
  · simp [decodedFlow4, instructionOp3, decodedFlow1, tag, exactLength, dst]
  · have notShort : ¬ r.1.data.slice.val.length < 10 := by omega
    simp [decodedFlow4, instructionOp3, decodedFlow1, fallbackOp3, tag, exactLength, notShort, dst]

/-- The residual contains ONLY debits: Burn at every ancestry and non-Pool
outgoing transfers. Close is numeric zero but remains explicit in RawEffect3. -/
def unmatchedDebit4 (pool key : solana_pubkey.Pubkey) (r : Receipt1) : AmountOp3 → Nat
  | .transfer source dest n =>
      if source ≠ dest ∧ source = key ∧ pool ∉ r.2 then n else 0
  | .burn source n => if source = key then n else 0
  | _ => 0

/-- No unmatched credit remains after the prefix correction. -/
theorem movement_accounting4 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
    (op : AmountOp3) (program : r.1.program_id = token)
    (decoded : instructionOp3 r = some op) :
    (movement3 key op).1 = (contribution4 pool token key r).1 +
      (contribution4 pool token key r).2.2 ∧
    (movement3 key op).2 = (contribution4 pool token key r).2.1 +
      unmatchedDebit4 pool key r op := by
  cases op <;>
    simp [decodedFlow4, contribution4, decoded, program, movement3, unmatchedDebit4]
  all_goals (split_ifs <;> simp_all <;> aesop)

inductive AmountClass4 where
  | D | W | U | unmatchedDebit
  deriving DecidableEq

/-- Source-defined class, independent of endpoint residuals. Positive distinct
transfers use the full ancestry. All MintTo credits are U. Burn, Close and
anything else are unmatchedDebit. Unchanged/zero/irrelevant cases are harmless
in that last branch; the principal theorem requires an actual observation change. -/
def classOf4 (pool key : solana_pubkey.Pubkey) (r : Receipt1) : AmountOp3 → AmountClass4
  | .transfer source dest n =>
      if source = dest ∨ n = 0 then .unmatchedDebit
      else if dest = key then (if pool ∈ r.2 then .D else .U)
      else if source = key ∧ pool ∈ r.2 then .W else .unmatchedDebit
  | .mint dest n => if dest = key ∧ n ≠ 0 then .U else .unmatchedDebit
  | _ => .unmatchedDebit

/-- Meaning of each class in the four-component one-instruction ledger.
The unmatched class retains destruction separately via RawEffect3. -/
def ClassLedger4 (c : AmountClass4) (d w u x : Nat) : Prop :=
  match c with
  | .D => 0 < d ∧ w = 0 ∧ u = 0 ∧ x = 0
  | .W => d = 0 ∧ 0 < w ∧ u = 0 ∧ x = 0
  | .U => d = 0 ∧ w = 0 ∧ 0 < u ∧ x = 0
  | .unmatchedDebit => d = 0 ∧ w = 0 ∧ u = 0

theorem class_ledger4 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
    (op : AmountOp3) (program : r.1.program_id = token)
    (decoded : instructionOp3 r = some op) :
    ClassLedger4 (classOf4 pool key r op)
      (contribution4 pool token key r).1 (contribution4 pool token key r).2.1
      (contribution4 pool token key r).2.2 (unmatchedDebit4 pool key r op) := by
  cases op <;>
    simp [classOf4, ClassLedger4, contribution4, decodedFlow4, decoded, program, unmatchedDebit4] <;>
    split_ifs <;> simp_all <;> omega

theorem class_unique4 (c : AmountClass4) (d w u x : Nat)
    (h : ClassLedger4 c d w u x) : ∃! k, ClassLedger4 k d w u x := by
  refine ⟨c,h,?_⟩
  intro k hk
  cases c <;> cases k <;> simp_all [ClassLedger4]

/-- Zero raw movement preserves the amount observation unless the selected
account is closed. This separates numeric zero from deletion. -/
theorem zero_movement_observation4 (op : AmountOp3) (key : solana_pubkey.Pubkey)
    (before after : account_write.AccountCopyV1) (effect : RawEffect3 op key before after)
    (zero : movement3 key op = (0,0)) (notClose : op ≠ .close key) :
    vaultAmount1 after = vaultAmount1 before := by
  obtain ⟨a,ha,_,rest⟩ := effect
  cases op with
  | close source =>
    have ne : source ≠ key := by intro h; subst source; exact notClose rfl
    simp only [ite_eq_right ne] at rest
    exact rest.1.trans ha.symm
  | transfer source dest n | mint dest n | burn source n | unchanged =>
    obtain ⟨b,hb,_,equation,_⟩ := rest
    rw [zero] at equation
    have same : b = a := by simpa using equation
    simp [ha,hb,same]

/-- An actual changed observation in the unmatched class is a positive
unmatched debit OR CloseAccount on the selected key. No custody exclusion. -/
theorem unmatched_changed4 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
    (op : AmountOp3) (before after : account_write.AccountCopyV1)
    (program : r.1.program_id = token) (decoded : instructionOp3 r = some op)
    (effect : RawEffect3 op key before after)
    (changed : vaultAmount1 after ≠ vaultAmount1 before)
    (unmatched : classOf4 pool key r op = .unmatchedDebit) :
    0 < unmatchedDebit4 pool key r op ∨ op = .close key := by
  by_cases close : op = .close key
  · exact Or.inr close
  · left
    have ledger := class_ledger4 pool token key r op program decoded
    rw [unmatched] at ledger
    obtain ⟨d,w,u⟩ := ledger
    obtain ⟨credit,debit⟩ := movement_accounting4 pool token key r op program decoded
    by_contra h
    have x : unmatchedDebit4 pool key r op = 0 := by omega
    have zero : movement3 key op = (0,0) := by
      apply Prod.ext <;> simp_all
    exact changed (zero_movement_observation4 op key before after effect zero close)

/-- CLASSIFICATION, not conservation. Exact prefix decoding and the unchanged
adopted amountEffect3 contract give a unique ledger class and an equation with
NO unmatched credit. Missing observation after Close is not silently zeroed:
RawEffect3 is retained alongside the augmented numeric ledger. -/
theorem amount_change_classification4
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (pool token key : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (r : Receipt1) (before after : PhysicalAccountState)
    (program : r.1.program_id = token) (domain : NonNative3 token (before key))
    (success : exec r.1 before = some after)
    (changed : vaultAmount1 (after key) ≠ vaultAmount1 (before key)) :
    ∃ op, instructionOp3 r = some op ∧ RawEffect3 op key (before key) (after key) ∧
      vaultAmount1 (after key) ≠ vaultAmount1 (before key) ∧
      ClassLedger4 (classOf4 pool key r op)
        (contribution4 pool token key r).1 (contribution4 pool token key r).2.1
        (contribution4 pool token key r).2.2 (unmatchedDebit4 pool key r op) ∧
      (classOf4 pool key r op = .unmatchedDebit →
        0 < unmatchedDebit4 pool key r op ∨ op = .close key) ∧
      (∃! c, ClassLedger4 c (contribution4 pool token key r).1
        (contribution4 pool token key r).2.1 (contribution4 pool token key r).2.2
        (unmatchedDebit4 pool key r op)) ∧
      ledgerValue3 (after key) + (contribution4 pool token key r).2.1 +
        unmatchedDebit4 pool key r op =
      ledgerValue3 (before key) + (contribution4 pool token key r).1 +
        (contribution4 pool token key r).2.2 := by
  obtain ⟨op, decoded, effect⟩ := spl r before after key program domain success
  have ledger := class_ledger4 pool token key r op program decoded
  obtain ⟨credit,debit⟩ := movement_accounting4 pool token key r op program decoded
  have raw := effect_ledger3 op key (before key) (after key) effect
  exact ⟨op,decoded,effect,changed,ledger,unmatched_changed4 pool token key r op (before key) (after key) program decoded effect changed,class_unique4 _ _ _ _ _ ledger,by omega⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#print amount_change_classification4
#print axioms transfer_prefix4
#print axioms transferChecked_prefix4
#print axioms mint_prefix4
#print axioms mintChecked_prefix4
#print axioms movement_accounting4
#print axioms class_ledger4
#print axioms class_unique4
#print axioms zero_movement_observation4
#print axioms unmatched_changed4
#print axioms amount_change_classification4
end AspisRefine.Pool.VaultCons
end
