import AspisVaultAmountEffect3

/-! G1 only: arithmetic projections of the adopted one-instruction contract.
G2 complete receipts, custody exclusion, composed conservation, deployment,
NULLIFIER and double-spend are not established here. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
attribute [local instance] Classical.propDecidable

/-- (UNMATCHED CREDIT, UNMATCHED DEBIT). External transfer-outs are not W.
A suffix-encoded transfer/mint is absent from decodedFlow1, hence ALL of its
movement is exposed. Burn is always absent from that decoder. Close has zero
numeric movement but is separately retained as destruction of the image. -/
def unmatched3 (pool key : solana_pubkey.Pubkey) (r : Receipt1) (op : AmountOp3) : Nat × Nat :=
  match decodedFlow1 r with
  | some (false, some source, dest, n) =>
    (0, if source ≠ dest ∧ pool ∉ r.2 ∧ source = key then n else 0)
  | some _ => (0,0)
  | none => movement3 key op

theorem effect_ledger3 (op : AmountOp3) (key : solana_pubkey.Pubkey)
    (before after : account_write.AccountCopyV1) (h : RawEffect3 op key before after) :
    ledgerValue3 after + (movement3 key op).2 =
      ledgerValue3 before + (movement3 key op).1 := by
  rcases h with ⟨a, ha, bound, h⟩
  cases op with
  | close source =>
    by_cases hs : source = key
    · simp only [hs, if_pos] at h
      rcases h with ⟨zero, bytes⟩
      have gone : vaultAmount1 after = none := by simp [vaultAmount1, bytes]
      simp [ledgerValue3, ha, gone, movement3, zero]
    · simp only [hs, if_neg] at h
      simp [ledgerValue3, ha, h.1, movement3]
  | transfer source dest n | mint dest n | burn source n | unchanged =>
    rcases h with ⟨b, hb, _, equation, _⟩
    simpa only [ledgerValue3, ha, hb, Option.getD_some] using equation

/-- Pure decoder/accounting lemma. No token execution is assumed here. -/
theorem movement_accounting3 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
    (op : AmountOp3) (program : r.1.program_id = token)
    (decoded : instructionOp3 r = some op) :
    (movement3 key op).1 = (contribution1 pool token key r).1 +
      (contribution1 pool token key r).2.2 + (unmatched3 pool key r op).1 ∧
    (movement3 key op).2 = (contribution1 pool token key r).2.1 +
      (unmatched3 pool key r op).2 := by
  cases hf : decodedFlow1 r with
  | none => simp [contribution1, program, hf, unmatched3]
  | some flow =>
    rcases flow with ⟨minted, source, dest, n⟩
    cases minted <;> cases source <;>
      simp only [instructionOp3, hf, Option.some.injEq] at decoded <;>
      subst op <;>
      simp [contribution1, program, hf, movement3, unmatched3] <;>
      split_ifs <;> simp_all <;> aesop

/-- Principal one-occurrence theorem: the physical amount equation contains
BOTH unmatched terms. No term is excluded by custody or silently put in U.
The contract is the only amount-effect premise. -/
theorem amount_projection3
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (pool token key : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (r : Receipt1) (before after : PhysicalAccountState)
    (program : r.1.program_id = token) (domain : NonNative3 token (before key))
    (success : exec r.1 before = some after) :
    ∃ op, instructionOp3 r = some op ∧ RawEffect3 op key (before key) (after key) ∧
      ledgerValue3 (after key) + (contribution1 pool token key r).2.1 +
        (unmatched3 pool key r op).2 =
      ledgerValue3 (before key) + (contribution1 pool token key r).1 +
        (contribution1 pool token key r).2.2 + (unmatched3 pool key r op).1 := by
  obtain ⟨op, decoded, effect⟩ := spl r before after key program domain success
  have raw := effect_ledger3 op key (before key) (after key) effect
  obtain ⟨credit, debit⟩ := movement_accounting3 pool token key r op program decoded
  exact ⟨op, decoded, effect, by omega⟩

/-- Both Transfer tags, exact decoder domain. Pool ancestry matches D/W;
external outgoing movement remains an explicit unmatched debit. Self-transfer
and zero values are covered without a distinctness premise. -/
theorem transfer_case3 (pool token key source dest : solana_pubkey.Pubkey)
    (r : Receipt1) (n : Nat)
    (decoded : decodedFlow1 r = some (false,some source,dest,n)) :
    instructionOp3 r = some (.transfer source dest n) ∧
    unmatched3 pool key r (.transfer source dest n) =
      (0, if source ≠ dest ∧ pool ∉ r.2 ∧ source = key then n else 0) := by
  simp [instructionOp3, unmatched3, decoded]

/-- Both MintTo tags: all ancestry cases are U, with no unmatched term. -/
theorem mint_case3 (pool token key dest : solana_pubkey.Pubkey)
    (r : Receipt1) (n : Nat)
    (decoded : decodedFlow1 r = some (true,none,dest,n)) :
    instructionOp3 r = some (.mint dest n) ∧
    unmatched3 pool key r (.mint dest n) = (0,0) := by
  simp [instructionOp3, unmatched3, decoded]

/-- Both Burn tags, including amount zero, are UNMATCHED DEBITS.
The same equation exposes noncanonical transfer/mint payloads via fallback. -/
theorem unrecognized_case3 (pool token key : solana_pubkey.Pubkey)
    (r : Receipt1) (op : AmountOp3) (program : r.1.program_id = token)
    (absent : decodedFlow1 r = none) :
    contribution1 pool token key r = (0,0,0) ∧
    unmatched3 pool key r op = movement3 key op := by
  simp [contribution1, program, absent, unmatched3]

theorem burn_case3 (pool key source : solana_pubkey.Pubkey) (r : Receipt1) (n : Nat)
    (absent : decodedFlow1 r = none) :
    unmatched3 pool key r (.burn source n) = (0, if source = key then n else 0) := by
  simp [unmatched3, absent, movement3]

/-- Close is NOT assumed absent: it requires zero and yields a missing raw
amount observation. Its unmatched numeric debit is zero, while its image
invalidation remains explicit and must later be excluded by custody. -/
theorem close_case3 (key : solana_pubkey.Pubkey) (before after : account_write.AccountCopyV1)
    (effect : RawEffect3 (.close key) key before after) :
    vaultAmount1 before = some 0 ∧ after.copied_data.deref.val = [] ∧
      vaultAmount1 after = none ∧ movement3 key (.close key) = (0,0) := by
  rcases effect with ⟨a, ha, _, rest⟩
  simp only [if_pos rfl] at rest
  rcases rest with ⟨zero, bytes⟩
  exact ⟨by simpa [zero] using ha, bytes, by simp [vaultAmount1, bytes], rfl⟩

/-- Every remaining successful kind (and irrelevant account) preserves the
actual eight amount bytes, not merely an integer with the same value. -/
theorem unchanged_case3 (key : solana_pubkey.Pubkey) (before after : account_write.AccountCopyV1)
    (effect : RawEffect3 .unchanged key before after) :
    amountBytes3 after = amountBytes3 before ∧ vaultAmount1 after = vaultAmount1 before := by
  rcases effect with ⟨a, ha, _, b, hb, _, equation, bytes⟩
  have ba : b = a := by simpa [movement3] using equation
  exact ⟨bytes rfl, by simp [ha, hb, ba]⟩

/-- A nonzero Burn violates the original unaugmented balance. This does not
exclude Burn; it proves the need for the unmatched debit in amount_projection3. -/
theorem burn_violates_unaugmented3 (before after : account_write.AccountCopyV1)
    (hb : vaultAmount1 before = some 1) (ha : vaultAmount1 after = some 0) :
    ledgerValue3 after + 0 ≠ ledgerValue3 before + 0 + 0 := by
  simp [ledgerValue3, hb, ha]

/-- Matched Transfer/TransferChecked: exact amount vs contribution1, with
only the external-debit term added. Pool ancestry makes that term zero. -/
theorem transfer_amount3
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (pool token key source dest : solana_pubkey.Pubkey) (n : Nat)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (r : Receipt1) (before after : PhysicalAccountState)
    (program : r.1.program_id = token) (domain : NonNative3 token (before key))
    (success : exec r.1 before = some after)
    (decoded : decodedFlow1 r = some (false,some source,dest,n)) :
    ledgerValue3 (after key) + (contribution1 pool token key r).2.1 +
      (if source ≠ dest ∧ pool ∉ r.2 ∧ source = key then n else 0) =
    ledgerValue3 (before key) + (contribution1 pool token key r).1 +
      (contribution1 pool token key r).2.2 := by
  obtain ⟨op, hop, _, equation⟩ := amount_projection3 exec pool token key spl r before after
    program domain success
  have known := (transfer_case3 pool token key source dest r n decoded).1
  have ident := Option.some.inj (known.symm.trans hop)
  subst op
  simpa [unmatched3, decoded] using equation

/-- MintTo/MintToChecked: exact amount vs U, without an ancestry restriction. -/
theorem mint_amount3
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (pool token key dest : solana_pubkey.Pubkey) (n : Nat)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (r : Receipt1) (before after : PhysicalAccountState)
    (program : r.1.program_id = token) (domain : NonNative3 token (before key))
    (success : exec r.1 before = some after)
    (decoded : decodedFlow1 r = some (true,none,dest,n)) :
    ledgerValue3 (after key) + (contribution1 pool token key r).2.1 =
    ledgerValue3 (before key) + (contribution1 pool token key r).1 +
      (contribution1 pool token key r).2.2 := by
  obtain ⟨op, hop, _, equation⟩ := amount_projection3 exec pool token key spl r before after
    program domain success
  have known := (mint_case3 pool token key dest r n decoded).1
  have ident := Option.some.inj (known.symm.trans hop)
  subst op
  simpa [unmatched3, decoded] using equation

/-- Burn/BurnChecked successful physical effect, never excluded here. -/
theorem burn_amount3
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (token key source : solana_pubkey.Pubkey) (n : Nat)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (r : Receipt1) (before after : PhysicalAccountState)
    (program : r.1.program_id = token) (domain : NonNative3 token (before key))
    (success : exec r.1 before = some after)
    (decoded : instructionOp3 r = some (.burn source n)) :
    ledgerValue3 (after key) + (if source = key then n else 0) =
      ledgerValue3 (before key) := by
  obtain ⟨op, hop, effect⟩ := spl r before after key program domain success
  have ident := Option.some.inj (decoded.symm.trans hop)
  subst op
  simpa [movement3] using effect_ledger3 (.burn source n) key (before key) (after key) effect

set_option pp.fullNames true
set_option pp.piBinderNames true
#print amount_projection3
#print axioms transfer_amount3
#print axioms mint_amount3
#print axioms burn_amount3
#print axioms effect_ledger3
#print axioms movement_accounting3
#print axioms amount_projection3
#print axioms transfer_case3
#print axioms mint_case3
#print axioms unrecognized_case3
#print axioms burn_case3
#print axioms close_case3
#print axioms unchanged_case3
#print axioms burn_violates_unaugmented3
end AspisRefine.Pool.VaultCons
end
