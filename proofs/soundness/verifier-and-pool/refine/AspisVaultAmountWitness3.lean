import AspisVaultAmountAccounting3

/-! Satisfier and violator of the raw amount projection, not a measured Token
runtime or an interpretation of opaque emitted SDK calls. Read-only success
is admitted explicitly, so the satisfier does not reject every instruction.
The identity interpreter on a positive mint violates the same contract. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
attribute [local instance] Classical.propDecidable

theorem littleEndian_bound3 (bs : List U8) : littleEndian1 bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [littleEndian1]
  | cons b bs ih =>
    have byte : b.val < 256 := UScalar.hBounds b
    simp only [littleEndian1, List.length_cons, pow_succ]
    omega

/-- The per-account u64 bound is a consequence of the physical eight bytes;
it is not an independent caller assumption. -/
theorem observed_bound3 (a : account_write.AccountCopyV1) (size : a.copied_data.deref.val.length = 165) :
    ∃ n, vaultAmount1 a = some n ∧ n < 2^64 := by
  refine ⟨littleEndian1 (amountBytes3 a), ?_, ?_⟩
  · simp [vaultAmount1, size, amountBytes3]
  · have h := littleEndian_bound3 (amountBytes3 a)
    simpa [amountBytes3, List.length_take, List.length_drop, size] using h

/-- AmountToUiAmount (23), exact minimal payload, is a read-only kind. This
abstract interpretation models ONLY its amount effect, not validation or
return-data computation. It is deliberately not offered as a physical instance. -/
def readOnlyExec3 (ix : solana_instruction.Instruction) (before : PhysicalAccountState) :
    Option PhysicalAccountState :=
  if ix.data.slice.val.head? = some (23#u8) ∧ ix.data.slice.val.length = 9
    then some before else none

theorem readOnly_op3 (r : Receipt1)
    (tag : r.1.data.slice.val.head? = some (23#u8)) (len : r.1.data.slice.val.length = 9) :
    instructionOp3 r = some .unchanged := by
  simp [instructionOp3, decodedFlow1, fallbackOp3, tag, len]

/-- Full quantified CONTRACT satisfier, with real successful identity effects
on tag 23, not an all-error/vacuous satisfier. -/
theorem amountEffect_satisfier3 (token : solana_pubkey.Pubkey) :
    AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 readOnlyExec3 token := by
  intro r before after key program domain success
  unfold readOnlyExec3 at success
  split at success
  next guard =>
    have ident := Option.some.inj success
    subst after
    obtain ⟨a, ha, bound⟩ := observed_bound3 (before key) domain.2.1
    refine ⟨.unchanged, readOnly_op3 r guard.1 guard.2, a, ha, bound, a, ha, bound, ?_, ?_⟩
    · simp [movement3]
    · intro; rfl
  next => contradiction

theorem satisfier_success3 (ix : solana_instruction.Instruction) (before : PhysicalAccountState)
    (tag : ix.data.slice.val.head? = some (23#u8)) (len : ix.data.slice.val.length = 9) :
    readOnlyExec3 ix before = some before := by simp [readOnlyExec3, tag, len]

/-- Violator: an interpreter claiming successful MintTo(Checked) of one into
the selected account while leaving its amount unchanged. No assumption of a
wrong endpoint equation is used. The decoded instruction is the named case. -/
theorem amountEffect_violator3 (token key : solana_pubkey.Pubkey)
    (r : Receipt1) (before : PhysicalAccountState)
    (program : r.1.program_id = token) (domain : NonNative3 token (before key))
    (decoded : decodedFlow1 r = some (true,none,key,1)) :
    ¬ AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (fun _ s => some s) token := by
  intro spl
  have equation := mint_amount3 (fun _ s => some s) token token key key 1 spl r before before
    program domain rfl decoded
  simp [contribution1, program, decoded] at equation

/-- A physical amount-only witness with symbolic surrounding bytes. This
proves 0→1 satisfies MintTo's raw projection; identity violates it. Native
SyncNative's 0→1 witness is retained in the round-2 source receipt as the guard
counterexample, and is deliberately not in NonNative3. -/
theorem mint_raw_satisfier3 (key : solana_pubkey.Pubkey)
    (before after : account_write.AccountCopyV1)
    (zero : vaultAmount1 before = some 0) (one : vaultAmount1 after = some 1) :
    RawEffect3 (.mint key 1) key before after := by
  refine ⟨0, zero, by norm_num, 1, one, by norm_num, ?_, ?_⟩
  · simp [movement3]
  · simp [movement3]

set_option pp.fullNames true
set_option pp.piBinderNames true
#print axioms littleEndian_bound3
#print axioms observed_bound3
#print axioms readOnly_op3
#print axioms amountEffect_satisfier3
#print axioms satisfier_success3
#print axioms amountEffect_violator3
#print axioms mint_raw_satisfier3
end AspisRefine.Pool.VaultCons
end
