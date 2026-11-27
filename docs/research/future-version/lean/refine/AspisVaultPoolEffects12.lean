import AspisVaultCustodyBytes11
import AspisVaultTerminalConfig8

/-! Raw primitive projections of the adopted SPL-LEGACY-EXEC21,
RUNTIME-CUSTODY21 and AccountWriteBoundary rows. No endpoint equality is a
contract. These concern the SAME interpretations as RuntimeFaithfulPool6.
An existing initialized clean non-native account cannot be reinitialized by
InitializeAccount3; TransferChecked packs only its amount (a delegated source
is excluded by Initial11 and the retained custody bytes). Frozen/error cases
are unchanged. Foreign programs cannot write Token-owned owner/data. Writes
frame other keys even on an error; no successful write or bounds are inferred.
The deployed Token image/decoder and complete physical occurrence linkage are
still release obligations. -/
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.Faithful31
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Primitive3

/-- Raw amount-only byte effect for the two Token opcodes emitted by Pool,
on the existing initialized clean vault domain. This includes rejected calls
with no effective mutation. It supplies neither source provenance nor an
account-fold or custody/state endpoint equality. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.poolAmount12
    (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  ∀ token mint pda initial, Initial11 token mint pda initial →
  ∀ ix before key, ix.program_id = token →
    (ix.data.val.head? = some (12#u8) ∨ ix.data.val.head? = some (18#u8)) →
    Live11 (before key) →
    custodyConfigurationBytes (before key) = custodyConfigurationBytes initial →
    72 ≤ (before key).copied_data.deref.val.length ∧
    (∀ infos, transferBytes4 (before key) (u ix infos before key)) ∧
    (∀ infos seeds, transferBytes4 (before key) (s ix infos seeds before key))

/-- Validator ownership and refresh projection, including unrelated accounts
and rejected invocation effects. No Pool source classification is assumed. -/
def _root_.AspisContracts.RUNTIME_CUSTODY21.poolForeign12
    (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  ∀ token ix before key, (before key).copied_owner = token → ix.program_id ≠ token →
    (∀ infos, systemConfig5 (u ix infos before key) = systemConfig5 (before key)) ∧
    (∀ infos seeds, systemConfig5 (s ix infos seeds before key) = systemConfig5 (before key))

/-- Unrelated-key frame of the adopted write boundary. The guarded successful
write contract remains unchanged; this projection also covers rejected writes.
No data, owner, lamport or range assertion about the written key is supplied. -/
def _root_.AspisContracts.AccountWriteBoundary.poolFrame12 (w : WriteDataPostState) : Prop :=
  ∀ a start stop bytes before key, a.key ≠ key → w a start stop bytes before key = before key
end AspisX2
namespace AspisRefine.Pool.VaultConfig.Handlers12
open Aeneas Aeneas.Std AspisX2 Primitive3 Split11

/-- Round 8's stronger byte projection determines both round 11 projections.
The named existing legacy-account domain provides the prefix lengths. -/
theorem configuration_split12 (before after : account_write.AccountCopyV1)
    (bs : 72 ≤ before.copied_data.deref.val.length)
    (asz : 72 ≤ after.copied_data.deref.val.length)
    (same : configurationBytes after = configurationBytes before) :
    custodyConfigurationBytes after = custodyConfigurationBytes before ∧
    stateByte11 after = stateByte11 before := by
  have owner : after.copied_owner = before.copied_owner := congrArg Prod.fst same
  have bytes := congrArg Prod.snd same
  change after.copied_data.deref.val.take 64 ++ after.copied_data.deref.val.drop 72 =
    before.copied_data.deref.val.take 64 ++ before.copied_data.deref.val.drop 72 at bytes
  have ah : 64 ≤ after.copied_data.deref.val.length := by omega
  have bh : 64 ≤ before.copied_data.deref.val.length := by omega
  have head := congrArg (List.take 64) bytes
  have tail := congrArg (List.drop 64) bytes
  simp [List.take_append,ah,bh] at head
  simp [List.drop_append,ah,bh] at tail
  have st := congrArg (fun xs : List U8 => (xs.drop 36).head?) tail
  have cu := congrArg (fun xs : List U8 => xs.take 36 ++ xs.drop 37) tail
  simp only [List.drop_drop] at st cu
  constructor
  · unfold custodyConfigurationBytes
    apply Prod.ext owner
    simpa only [custodyConfigurationBytes,head,List.append_assoc] using congrArg
      (after.copied_data.deref.val.take 64 ++ ·) cu
  · exact st

#print axioms configuration_split12
end AspisRefine.Pool.VaultConfig.Handlers12
end
