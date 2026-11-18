import AspisStateRawPdaCopy5

/-! RuntimeCpi + S2TrustedSdkBorrow, owner-and-account read-back wrapper.
This is the same adopted refreshed-field boundary as form 4, applied to the
owner-and-account wrapper in the pinned Pool trust map. The owner index and
copy index remain distinct. No creation, retained-copy or WRITE fact is a row.
Unseeded SDK builder footprints are in SdkInstructionBuilders_unseededWritable6. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6
    (post : SignedInvocationPostState) : Prop :=
  ∀ ix infos seeds oi ci owner copy account before,
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ci =
      .ok (.Ok (owner,copy)) →
    Slice.index_usize infos ci = .ok account →
    post ix infos seeds before account.key = copy

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6
    (post : SignedInvocationPostState) : Prop :=
  ∀ ix infos seeds oi ci owner copy before,
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ci =
      .ok (.Ok (owner,copy)) →
    ∀ key, ¬ instructionWritable ix key → post ix infos seeds before key = before key

end AspisX2
