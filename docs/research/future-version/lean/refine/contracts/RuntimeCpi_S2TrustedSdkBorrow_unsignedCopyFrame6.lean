import AspisStateRawPdaCopy5

/-! RuntimeCpi + S2TrustedSdkBorrow writable-set/read-back row, unsigned
copy wrappers (Pool trust-map items 60 and 61, read-back form 4). Only a primitive instruction
footprint is a contract; no source planner or retained-copy fact is included. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6
    (post : InvocationPostState) : Prop :=
  (∀ ix infos ci copy before,
    account_write.invoke_copy_v1 ix infos ci = .ok (.Ok copy) →
    ∀ key, ¬ instructionWritable ix key → post ix infos before key = before key) ∧
  (∀ ix infos ci di copy other before,
    account_write.invoke_copy_two_v1 ix infos ci di = .ok (.Ok (copy,other)) →
    ∀ key, ¬ instructionWritable ix key → post ix infos before key = before key)

end AspisX2
