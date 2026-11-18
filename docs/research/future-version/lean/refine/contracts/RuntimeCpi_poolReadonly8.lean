import AspisVaultPoolArithmetic16

/-! Primitive writable-set projection of the ADOPTED RuntimeCpi row
(ASPIS-TRUST-ROWS-20261112:103,131-132): CPI changes no unpassed or read-only
account. This projection includes rejected invokes, whose effective changes
are rolled back, and all read-back wrappers. The same u/s interpretations
are used by RuntimeFaithfulPool6. No source classification, marker property,
whole-handler endpoint, raw-child correspondence or new trust kind occurs.
The per-success projections retained by STATE are special cases of this
unconditional writable footprint; success itself is never inferred here. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Pool.Faithful31

def _root_.AspisContracts.RuntimeCpi.poolReadonly8
    (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  (∀ ix infos before key, ¬ instructionWritable ix key → u ix infos before key = before key) ∧
  (∀ ix infos seeds before key, ¬ instructionWritable ix key → s ix infos seeds before key = before key)
theorem readonly8_of_existing16 (u : InvocationPostState) (s : SignedInvocationPostState)
    (unsigned : AspisContracts.RuntimeCpi.readonly16 u)
    (signed : ∀ seeds, AspisContracts.RuntimeCpi.readonly16 (fun ix infos => s ix infos seeds)) :
    AspisContracts.RuntimeCpi.poolReadonly8 u s :=
  ⟨unsigned, fun ix infos seeds before key h => signed seeds ix infos before key h⟩

#print axioms readonly8_of_existing16
end AspisX2
