import CompilerRowMapRows35b
import I3PublicDigestPrefixModel
import I3PartialScaleMapS7

/-! Relayer-pin bundles.  The literal `semantic_packed` has a 31-entry partial-range block
(`Array.map` at the selector-times-cell callback) and a public fee operand.  Two NEW named
premises follow: the library law `StdArrayMapPartialScaleS7` (OWNER-ROWS-S7 row S7-1) and the
canonicality of the fee word.  They are carried as ONE extra field of the two existing bundles.
This is organisation, not a discharge: nothing here proves either field. -/
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

/-- `DigestPublicCanonical` plus canonicality of the public fee word. -/
structure DigestPublicCanonicalS7 (sp : DigestPublic) : Prop extends DigestPublicCanonical sp where
  fee : CanonM31 sp.fee_amount

instance (sp : DigestPublic) : Coe (DigestPublicCanonicalS7 sp) (DigestPublicCanonical sp) :=
  ⟨DigestPublicCanonicalS7.toDigestPublicCanonical⟩

end I3
end
