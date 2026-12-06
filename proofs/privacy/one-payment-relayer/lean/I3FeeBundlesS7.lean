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

/-- `MapRows35` plus the named partial-scale row. -/
structure MapRows35S7 : Prop extends MapRows35 where
  partialScale : StdArrayMapPartialScaleS7

instance : Coe MapRows35S7 MapRows35 := ⟨MapRows35S7.toMapRows35⟩

/-- The generic row implies the extended bundle. -/
theorem MapRows35S7.of_generic (platform : I1.PlatformWord64) (row : StdArrayMapPointwise19) :
    MapRows35S7 := ⟨MapRows35.of_generic platform row, partial_scale_of_genericS7 row⟩

/-- `DigestPublicCanonical` plus canonicality of the public fee word. -/
structure DigestPublicCanonicalS7 (sp : DigestPublic) : Prop extends DigestPublicCanonical sp where
  fee : CanonM31 sp.fee_amount

instance (sp : DigestPublic) : Coe (DigestPublicCanonicalS7 sp) (DigestPublicCanonical sp) :=
  ⟨DigestPublicCanonicalS7.toDigestPublicCanonical⟩

#print axioms MapRows35S7.of_generic
end I3
end
