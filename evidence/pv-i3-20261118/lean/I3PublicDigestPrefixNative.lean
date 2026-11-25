import I3DigestAppendNative
import I3PublicDigestPrefixModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31

def nativePublicDigestBinding (before : Array aspis_core.field.QM31 8#usize)
    (opened : SixteenQ) (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (block lane : Usize) (expected : Array aspis_core.field.M31 8#usize) := do
  let q ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors (digestPublicRow block lane)
  aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding before q opened 0#usize expected false

def nativePublicDigestPrefix (sp : DigestPublic) (opened : SixteenQ)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) := do
  let d1 ← nativePublicDigestBinding (Array.repeat 8#usize aspis_core.field.QM31.ZERO) opened selectors 56#usize 11#usize sp.anchor
  let d2 ← nativePublicDigestBinding d1 opened selectors 26#usize 11#usize sp.nullifier
  let d3 ← match sp.recipient with
    | none => ok d2
    | some a => nativePublicDigestBinding d2 opened selectors 29#usize 11#usize a
  nativePublicDigestBinding d3 opened selectors 32#usize 11#usize sp.change

end I3
