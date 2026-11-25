import I3PublicDigestModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31

def nativeDigestAppend (source : DigestSource) (opened : SixteenQ)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (level : Usize) (shift : U32) (before : Array aspis_core.field.QM31 8#usize) := do
  let block := Usize.wrapping_add 34#usize level
  if U64.wrapping_shr source.next_pair_index shift &&& 1#u64 = 0#u64 then
    let q ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      (Usize.wrapping_mul block 16#usize)
    let expected ← aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root level
    aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
      before q opened aspis_statement.poseidon2.RATE expected true
  else
    let q ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      (Usize.wrapping_add (Usize.wrapping_mul block 16#usize) 12#usize)
    let expected ← Array.index_usize source.frontier level
    aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding before q opened 0#usize expected false

end I3
