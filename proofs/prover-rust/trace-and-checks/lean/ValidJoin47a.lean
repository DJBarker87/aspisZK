import ValidJoin46a
import ValidJoin46b
import ValidJoin46c
import ValidJoin46d
import ValidJoin46e
import ValidJoin46target

/- Step 1. Index source: emitted host_semantic.build_with_material.closure_1,
   Funs.lean: helper call uses public.transition().live_snapshot.next_pair_index;
   host_semantic.rs:489-494. The publicOf32 transition is compiled.public_statement.
   The serializer writes source.next_pair_index.to_le_bytes(),
   pair_forest_semantic_terminal.rs:2234-2236; no secret index is chosen.
   Transport source: RealR1_publication.rs:60-61; retrying_ok28 / s2_tag28.
   IMPORTANT: transport.Variant.S2 and the theorem's R0P.Variant are distinct
   types. The latter controls payment-kind copy weights. Its binding is not
   silently identified with S2. No added premise or standard-library row.
-/
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis

def indexOf47 (compiled : I1.Compilation) : Nat :=
  compiled.public_statement.live_snapshot.next_pair_index.val

def variantOf47 : transport.Variant := transport.Variant.S2

#check @ModelCopyJoin44
#check @valid_covered44
#check @validCov_consumer_restatement46
#check @registry_rational_sums45
#check @compile_registry_pairing45
#check @copy_selector_row46
#check @endpoint_miss46
#check @fold_filter_identity46
#check @accumulated_filter46
#check @row539_links46
#check @row539_helper_values46
#check @no_index_free_registry_readback46
#check @retrying_ok28
#check @s2_tag28
#check R0P.Variant
#check transport.Variant
#check indexOf47
#check variantOf47
end I3
