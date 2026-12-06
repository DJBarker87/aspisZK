import ValidJoin48a
import ValidJoin48b
import ValidJoin48c
import ValidJoin48d
import ValidJoin48e
import ValidJoin48f
import ValidJoin48g

/- Weight comparison (source definitions, not an emitted-source edit).
I3CopyFoldPolynomial.lean:8-9 reads link_weight, then successfulValue,
absM31 and baseToQ. Emitted pair_forest_copy_terminal::link_weight
(source pair_forest_copy_terminal.rs:359-377) dispatches on U8 kinds:
0 -> Ok ONE; 1/2 -> bool variant comparison converted to U32;
3 -> wrapping_sub 1 ((append wrapping_shr level) & 1 cast U32);
4 -> the cast low bit; other -> error.
R0P/Copy.lean:69-76 dispatches on Nat weightKind.val:
0 -> 1; 1/2 -> field 1 or 0 by payment variant;
3 -> Nat subtraction 1 - ((appendIndex >>> weightLevel) &&& 1), cast;
4 -> Nat low bit, cast (the default branch).
Exact form difference: U8 literal-pattern dispatch plus Result/bool/scalar
operations versus Nat-pattern dispatch plus field-valued conditionals.
The arithmetic core is a bounded low bit and nonwrapping subtraction.
Descriptor correspondence bounds the model kind below 5, so the emitted
error default is excluded. Payment kind is modelVariantOf48; S2 is separate.
-/
namespace I3
#check @LinkDescriptor48
#check @link_descriptors48
#check @pattern_descriptors48
#check @folds_match48
#check @emitted_fold_list48
#check @low_bit48
#check @link_levels48
#check @model_helper_off_active47
#check @registry_rational_sums45
#check @compile_registry_pairing45
#check @ModelCopyJoin44
#check @valid_covered44
#check @validCov_consumer_restatement46
#print ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight
#print R0P.copyLinkWeight
end I3
