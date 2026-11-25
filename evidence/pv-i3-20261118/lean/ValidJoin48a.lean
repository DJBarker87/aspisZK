import ValidJoin47a
import ValidJoin47b
import ValidJoin47c
import ValidJoin47d
import ValidJoin47e
import ValidJoin47f

noncomputable section
namespace I3
/-- Payment-kind binding: publication_binding.rs:18-21 builds the corresponding
public constructor. CompileReturn32 (CompilerRowBindEntry32b:81-87) selects
that kind's compile entry. S2 is separately recorded by variantOf47 and
retrying_ok28 / s2_tag28; it is not an R0P.Variant. -/
def modelVariantOf48 (payment : Payment32) : R0P.Variant :=
  match payment with
  | .PrivateTransfer _ => .privateTransfer
  | .Withdrawal _ => .withdrawal

#check @ModelCopyJoin44
#check @valid_covered44
#check @validCov_consumer_restatement46
#check @registry_rational_sums45
#check @compile_registry_pairing45
#check @copy_selector_row46
#check @endpoint_miss46
#check @fold_filter_identity46
#check @accumulated_filter46
#check @rowBits42_physical47
#check @index_public47
#check @index_serialized47
#check @public_transition47
#check @public_transition_readback47
#check @active_masks_model47
#check @model_helper_off_active47
#check @no_transport_only_variant47
#check @retrying_ok28
#check @s2_tag28
#check modelVariantOf48
end I3
