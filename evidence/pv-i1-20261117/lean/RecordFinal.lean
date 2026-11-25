import FromFnReturn
import RecordsClosure
namespace I1

theorem records_closed : RecordsClosure := records_closure std_from_fn_preserves

theorem raw_conversion_closed : RawConversionClosure := raw_conversion_closure std_from_fn_preserves

#print axioms records_closed
#print axioms raw_conversion_closed
end I1
