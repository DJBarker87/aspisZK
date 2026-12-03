import R2LInterfaces
import ComposeCheckZeroPadNative

noncomputable section
namespace PTOP.R2L.Material
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
set_option autoImplicit false

/-- Exact Package4 field at every model record, including failed-parse ready
values. The pivot exclusion is already carried by m.hfacts. -/
theorem padding_support {F E : Type} [Field F] [Field E]
    (m : ModelData F E) : m.padding_support_added := by
  intro ready
  exact (PTOP.ComposeCheckZero.padding23_field_facts m.pivot m.g m.base _
    m.words m.tower m.hfacts.pv_notin ready).1

/-- Symbolic sum transport; no generated 1024-cell computation. -/
theorem padding_total {F E : Type} [Field F] [Field E]
    (m : ModelData F E) : m.padding_total_added := by
  intro ready
  exact (PTOP.ComposeCheckZero.padding23_field_facts m.pivot m.g m.base _
    m.words m.tower m.hfacts.pv_notin ready).2

#print axioms padding_support
#print axioms padding_total
end PTOP.R2L.Material
end
