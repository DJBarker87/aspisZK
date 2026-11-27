import AspisSemanticPackedWindow
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

/-- Native-array abstract words retain their list order at any source size. -/
theorem array_value_list {N : Usize} (a : Array aspis_core.field.QM31 N) :
    List.ofFn (fun j => absQM31 (arrayAt a j))=a.val.map absQM31 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_map,a.property]
  · intro j hj hj'
    simp only [List.getElem_ofFn,List.getElem_map,arrayAt]

#print axioms array_value_list
end AspisRefine.Semantic
