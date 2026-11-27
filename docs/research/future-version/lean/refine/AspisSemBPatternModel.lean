import AspisSemBPowers
set_option autoImplicit false
namespace AspisRefine.Semantic
open AspisV8R15.ExactTowerBase

/-- Eight symbolic products. This local expression is proved against the
existing model below; it does not replace the protocol model. -/
def semBModelWindow (o : Fin 16 → QM31Exact) (l : QM31Exact) (start : Fin 9) : QM31Exact :=
  (List.ofFn (fun j : Fin 8 => l^(j.val+1)*o ⟨start.val+j.val,by omega⟩)).sum

/-- The optimized fourteen-cell formula equals the unchanged literal registry.
Only fourteen descriptors and sixteen symbolic powers per descriptor occur. -/
theorem semB_pattern_model (o : Fin 16 → QM31Exact) (l : QM31Exact) (j : Fin 14) :
    R0P.copyPatternValuesLiteral o l j =
      (![semBModelWindow o l 0+l^8*semBModelWindow o l 8,
        semBModelWindow o l 0,
        semBModelWindow o l 2-l^7*o 8-l^8*o 9,
        semBModelWindow o l 0-l^7*o 6-l^8*o 7,
        l*o 0+l^2*o 1,l*o 6+l^2*o 7,l*o 0,l*o 10,l*o 1,l*o 2,
        semBModelWindow o l 8+l^8*1051521018,
        semBModelWindow o l 2,semBModelWindow o l 1,semBModelWindow o l 8] :
          Fin 14 → QM31Exact) j := by
  fin_cases j <;>
    simp [R0P.copyPatternValuesLiteral,R0P.copyPatterns,
      R0P.copyPattern0,R0P.copyPattern1,R0P.copyPattern2,R0P.copyPattern3,
      R0P.copyPattern4,R0P.copyPattern5,R0P.copyPattern6,R0P.copyPattern7,
      R0P.copyPattern8,R0P.copyPattern9,R0P.copyPattern10,R0P.copyPattern11,
      R0P.copyPattern12,R0P.copyPattern13,List.ofFn_succ,semB_copyPowers,
      semBModelWindow] <;> ring

#print axioms semB_pattern_model
end AspisRefine.Semantic
