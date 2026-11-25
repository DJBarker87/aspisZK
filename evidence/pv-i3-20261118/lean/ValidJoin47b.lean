import ValidJoin47a

namespace I3
open PTOP.TraceModelP

/-- R2: coordinate order 0 through 9, two tiny closed Boolean computations. -/
theorem row_one_values47 :
    List.ofFn (rowBits42 1) = [false,false,false,false,false,false,false,false,false,true] ∧
    List.ofFn (physicalRow 1) = [false,false,false,false,false,false,false,false,false,true] := by
  decide +kernel

theorem row_512_values47 :
    List.ofFn (rowBits42 512) = [true,false,false,false,false,false,false,false,false,false] ∧
    List.ofFn (physicalRow 512) = [true,false,false,false,false,false,false,false,false,false] := by
  decide +kernel

#print axioms row_one_values47
#print axioms row_512_values47
end I3
