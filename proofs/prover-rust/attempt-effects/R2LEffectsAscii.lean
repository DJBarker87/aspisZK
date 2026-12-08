import R2LEffectsOracleLift

namespace PTOP.R2L
set_option autoImplicit false

/-- The thirty-byte domain check unfolds one bounded loop step at a time.
Keeping toList and its loop out of a shared simp set avoids a rewrite cycle. -/
theorem timed_domain_ascii_list :
    "UNPROVED:R1:P3:PRIVATE-ATTEMPT".toUTF8.toList =
      ([85,78,80,82,79,86,69,68,58,82,49,58,80,51,58,80,82,73,86,65,
        84,69,45,65,84,84,69,77,80,84] : List UInt8) := by
  have size : "UNPROVED:R1:P3:PRIVATE-ATTEMPT".toUTF8.size = 30 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

end PTOP.R2L
